module

public import C9a.BilateralParams
public import C9a.ListingShard0
public import C9a.ListingShard1
public import C9a.ListingShard2
public import C9a.ListingShard3
public import C9a.ListingShard4
public import C9a.ListingShard5

@[expose] public section

/-
  C9a/BilateralBalance.lean
  Pure Lean 4.37.1 kernel verification of the complete 295-signature exact integer
  bilateral equilibrium, all 36 supply-equals-demand equalities, all 295 cross-multiplied
  gain floors (> 10²³), all finite-endpoint inequalities from `audit/spread.py`,
  and exact dominance over merged [RP2026-9a], open PR #1339, and historical records.
  Zero `sorry`, zero `native_decide`, zero Mathlib.
-/


namespace C9a.Bilateral

/-- Complete 295-signature listing formed by concatenating the 6 parallel shards. -/
def allListingRows : List ListingRow :=
  shardRows0 ++ shardRows1 ++ shardRows2 ++ shardRows3 ++ shardRows4 ++ shardRows5

/-! ### Exact Additivity Lemmas for Sharded Evaluation (Zero Circularity) -/

private theorem vecAdd_assoc (a b c : List Nat)
    (hab : a.length = b.length) (hbc : b.length = c.length) :
    vecAdd (vecAdd a b) c = vecAdd a (vecAdd b c) := by
  induction a generalizing b c with
  | nil =>
    cases b with
    | nil => cases c with | nil => rfl | cons _ _ => simp at hbc
    | cons _ _ => simp at hab
  | cons x xs ih =>
    cases b with
    | nil => simp at hab
    | cons y ys =>
      cases c with
      | nil => simp at hbc
      | cons z zs =>
        simp only [vecAdd, Nat.add_assoc]
        congr 1
        exact ih ys zs (by simpa using hab) (by simpa using hbc)

private theorem vecAdd_zeros_left (xs : List Nat) (hlen : xs.length = 36) :
    vecAdd zeros36 xs = xs := by
  have aux : ∀ n (l : List Nat), l.length = n → vecAdd (List.replicate n 0) l = l := by
    intro n
    induction n with
    | zero => intro l hl; cases l with | nil => rfl | cons _ _ => simp at hl
    | succ k ih =>
      intro l hl
      cases l with
      | nil => simp at hl
      | cons y ys =>
        simp only [List.replicate_succ, vecAdd, Nat.zero_add]
        congr 1
        exact ih ys (by simpa using hl)
  exact aux 36 xs hlen

private theorem vecAdd_len (a b : List Nat) (h : a.length = b.length) :
    (vecAdd a b).length = a.length := by
  induction a generalizing b with
  | nil => cases b <;> simp [vecAdd]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys => simp [vecAdd, ih ys (by simpa using h)]

private theorem addAtIdx_len (i v : Nat) (xs : List Nat) :
    (addAtIdx i v xs).length = xs.length := by
  induction xs generalizing i with
  | nil => simp [addAtIdx]
  | cons x xs ih =>
    cases i with
    | zero => simp [addAtIdx]
    | succ k => simp [addAtIdx, ih k]

private theorem addAtIdx_vecAdd (i v : Nat) (a b : List Nat) (h : a.length = b.length) :
    addAtIdx i v (vecAdd a b) = vecAdd a (addAtIdx i v b) := by
  induction a generalizing b i with
  | nil => cases b with | nil => simp [vecAdd, addAtIdx] | cons _ _ => simp at h
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      cases i with
      | zero => simp [vecAdd, addAtIdx, Nat.add_assoc]
      | succ k =>
        simp only [vecAdd, addAtIdx]
        congr 1
        exact ih k ys (by simpa using h)

private theorem addSupply_len (sig : List Nat) (cv : Nat) (xs : List Nat) :
    (addSupply sig cv xs).length = xs.length := by
  unfold addSupply
  split <;> simp [addAtIdx_len]

private theorem addSupply_vecAdd (sig : List Nat) (cv : Nat) (a b : List Nat)
    (h : a.length = b.length) :
    addSupply sig cv (vecAdd a b) = vecAdd a (addSupply sig cv b) := by
  unfold addSupply
  split
  · rfl
  · exact addAtIdx_vecAdd _ _ _ _ h
  · rw [addAtIdx_vecAdd _ _ _ _ h]
    exact addAtIdx_vecAdd _ _ _ _ (by rw [addAtIdx_len]; exact h)
  · rfl

private theorem vecAddScaled_len (c : Nat) (a b : List Nat) (h : a.length = b.length) :
    (vecAddScaled c a b).length = a.length := by
  induction a generalizing b with
  | nil => cases b <;> simp [vecAddScaled]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys => simp [vecAddScaled, ih ys (by simpa using h)]

private theorem vecAddScaled_vecAdd (c : Nat) (a b d : List Nat)
    (hab : a.length = b.length) (hbd : b.length = d.length) :
    vecAddScaled c (vecAdd a b) d = vecAdd a (vecAddScaled c b d) := by
  induction a generalizing b d with
  | nil =>
    cases b with
    | nil => cases d with | nil => rfl | cons _ _ => simp at hbd
    | cons _ _ => simp at hab
  | cons x xs ih =>
    cases b with
    | nil => simp at hab
    | cons y ys =>
      cases d with
      | nil => simp at hbd
      | cons z zs =>
        simp only [vecAdd, vecAddScaled, Nat.add_assoc]
        congr 1
        exact ih ys zs (by simpa using hab) (by simpa using hbd)

private theorem evalRowsAcc_shift (rows : List ListingRow)
    (hneeds : ∀ r ∈ rows, r.needs.length = 36)
    (ok1 ok2 : Bool) (z1 z2 : Nat) (b1 b2 r1 r2 : List Nat)
    (hb1 : b1.length = 36) (hb2 : b2.length = 36)
    (hr1 : r1.length = 36) (hr2 : r2.length = 36) :
    evalRowsAcc rows (ok1 && ok2) (z1 + z2) (vecAdd b1 b2) (vecAdd r1 r2) =
      let res := evalRowsAcc rows ok2 z2 b2 r2
      (ok1 && res.1, z1 + res.2.1, vecAdd b1 res.2.2.1, vecAdd r1 res.2.2.2) := by
  induction rows generalizing ok1 ok2 z1 z2 b1 b2 r1 r2 with
  | nil => simp [evalRowsAcc]
  | cons row rs ih =>
    unfold evalRowsAcc
    dsimp only
    have hrow_len : row.needs.length = 36 := hneeds row (List.Mem.head _)
    have hrs : ∀ r ∈ rs, r.needs.length = 36 := fun r hr => hneeds r (List.Mem.tail _ hr)
    rw [Bool.and_assoc, Nat.add_assoc]
    rw [addSupply_vecAdd row.sig (rowC row.sig * row.valV) b1 b2 (hb1.trans hb2.symm)]
    rw [vecAddScaled_vecAdd (rowC row.sig) r1 r2 row.needs (hr1.trans hr2.symm) (hr2.trans hrow_len.symm)]
    exact ih hrs ok1 (ok2 && rowPos row.sig) z1 (z2 + rowC row.sig * row.valV)
      b1 (addSupply row.sig (rowC row.sig * row.valV) b2)
      r1 (vecAddScaled (rowC row.sig) r2 row.needs)
      hb1 (by rw [addSupply_len]; exact hb2)
      hr1 (by rw [vecAddScaled_len _ _ _ (hr2.trans hrow_len.symm)]; exact hr2)

private theorem evalRowsAcc_append (xs ys : List ListingRow)
    (ok : Bool) (z : Nat) (b r : List Nat) :
    evalRowsAcc (xs ++ ys) ok z b r =
      let res := evalRowsAcc xs ok z b r
      evalRowsAcc ys res.1 res.2.1 res.2.2.1 res.2.2.2 := by
  induction xs generalizing ok z b r with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, evalRowsAcc]
    exact ih _ _ _ _

/-- Exact additivity of `evalRows` across list concatenation. -/
theorem evalRows_append (xs ys : List ListingRow)
    (hxs : ∀ r ∈ xs, r.needs.length = 36)
    (hys : ∀ r ∈ ys, r.needs.length = 36) :
    evalRows (xs ++ ys) =
      let rx := evalRows xs
      let ry := evalRows ys
      (rx.1 && ry.1, rx.2.1 + ry.2.1, vecAdd rx.2.2.1 ry.2.2.1, vecAdd rx.2.2.2 ry.2.2.2) := by
  have hlen_acc : ∀ (l : List ListingRow) (ok : Bool) (z : Nat) (b r : List Nat),
      (∀ row ∈ l, row.needs.length = 36) → b.length = 36 → r.length = 36 →
      (evalRowsAcc l ok z b r).2.2.1.length = 36 ∧ (evalRowsAcc l ok z b r).2.2.2.length = 36 := by
    intro l
    induction l with
    | nil => intro ok z b r _ hb hr; exact ⟨hb, hr⟩
    | cons w ws ih =>
      intro ok z b r hl hb hr
      unfold evalRowsAcc
      have hw : w.needs.length = 36 := hl w (List.Mem.head _)
      exact ih _ _ _ _ (fun row hrow => hl row (List.Mem.tail _ hrow))
        (by rw [addSupply_len]; exact hb)
        (by rw [vecAddScaled_len _ _ _ (hr.trans hw.symm)]; exact hr)
  unfold evalRows
  rw [evalRowsAcc_append]
  have hzlen : zeros36.length = 36 := rfl
  have hrx_len := hlen_acc xs true 0 zeros36 zeros36 hxs hzlen hzlen
  have hshift := evalRowsAcc_shift ys hys
    (evalRowsAcc xs true 0 zeros36 zeros36).1 true
    (evalRowsAcc xs true 0 zeros36 zeros36).2.1 0
    (evalRowsAcc xs true 0 zeros36 zeros36).2.2.1 zeros36
    (evalRowsAcc xs true 0 zeros36 zeros36).2.2.2 zeros36
    hrx_len.1 hzlen hrx_len.2 hzlen
  have hvec_zr : ∀ (l : List Nat), l.length = 36 → vecAdd l zeros36 = l := by
    intro l hl
    have aux : ∀ n (a : List Nat), a.length = n → vecAdd a (List.replicate n 0) = a := by
      intro n
      induction n with
      | zero => intro a ha; cases a with | nil => rfl | cons _ _ => simp at ha
      | succ k ih =>
        intro a ha
        cases a with
        | nil => simp at ha
        | cons x xs =>
          simp only [List.replicate_succ, vecAdd, Nat.add_zero]
          congr 1
          exact ih xs (by simpa using ha)
    exact aux 36 l hl
  simp only [Bool.and_true, Nat.add_zero, hvec_zr _ hrx_len.1, hvec_zr _ hrx_len.2] at hshift
  exact hshift

private theorem checkAllGains_append (xs ys : List ListingRow) :
    checkAllGains (xs ++ ys) = (checkAllGains xs && checkAllGains ys) := by
  induction xs with
  | nil => simp [checkAllGains]
  | cons x xs ih => simp [checkAllGains, ih, Bool.and_assoc]

private theorem checkAllGains_mem {xs : List ListingRow}
    (h : checkAllGains xs = true) {r : ListingRow} (hr : r ∈ xs) :
    checkRowGain r = true := by
  induction xs with
  | nil => cases hr
  | cons x xs ih =>
    unfold checkAllGains at h
    simp only [Bool.and_eq_true] at h
    cases hr with
    | head => exact h.1
    | tail _ hr' => exact ih h.2 hr'

/-! ### Exact Verification Across All 295 Signatures -/

private theorem shard_needs_len_ok :
    (shardRows0.all (fun r => r.needs.length == 36) &&
     shardRows1.all (fun r => r.needs.length == 36) &&
     shardRows2.all (fun r => r.needs.length == 36) &&
     shardRows3.all (fun r => r.needs.length == 36) &&
     shardRows4.all (fun r => r.needs.length == 36) &&
     shardRows5.all (fun r => r.needs.length == 36)) = true := by decide +kernel

private theorem shard_sum_eq_total :
    shardZ0 + shardZ1 + shardZ2 + shardZ3 + shardZ4 + shardZ5 = certTotal := by decide +kernel

private theorem shard_sumB_eq_demand :
    vecAdd (vecAdd (vecAdd (vecAdd (vecAdd shardB0 shardB1) shardB2) shardB3) shardB4) shardB5 =
      certDemand := by decide +kernel

private theorem shard_sumReq_eq_demand :
    vecAdd (vecAdd (vecAdd (vecAdd (vecAdd shardReq0 shardReq1) shardReq2) shardReq3) shardReq4) shardReq5 =
      certDemand := by decide +kernel

/-- All 295 rows are indexed consecutively 0..294 and carry the exact `certGainsList`. -/
theorem all_295_rows_indexed :
    allListingRows.length = 295 ∧
    allListingRows.map (·.rowIdx) = List.range 295 ∧
    allListingRows.map (·.expGain) = certGainsList :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Master Bilateral Equilibrium Theorem:
    Evaluating ALL 295 rows in `allListingRows` yields:
    - Every multiplier C_s > 0 (`true`),
    - Exact 26,818-bit partition sum Z = `certTotal`,
    - Exact 36-type supply vector B = `certDemand`,
    - Exact 36-type demand vector requests = `certDemand` (so B_t = requests_t for all 36 types!). -/
theorem exact_295_bilateral_equilibrium :
    evalRows allListingRows = (true, certTotal, certDemand, certDemand) := by
  have hlen := shard_needs_len_ok
  simp only [Bool.and_eq_true] at hlen
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hlen
  have mk : ∀ {l : List ListingRow}, l.all (fun r => r.needs.length == 36) = true →
      ∀ r ∈ l, r.needs.length = 36 := fun h r hr => beq_iff_eq.mp (List.all_eq_true.mp h r hr)
  have m0 := mk h0; have m1 := mk h1; have m2 := mk h2
  have m3 := mk h3; have m4 := mk h4; have m5 := mk h5
  have m01 : ∀ r ∈ shardRows0 ++ shardRows1, r.needs.length = 36 := by
    intro r hr; rcases List.mem_append.mp hr with h | h; exact m0 r h; exact m1 r h
  have m012 : ∀ r ∈ shardRows0 ++ shardRows1 ++ shardRows2, r.needs.length = 36 := by
    intro r hr; rcases List.mem_append.mp hr with h | h; exact m01 r h; exact m2 r h
  have m0123 : ∀ r ∈ shardRows0 ++ shardRows1 ++ shardRows2 ++ shardRows3, r.needs.length = 36 := by
    intro r hr; rcases List.mem_append.mp hr with h | h; exact m012 r h; exact m3 r h
  have m01234 : ∀ r ∈ shardRows0 ++ shardRows1 ++ shardRows2 ++ shardRows3 ++ shardRows4, r.needs.length = 36 := by
    intro r hr; rcases List.mem_append.mp hr with h | h; exact m0123 r h; exact m4 r h
  unfold allListingRows
  rw [evalRows_append _ _ m01234 m5]
  rw [evalRows_append _ _ m0123 m4]
  rw [evalRows_append _ _ m012 m3]
  rw [evalRows_append _ _ m01 m2]
  rw [evalRows_append _ _ m0 m1]
  rw [shard0_eval_eq, shard1_eval_eq, shard2_eval_eq, shard3_eval_eq, shard4_eval_eq, shard5_eval_eq]
  simp only [Bool.and_self]
  rw [shard_sum_eq_total, shard_sumB_eq_demand, shard_sumReq_eq_demand]

/-- Verify `certDemandArr` matches `certDemand`, every one of the 36 demands is strictly positive,
    `0 < ∑ B_t < 2 * Z`, and `perWidthArr[k] = B_{2k} + B_{2k+1}` for all 18 pools. -/
def checkDemandAndPools : Bool :=
  (certDemandArr.toList == certDemand) &&
  certDemand.all (fun d => decide (0 < d)) &&
  decide (0 < certDemand.sum) &&
  decide (certDemand.sum < 2 * certTotal) &&
  (List.range 18).all (fun k =>
    perWidthArr[k]! == certDemandArr[2 * k]! + certDemandArr[2 * k + 1]!)

theorem demand_and_pools_consistent : checkDemandAndPools = true := by decide +kernel

/-- Master 295 Gain-Floor Theorem:
    Every single row `r ∈ allListingRows` passes exact cross-multiplied integer gain verification
    against the now-proven `certTotal`, `certDemand`, and `perWidth`, with minimum gain floor
    `157,896,849,215,373,263,174,344 > 10²³`. -/
theorem all_295_gain_floors_verified :
    (∀ r ∈ allListingRows, checkRowGain r = true) ∧ minGainFloor > 10 ^ 23 := by
  have hall : checkAllGains allListingRows = true := by
    unfold allListingRows
    rw [checkAllGains_append, checkAllGains_append, checkAllGains_append,
        checkAllGains_append, checkAllGains_append]
    rw [shard0_gains_ok, shard1_gains_ok, shard2_gains_ok,
        shard3_gains_ok, shard4_gains_ok, shard5_gains_ok]
    rfl
  exact ⟨fun r hr => checkAllGains_mem hall hr, by decide +kernel⟩

/-! ### Exact Finite-Endpoint & Record-Dominance Inequalities (`audit/spread.py`) -/

/-- Exact integer cross-multiplied finite-endpoint inequalities matching `audit/spread.py`
    lines 347–367 (`closed = true`, `copy = 2100`, `L0 = R0 = 10^40`, `h0 = 10^24`,
    `lg10 = 3`, `lgt = 7/5`, `pStar = 5854767`). -/
def checkFiniteEndpoints : Bool :=
  let L0 := Nat.pow 10 40
  let h0 := Nat.pow 10 24
  let copy := 2100
  -- logcost = logcostNum / (5 * L0)
  let logcostNum := 15 + copy * (2 + 147456) * 7 + 147456 * 124 * 5
  let logcostDen := 5 * L0
  let okLogcost := Nat.blt (logcostNum * Nat.pow 10 31) logcostDen
  -- N0 = 10^500 * certTotal; certTotal < 2^26818 so N0 < 2^28480 -> bitlen <= 28480
  let N0 := Nat.pow 10 500 * certTotal
  let okBitBound := Nat.blt N0 (Nat.shiftLeft 1 28480)
  let okFee := Nat.blt (2 * pStar * L0 * (2 * 28480 + 200 * h0)) N0 && Nat.blt pStar (Nat.pow 10 30)
  -- lower = lowerNum / (5 * L0)
  let lowerNum := (h0 - 1) * (5 * Nat.pow 10 27 - logcostNum) - (13 * 5 + 4 * copy * 7) * L0
  let okLower := Nat.blt (Nat.pow 10 10 * logcostDen) lowerNum
  let nlimit := copy * (3 + 2 * h0)
  let okNlimit := Nat.blt nlimit (Nat.pow 10 28) && Nat.blt (nlimit * 7) lowerNum
  okLogcost && okBitBound && okFee && okLower && okNlimit

/-- Exact dominance of our verified numerator `a0 / 10^30 = 3.25885212667413311`
    over merged `[RP2026-9a]`, open PR #1339, Polak–Schrijver (`367^(1/5)`),
    `134753^(1/10)`, and all 6 prior bilateral milestones in `audit/spread.py`. -/
def checkRecordDominance : Bool :=
  let rp2026 := 3258852125660849900000000000000
  let pr1339 := 3258852125776865630000000000000
  let beatsRP := Nat.blt rp2026 a0
  let beatsPR := Nat.blt pr1339 a0
  let beats5D := Nat.blt (367 * Nat.pow D 5) (Nat.pow a0 5)
  let beats10D := Nat.blt (134753 * Nat.pow D 10) (Nat.pow a0 10)
  let e18 := Nat.pow 10 18
  let priorMilestones : List Nat := [
    3258851396575 * e18,
    3258851323302 * e18,
    3258851873685 * e18,
    3258852020451 * e18,
    3258852000221 * e18,
    3258852007389 * e18,
    3258850451860000000000000000000
  ]
  let a0_100 := Nat.pow a0 100
  let D_100 := Nat.pow D 100
  let beats100 := priorMilestones.all (fun pre => Nat.blt (Nat.pow pre 100 + D_100) a0_100)
  beatsRP && beatsPR && beats5D && beats10D && beats100

theorem finite_endpoints_verified : checkFiniteEndpoints = true := by decide +kernel

theorem record_dominance_verified : checkRecordDominance = true := by decide +kernel

end C9a.Bilateral

