module

public import C9a.BilateralParams
public import C9a.ListingShard0
public import C9a.ListingShard1
public import C9a.ListingShard2
public import C9a.ListingShard3
public import C9a.ListingShard4
public import C9a.ListingShard5
public import C9a.ListingShard6
public import C9a.ListingShard7
public import C9a.ListingShard8
public import C9a.ListingShard9
public import C9a.ListingShard10
public import C9a.ListingShard11
public import C9a.ListingShard12
public import C9a.ListingShard13
public import C9a.ListingShard14
public import C9a.ListingShard15
public import C9a.ListingShard16
public import C9a.ListingShard17
public import C9a.ListingShard18
public import C9a.ListingShard19
public import C9a.ListingShard20
public import C9a.ListingShard21
public import C9a.ListingShard22
public import C9a.ListingShard23

@[expose] public section

/-
  C9a/BilateralBalance.lean
  Pure Lean 4.37.1 kernel verification of the complete 1,045-signature exact integer
  bilateral equilibrium across all 72 types (36 pools), all 72 supply-equals-demand
  equalities, all 1,045 cross-multiplied gain floors (> 10²³), all finite-endpoint
  inequalities from `verify.py`, and exact dominance over `[Kamieth2026-9a]` (v1),
  `[PS2026-9a-ternary]`, PR #1390, Polak–Schrijver (`367^(1/5)`), and `134753^(1/10)`.
  Zero `sorry`, zero `native_decide`, zero Mathlib.
-/

namespace C9a.Bilateral

def shardRowLists : List (List ListingRow) := [
  shardRows0, shardRows1, shardRows2, shardRows3, shardRows4, shardRows5,
  shardRows6, shardRows7, shardRows8, shardRows9, shardRows10, shardRows11,
  shardRows12, shardRows13, shardRows14, shardRows15, shardRows16, shardRows17,
  shardRows18, shardRows19, shardRows20, shardRows21, shardRows22, shardRows23
]

/-- Complete 1,045-signature listing formed by concatenating the 24 parallel shards. -/
def allListingRows : List ListingRow := shardRowLists.flatten

/-! ### Exact Additivity Lemmas for Sharded Evaluation (Zero Circularity) -/

private theorem vecAdd_zeros_right (xs : List Nat) (hlen : xs.length = 72) :
    vecAdd xs zeros72 = xs := by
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
  exact aux 72 xs hlen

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
    (hneeds : ∀ r ∈ rows, r.needs.length = 72)
    (ok1 ok2 : Bool) (z1 z2 : Nat) (b1 b2 r1 r2 : List Nat)
    (hb1 : b1.length = 72) (hb2 : b2.length = 72)
    (hr1 : r1.length = 72) (hr2 : r2.length = 72) :
    evalRowsAcc rows (ok1 && ok2) (z1 + z2) (vecAdd b1 b2) (vecAdd r1 r2) =
      let res := evalRowsAcc rows ok2 z2 b2 r2
      (ok1 && res.1, z1 + res.2.1, vecAdd b1 res.2.2.1, vecAdd r1 res.2.2.2) := by
  induction rows generalizing ok1 ok2 z1 z2 b1 b2 r1 r2 with
  | nil => simp [evalRowsAcc]
  | cons row rs ih =>
    unfold evalRowsAcc
    dsimp only
    have hrow_len : row.needs.length = 72 := hneeds row (List.Mem.head _)
    have hrs : ∀ r ∈ rs, r.needs.length = 72 := fun r hr => hneeds r (List.Mem.tail _ hr)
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
    (hxs : ∀ r ∈ xs, r.needs.length = 72)
    (hys : ∀ r ∈ ys, r.needs.length = 72) :
    evalRows (xs ++ ys) =
      let rx := evalRows xs
      let ry := evalRows ys
      (rx.1 && ry.1, rx.2.1 + ry.2.1, vecAdd rx.2.2.1 ry.2.2.1, vecAdd rx.2.2.2 ry.2.2.2) := by
  have hlen_acc : ∀ (l : List ListingRow) (ok : Bool) (z : Nat) (b r : List Nat),
      (∀ row ∈ l, row.needs.length = 72) → b.length = 72 → r.length = 72 →
      (evalRowsAcc l ok z b r).2.2.1.length = 72 ∧ (evalRowsAcc l ok z b r).2.2.2.length = 72 := by
    intro l
    induction l with
    | nil => intro ok z b r _ hb hr; exact ⟨hb, hr⟩
    | cons w ws ih =>
      intro ok z b r hl hb hr
      unfold evalRowsAcc
      have hw : w.needs.length = 72 := hl w (List.Mem.head _)
      exact ih _ _ _ _ (fun row hrow => hl row (List.Mem.tail _ hrow))
        (by rw [addSupply_len]; exact hb)
        (by rw [vecAddScaled_len _ _ _ (hr.trans hw.symm)]; exact hr)
  unfold evalRows
  rw [evalRowsAcc_append]
  have hzlen : zeros72.length = 72 := rfl
  have hrx_len := hlen_acc xs true 0 zeros72 zeros72 hxs hzlen hzlen
  have hshift := evalRowsAcc_shift ys hys
    (evalRowsAcc xs true 0 zeros72 zeros72).1 true
    (evalRowsAcc xs true 0 zeros72 zeros72).2.1 0
    (evalRowsAcc xs true 0 zeros72 zeros72).2.2.1 zeros72
    (evalRowsAcc xs true 0 zeros72 zeros72).2.2.2 zeros72
    hrx_len.1 hzlen hrx_len.2 hzlen
  simp only [Bool.and_true, Nat.add_zero, vecAdd_zeros_right _ hrx_len.1, vecAdd_zeros_right _ hrx_len.2] at hshift
  exact hshift

private theorem evalRows_flatten (xss : List (List ListingRow))
    (hneeds : ∀ xs ∈ xss, ∀ r ∈ xs, r.needs.length = 72) :
    evalRows xss.flatten =
      xss.foldr (fun xs acc =>
        let rx := evalRows xs
        (rx.1 && acc.1, rx.2.1 + acc.2.1, vecAdd rx.2.2.1 acc.2.2.1, vecAdd rx.2.2.2 acc.2.2.2))
        (true, 0, zeros72, zeros72) := by
  induction xss with
  | nil => rfl
  | cons xs rest ih =>
    have hxs : ∀ r ∈ xs, r.needs.length = 72 := hneeds xs (List.Mem.head _)
    have hrest : ∀ ys ∈ rest, ∀ r ∈ ys, r.needs.length = 72 :=
      fun ys hys => hneeds ys (List.Mem.tail _ hys)
    have hflat : ∀ r ∈ rest.flatten, r.needs.length = 72 := by
      intro r hr
      rcases List.mem_flatten.mp hr with ⟨ys, hys, hry⟩
      exact hrest ys hys r hry
    simp only [List.flatten_cons, List.foldr_cons]
    rw [evalRows_append xs rest.flatten hxs hflat, ih hrest]

private theorem checkAllGains_append (xs ys : List ListingRow) :
    checkAllGains (xs ++ ys) = (checkAllGains xs && checkAllGains ys) := by
  induction xs with
  | nil => simp [checkAllGains]
  | cons x xs ih => simp [checkAllGains, ih, Bool.and_assoc]

private theorem checkAllGains_flatten (xss : List (List ListingRow)) :
    checkAllGains xss.flatten = xss.all checkAllGains := by
  induction xss with
  | nil => rfl
  | cons xs rest ih =>
    simp only [List.flatten_cons, List.all_cons, checkAllGains_append, ih]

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

/-! ### Exact Verification Across All 1,045 Signatures (24 Parallel Shards) -/

private theorem shard_needs_len_ok :
    shardRowLists.all (fun xs => xs.all (fun r => r.needs.length == 72)) = true := by
  decide +kernel

private def shardZs : List Nat := [
  shardZ0, shardZ1, shardZ2, shardZ3, shardZ4, shardZ5,
  shardZ6, shardZ7, shardZ8, shardZ9, shardZ10, shardZ11,
  shardZ12, shardZ13, shardZ14, shardZ15, shardZ16, shardZ17,
  shardZ18, shardZ19, shardZ20, shardZ21, shardZ22, shardZ23
]

private def shardBs : List (List Nat) := [
  shardB0, shardB1, shardB2, shardB3, shardB4, shardB5,
  shardB6, shardB7, shardB8, shardB9, shardB10, shardB11,
  shardB12, shardB13, shardB14, shardB15, shardB16, shardB17,
  shardB18, shardB19, shardB20, shardB21, shardB22, shardB23
]

private def shardReqs : List (List Nat) := [
  shardReq0, shardReq1, shardReq2, shardReq3, shardReq4, shardReq5,
  shardReq6, shardReq7, shardReq8, shardReq9, shardReq10, shardReq11,
  shardReq12, shardReq13, shardReq14, shardReq15, shardReq16, shardReq17,
  shardReq18, shardReq19, shardReq20, shardReq21, shardReq22, shardReq23
]

private theorem shard_sum_eq_total :
    shardZs.foldr (· + ·) 0 = certTotal := by decide +kernel

private theorem shard_sumB_eq_demand :
    shardBs.foldr vecAdd zeros72 = certDemand := by decide +kernel

private theorem shard_sumReq_eq_demand :
    shardReqs.foldr vecAdd zeros72 = certDemand := by decide +kernel

/-- All 1,045 rows are indexed consecutively `0..1044` and carry the exact `certGainsList`. -/
theorem all_1045_rows_indexed :
    allListingRows.length = 1045 ∧
    allListingRows.map (·.rowIdx) = List.range 1045 ∧
    allListingRows.map (·.expGain) = certGainsList :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Master Bilateral Equilibrium Theorem:
    Evaluating ALL 1,045 rows in `allListingRows` yields:
    - Every multiplier `C_s > 0` (`true`),
    - Exact partition sum `Z = certTotal`,
    - Exact 72-type supply vector `B = certDemand`,
    - Exact 72-type demand vector `requests = certDemand` (`B_t = requests_t` for all 72 types!). -/
theorem exact_1045_bilateral_equilibrium :
    evalRows allListingRows = (true, certTotal, certDemand, certDemand) := by
  have hneeds : ∀ xs ∈ shardRowLists, ∀ r ∈ xs, r.needs.length = 72 := by
    intro xs hxs r hr
    have h1 := List.all_eq_true.mp shard_needs_len_ok xs hxs
    exact beq_iff_eq.mp (List.all_eq_true.mp h1 r hr)
  unfold allListingRows
  rw [evalRows_flatten shardRowLists hneeds]
  dsimp only [shardRowLists, List.foldr]
  rw [shard0_eval_eq, shard1_eval_eq, shard2_eval_eq, shard3_eval_eq, shard4_eval_eq, shard5_eval_eq,
      shard6_eval_eq, shard7_eval_eq, shard8_eval_eq, shard9_eval_eq, shard10_eval_eq, shard11_eval_eq,
      shard12_eval_eq, shard13_eval_eq, shard14_eval_eq, shard15_eval_eq, shard16_eval_eq, shard17_eval_eq,
      shard18_eval_eq, shard19_eval_eq, shard20_eval_eq, shard21_eval_eq, shard22_eval_eq, shard23_eval_eq]
  simp only [Bool.and_self]
  exact Prod.ext rfl (Prod.ext shard_sum_eq_total (Prod.ext shard_sumB_eq_demand shard_sumReq_eq_demand))

/-- Verify `certDemandArr` matches `certDemand`, every one of the 72 demands is strictly positive,
    `0 < ∑ B_t < 2 * Z`, and `perWidthArr[k] = B_{2k} + B_{2k+1}` for all 36 pools. -/
def checkDemandAndPools : Bool :=
  (certDemandArr.toList == certDemand) &&
  certDemand.all (fun d => decide (0 < d)) &&
  decide (0 < certDemand.sum) &&
  decide (certDemand.sum < 2 * certTotal) &&
  (List.range 36).all (fun k =>
    perWidthArr[k]! == certDemandArr[2 * k]! + certDemandArr[2 * k + 1]!)

theorem demand_and_pools_consistent : checkDemandAndPools = true := by decide +kernel

/-- Master 1,045 Gain-Floor Theorem:
    Every single row `r ∈ allListingRows` passes exact cross-multiplied integer gain verification
    against the now-proven `certTotal`, `certDemand`, and `perWidth`, with minimum gain floor
    `> 10²³`. -/
theorem all_1045_gain_floors_verified :
    (∀ r ∈ allListingRows, checkRowGain r = true) ∧ minGainFloor > 10 ^ 23 := by
  have hall : checkAllGains allListingRows = true := by
    unfold allListingRows
    rw [checkAllGains_flatten]
    dsimp only [shardRowLists, List.all]
    rw [shard0_gains_ok, shard1_gains_ok, shard2_gains_ok, shard3_gains_ok, shard4_gains_ok, shard5_gains_ok,
        shard6_gains_ok, shard7_gains_ok, shard8_gains_ok, shard9_gains_ok, shard10_gains_ok, shard11_gains_ok,
        shard12_gains_ok, shard13_gains_ok, shard14_gains_ok, shard15_gains_ok, shard16_gains_ok, shard17_gains_ok,
        shard18_gains_ok, shard19_gains_ok, shard20_gains_ok, shard21_gains_ok, shard22_gains_ok, shard23_gains_ok]
    rfl
  exact ⟨fun r hr => checkAllGains_mem hall hr, by decide +kernel⟩

/-! ### Exact Finite-Endpoint & Record-Dominance Inequalities (`verify.py`) -/

/-- Exact integer cross-multiplied finite-endpoint inequalities matching `verify.py`
    (`copy = 2100`, `L0 = R0 = 10^40`, `h0 = 10^24`, `lg10 = 3`, `lgt = 7/5`,
    `pStar = 5*(3*6329)^2*(512*16)^4 + 5257 + 1`). -/
def checkFiniteEndpoints : Bool :=
  let L0 := Nat.pow 10 40
  let h0 := Nat.pow 10 24
  let copy := 2100
  let logcostNum := 20 + copy * (2 + 294912) * 7 + 294912 * 124 * 5
  let logcostDen := 5 * L0
  let okLogcost := Nat.blt (logcostNum * Nat.pow 10 31) logcostDen
  let N0 := Nat.pow 10 500 * certTotal
  let okBitBound := Nat.blt N0 (Nat.shiftLeft 1 bitBound)
  let okFee := Nat.blt (2 * pStar * L0 * (2 * bitBound + 200 * h0)) N0 && Nat.blt pStar (Nat.pow 10 30)
  let lowerNum := (h0 - 1) * (5 * Nat.pow 10 27 - logcostNum) - (13 * 5 + 4 * copy * 7) * L0
  let okLower := Nat.blt (Nat.pow 10 10 * logcostDen) lowerNum
  let nlimit := copy * (3 + 2 * h0)
  let okNlimit := Nat.blt nlimit (Nat.pow 10 28) && Nat.blt (nlimit * 7) lowerNum
  okLogcost && okBitBound && okFee && okLower && okNlimit

/-- Exact dominance of our verified v2 numerator `a0 / 10^30 = 3.258852557788651`
    over `[Kamieth2026-9a]` (v1), `[PS2026-9a-ternary]`, PR #1390, Polak–Schrijver (`367^(1/5)`),
    and `134753^(1/10)`. -/
def checkRecordDominance : Bool :=
  let kamiethV1 := 3258852126674133110000000000000
  let psTernary := 3258852543150000000000000000000
  let pr1390    := 3258852544142089000000000000000
  let beatsV1   := Nat.blt kamiethV1 a0
  let beatsPS   := Nat.blt psTernary a0
  let beatsPR   := Nat.blt pr1390 a0
  let beats5D   := Nat.blt (367 * Nat.pow D 5) (Nat.pow a0 5)
  let beats10D  := Nat.blt (134753 * Nat.pow D 10) (Nat.pow a0 10)
  beatsV1 && beatsPS && beatsPR && beats5D && beats10D

theorem finite_endpoints_verified : checkFiniteEndpoints = true := by decide +kernel

theorem record_dominance_verified : checkRecordDominance = true := by decide +kernel

end C9a.Bilateral
