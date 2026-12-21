module

public import C9a.FactorsData
public import C9a.DAGData

@[expose] public section

namespace C9aShannon.Factors

open C9aShannon C9aShannon.FactorsData

/-!
# Pillar 1: 5D Factor & Leaf Verification (`C9a/FactorsProof.lean`)

Kernel-verifies all 82 five-dimensional factors (7 seeds + all `side[9]` factors) and all 18
refinement DAG leaves:
1. `IsIndepSet5` on all 82 factors and 18 DAG leaves (sharded `decide +kernel`).
2. O(1) `buildNhdMask`-accelerated pairwise separation (`factorSepMask`).
3. Exact 4-bucket `rot5` parity histograms (`factorHist4` & `dagLeafHist4`) against
   `seedEven = N` (`factor_1`) and `seedOdd = A ∪ D` (`factor_2 ++ factor_3`).
4. Bridges directly to `CodedBlock seedEven seedOdd 1` (both rotated and unrotated).
-/

/-- Decode a list of `< 16807` integers into a `Finset (Fin 5 → Fin 7)`. -/
def finsetOf5 (pts : List ℕ) : Finset (Fin 5 → Fin 7) :=
  (pts.map decode5).toFinset

/-- Canonical `S_even = N` (`factor_1`, 322 points) and `S_odd = A ∪ D` (`factor_2 ++ factor_3`, 45 points). -/
def seedEven : Finset (Fin 5 → Fin 7) := finsetOf5 factor_1
def seedOdd : Finset (Fin 5 → Fin 7) := finsetOf5 (factor_2 ++ factor_3)

lemma seedEven_nonempty : seedEven.Nonempty := by
  refine ⟨decode5 (factor_1.head (by decide)), ?_⟩
  simp only [seedEven, finsetOf5, List.mem_toFinset, List.mem_map]
  exact ⟨_, List.head_mem _, rfl⟩

lemma seedOdd_nonempty : seedOdd.Nonempty := by
  refine ⟨decode5 (factor_2.head (by decide)), ?_⟩
  simp only [seedOdd, finsetOf5, List.mem_toFinset, List.mem_map]
  exact ⟨_, List.mem_append_left _ (List.head_mem _), rfl⟩

/-- Precomputed 16,807-bit masks for `S_even` and `S_odd` neighborhoods. -/
def evenNhdMask : ℕ := buildNhdMask factor_1 0
def oddNhdMask : ℕ := buildNhdMask (factor_2 ++ factor_3) 0

/-- Exact bitmask parity classification of a 5D point `q < 16807` against `(seedEven, seedOdd)`. -/
def pointMaskNat (q : ℕ) : ℕ :=
  (if evenNhdMask.testBit q then 1 else 0) + (if oddNhdMask.testBit q then 2 else 0)

/-- Compute 4-bucket `rot5` histogram of a 5D factor list. -/
def computeHist4 (pts : List ℕ) : ℕ × ℕ × ℕ × ℕ :=
  pts.foldl (fun acc x =>
    let m := pointMaskNat (rot5Nat x)
    match m with
    | 0 => (acc.1 + 1, acc.2.1, acc.2.2.1, acc.2.2.2)
    | 1 => (acc.1, acc.2.1 + 1, acc.2.2.1, acc.2.2.2)
    | 2 => (acc.1, acc.2.1, acc.2.2.1 + 1, acc.2.2.2)
    | _ => (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2 + 1)) (0, 0, 0, 0)

/-- Check `IsIndepSet5` on a slice of `allFactors`. -/
def checkFactorsSlice (lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all fun d => checkLeafIndep (allFactors[lo + d]!)

private theorem factors_indep_0 : checkFactorsSlice 0 21 = true := by decide +kernel
private theorem factors_indep_1 : checkFactorsSlice 21 42 = true := by decide +kernel
private theorem factors_indep_2 : checkFactorsSlice 42 62 = true := by decide +kernel
private theorem factors_indep_3 : checkFactorsSlice 62 82 = true := by decide +kernel

private theorem dagLeaves_indep_0 :
    (List.range 9).all (fun i => checkLeafIndep (DAGData.allLeaves[i]!)) = true := by decide +kernel
private theorem dagLeaves_indep_1 :
    (List.range 9).all (fun i => checkLeafIndep (DAGData.allLeaves[9 + i]!)) = true := by decide +kernel

theorem allFactors_indep (i : Fin 82) : IsIndepSet5 (allFactors[i.val]!) := by
  have hchk : checkLeafIndep (allFactors[i.val]!) = true := by
    by_cases h1 : i.val < 21
    · have := List.all_eq_true.mp factors_indep_0 i.val (List.mem_range.mpr h1)
      simpa using this
    · by_cases h2 : i.val < 42
      · have := List.all_eq_true.mp factors_indep_1 (i.val - 21) (List.mem_range.mpr (by omega))
        simpa [show 21 + (i.val - 21) = i.val by omega] using this
      · by_cases h3 : i.val < 62
        · have := List.all_eq_true.mp factors_indep_2 (i.val - 42) (List.mem_range.mpr (by omega))
          simpa [show 42 + (i.val - 42) = i.val by omega] using this
        · have := List.all_eq_true.mp factors_indep_3 (i.val - 62) (List.mem_range.mpr (by omega))
          simpa [show 62 + (i.val - 62) = i.val by omega] using this
  exact checkLeafIndep_sound hchk

theorem allDagLeaves_indep (i : Fin 18) : IsIndepSet5 (DAGData.allLeaves[i.val]!) := by
  have hchk : checkLeafIndep (DAGData.allLeaves[i.val]!) = true := by
    by_cases h1 : i.val < 9
    · exact List.all_eq_true.mp dagLeaves_indep_0 i.val (List.mem_range.mpr h1)
    · have := List.all_eq_true.mp dagLeaves_indep_1 (i.val - 9) (List.mem_range.mpr (by omega))
      simpa [show 9 + (i.val - 9) = i.val by omega] using this
  exact checkLeafIndep_sound hchk

/-- Fast O(1) separation check using precomputed `buildNhdMask` and `buildMask`! -/
lemma leavesSeparated_of_nhd_disjoint {xs ys : List ℕ}
    (hyb : ∀ y ∈ ys, y < 16807)
    (hdisj : (buildNhdMask xs 0 &&& buildMask ys 0) = 0) :
    LeavesSeparated xs ys := by
  intro x hx y hy
  have hy_lt := hyb y hy
  have hbit_y : (buildMask ys 0).testBit y = true := by
    have aux : ∀ (pts : List ℕ) (acc : ℕ), y ∈ pts ∨ acc.testBit y = true →
        (buildMask pts acc).testBit y = true := by
      intro pts
      induction pts with
      | nil => intro acc h; rcases h with hm | ha; cases hm; exact ha
      | cons p ps ih =>
        intro acc h
        unfold buildMask
        apply ih
        rcases h with hm | ha
        · cases hm with
          | head => right; rw [Nat.testBit_or, Nat.testBit_shiftLeft]; simp
          | tail _ hmem => exact Or.inl hmem
        · right; rw [Nat.testBit_or, ha]; simp
    exact aux ys 0 (Or.inl hy)
  have hland : ((buildNhdMask xs 0) &&& (buildMask ys 0)).testBit y = false := by
    rw [hdisj]; simp
  rw [Nat.testBit_and, hbit_y, Bool.and_true] at hland
  cases hadj : adj5 x y with
  | false => rfl
  | true =>
    have ht : (buildNhdMask xs 0).testBit y = true :=
      (buildNhdMask_testBit_iff hy_lt).mpr (Or.inr ⟨x, hx, hadj⟩)
    rw [ht] at hland; cases hland

def factorBitMasks : Array ℕ := allFactors.map (fun pts => buildMask pts 0)

def checkFactorSepSlice (lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all fun d =>
    let i := lo + d
    let nhd := buildNhdMask (allFactors[i]!) 0
    let row := factorSepMask[i]!
    (List.range 82).all fun j =>
      if ((row >>> j) &&& 1) == 0 then true
      else (nhd &&& factorBitMasks[j]!) == 0

private theorem factor_sep_0 : checkFactorSepSlice 0 21 = true := by decide +kernel
private theorem factor_sep_1 : checkFactorSepSlice 21 42 = true := by decide +kernel
private theorem factor_sep_2 : checkFactorSepSlice 42 62 = true := by decide +kernel
private theorem factor_sep_3 : checkFactorSepSlice 62 82 = true := by decide +kernel

def factorSepBool (i j : ℕ) : Bool :=
  decide (i < 82) && decide (j < 82) && (((factorSepMask[i]! >>> j) &&& 1) == 1)

theorem factorSepBool_sound {i j : ℕ} (h : factorSepBool i j = true) :
    LeavesSeparated (allFactors[i]!) (allFactors[j]!) := by
  unfold factorSepBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨hi, hj⟩, hbit⟩
  have hslice : (if ((factorSepMask[i]! >>> j) &&& 1) == 0 then true
      else (buildNhdMask (allFactors[i]!) 0 &&& factorBitMasks[j]!) == 0) = true := by
    have hrow : ∀ (lo hi' : ℕ), lo ≤ i → i < hi' → checkFactorSepSlice lo hi' = true →
        (if ((factorSepMask[i]! >>> j) &&& 1) == 0 then true
         else (buildNhdMask (allFactors[i]!) 0 &&& factorBitMasks[j]!) == 0) = true := by
      intro lo hi' hlo hhi hs
      have h1 := List.all_eq_true.mp hs (i - lo) (List.mem_range.mpr (by omega))
      dsimp only at h1
      rw [show lo + (i - lo) = i by omega] at h1
      exact List.all_eq_true.mp h1 j (List.mem_range.mpr hj)
    by_cases h1 : i < 21
    · exact hrow 0 21 (by omega) h1 factor_sep_0
    · by_cases h2 : i < 42
      · exact hrow 21 42 (by omega) h2 factor_sep_1
      · by_cases h3 : i < 62
        · exact hrow 42 62 (by omega) h3 factor_sep_2
        · exact hrow 62 82 (by omega) hi factor_sep_3
  rw [hbit] at hslice
  simp only [beq_iff_eq, Nat.one_ne_zero, ↓reduceIte] at hslice
  have hmask : factorBitMasks[j]! = buildMask (allFactors[j]!) 0 := by
    have hall : ∀ k : Fin 82, factorBitMasks[k.val]! = buildMask (allFactors[k.val]!) 0 := by
      decide +kernel
    exact hall ⟨j, hj⟩
  rw [hmask] at hslice
  exact leavesSeparated_of_nhd_disjoint (allFactors_indep ⟨j, hj⟩).2.1 hslice

/-- Verify `factorHist4` and `dagLeafHist4` match `computeHist4` directly inside the kernel. -/
private theorem factorHist4_ok :
    (List.range 82).all (fun i => computeHist4 (allFactors[i]!) == factorHist4[i]!) = true := by
  decide +kernel

private theorem dagLeafHist4_ok :
    (List.range 18).all (fun i => computeHist4 (DAGData.allLeaves[i]!) == dagLeafHist4[i]!) = true := by
  decide +kernel

/-! ## Bridging Verified 5D Factors & Leaves to `CodedBlock seedEven seedOdd 1` -/

lemma groupTouches_finsetOf5 {pts : List ℕ} {q : ℕ} (hq : q < 16807) :
    groupTouches (finsetOf5 pts) (pwOf5 q) = (buildNhdMask pts 0).testBit q := by
  open scoped Classical in
  apply Bool.eq_iff_iff.mpr
  rw [buildNhdMask_testBit_iff hq]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
  unfold groupTouches
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨y, hy, hns⟩
    unfold finsetOf5 at hy
    rw [List.mem_toFinset, List.mem_map] at hy
    rcases hy with ⟨p, hp, rfl⟩
    refine ⟨p, hp, ?_⟩
    cases hadj : adj5 p q with
    | true => rfl
    | false =>
      rw [adj5_symm] at hadj
      exact absurd ((pwSeparated_pwOf5_iff q p).mpr hadj) hns
  · rintro ⟨p, hp, hadj⟩
    refine ⟨decode5 p, ?_, ?_⟩
    · simp only [finsetOf5, List.mem_toFinset, List.mem_map]
      exact ⟨p, hp, rfl⟩
    · intro hsep
      have hf := (pwSeparated_pwOf5_iff q p).mp hsep
      rw [adj5_symm, hadj] at hf; cases hf

lemma groupMask_pwOf5 {q : ℕ} (hq : q < 16807) :
    (groupMask seedEven seedOdd (pwOf5 q)).val = pointMaskNat q := by
  unfold groupMask pointMaskNat evenNhdMask oddNhdMask seedEven seedOdd
  dsimp only
  rw [groupTouches_finsetOf5 hq, groupTouches_finsetOf5 hq]

/-- Embed a single 5D point `q` as a width-1 `Word5 1`. -/
def word5Of1 (q : ℕ) : Word5 1 := fun ⟨_, j⟩ => some (decode5 q j)

lemma specCount_word5Of1 (q : ℕ) : specCount (word5Of1 q) = 5 := by
  unfold specCount word5Of1; simp

lemma wordContactMask_word5Of1 {q : ℕ} (hq : q < 16807) :
    (wordContactMask seedEven seedOdd (word5Of1 q)).val = pointMaskNat q := by
  unfold wordContactMask
  have h1 : List.finRange 1 = [⟨0, by omega⟩] := rfl
  rw [h1, List.foldl_cons, List.foldl_nil, combineMask_one_left]
  exact groupMask_pwOf5 hq

lemma pwSeparated_word5Of1_iff (p q : ℕ) :
    PWSeparated (word5Of1 p) (word5Of1 q) ↔ adj5 p q = false := by
  constructor
  · rintro ⟨⟨_, j⟩, a, b, ha, hb, hna⟩
    exact (pwSeparated_pwOf5_iff p q).mp ⟨j, a, b, ha, hb, hna⟩
  · intro h
    rcases (pwSeparated_pwOf5_iff p q).mpr h with ⟨j, a, b, ha, hb, hna⟩
    exact ⟨(⟨0, by omega⟩, j), a, b, ha, hb, hna⟩

/-- Convert a 4-tuple of counts `(c0, c1, c2, c3)` at degree 1 into a `Hist4Poly`. -/
def hist4OfCounts (h : ℕ × ℕ × ℕ × ℕ) : Hist4Poly :=
  ⟨if h.1 == 0 then [] else [(1, h.1)],
   if h.2.1 == 0 then [] else [(1, h.2.1)],
   if h.2.2.1 == 0 then [] else [(1, h.2.2.1)],
   if h.2.2.2 == 0 then [] else [(1, h.2.2.2)]⟩

private lemma computeHist4_count (pts : List ℕ) :
    let h := computeHist4 pts
    h.1 = pts.countP (fun x => pointMaskNat (rot5Nat x) == 0) ∧
    h.2.1 = pts.countP (fun x => pointMaskNat (rot5Nat x) == 1) ∧
    h.2.2.1 = pts.countP (fun x => pointMaskNat (rot5Nat x) == 2) ∧
    h.2.2.2 = pts.countP (fun x => pointMaskNat (rot5Nat x) == 3) := by
  have hbound : ∀ x, pointMaskNat (rot5Nat x) ≤ 3 := by
    intro x; unfold pointMaskNat; split_ifs <;> omega
  have hgen : ∀ (l : List ℕ) (a0 a1 a2 a3 : ℕ),
      let r := l.foldl (fun acc x =>
        match pointMaskNat (rot5Nat x) with
        | 0 => (acc.1 + 1, acc.2.1, acc.2.2.1, acc.2.2.2)
        | 1 => (acc.1, acc.2.1 + 1, acc.2.2.1, acc.2.2.2)
        | 2 => (acc.1, acc.2.1, acc.2.2.1 + 1, acc.2.2.2)
        | _ => (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2 + 1)) (a0, a1, a2, a3)
      r.1 = a0 + l.countP (fun x => pointMaskNat (rot5Nat x) == 0) ∧
      r.2.1 = a1 + l.countP (fun x => pointMaskNat (rot5Nat x) == 1) ∧
      r.2.2.1 = a2 + l.countP (fun x => pointMaskNat (rot5Nat x) == 2) ∧
      r.2.2.2 = a3 + l.countP (fun x => pointMaskNat (rot5Nat x) == 3) := by
    intro l
    induction l with
    | nil => intro a0 a1 a2 a3; simp
    | cons x xs ih =>
      intro a0 a1 a2 a3
      simp only [List.foldl_cons, List.countP_cons]
      have hx := hbound x
      rcases hm : pointMaskNat (rot5Nat x) with _ | _ | _ | _ | k
      · have := ih (a0 + 1) a1 a2 a3; simpa [hm, Nat.add_assoc, Nat.add_comm] using this
      · have := ih a0 (a1 + 1) a2 a3; simpa [hm, Nat.add_assoc, Nat.add_comm] using this
      · have := ih a0 a1 (a2 + 1) a3; simpa [hm, Nat.add_assoc, Nat.add_comm] using this
      · have := ih a0 a1 a2 (a3 + 1); simpa [hm, Nat.add_assoc, Nat.add_comm] using this
      · omega
  simpa [computeHist4] using hgen pts 0 0 0 0

/-- Construct a verified rotated width-1 `CodedBlock` from any `IsIndepSet5 pts`. -/
noncomputable def codedBlockOfRot5 {pts : List ℕ} (h : IsIndepSet5 pts) :
    CodedBlock seedEven seedOdd 1 where
  words := (pts.map fun x => word5Of1 (rot5Nat x)).toFinset
  valid := by
    intro u hu v hv hne
    rw [List.mem_toFinset, List.mem_map] at hu hv
    rcases hu with ⟨x, hx, rfl⟩
    rcases hv with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun heq => hne (by subst heq; rfl)
    rw [pwSeparated_word5Of1_iff, adj5_rot5Nat]
    have hord : ∀ l : List ℕ, l.Pairwise (fun a b => a < b ∧ adj5 a b = false) →
        ∀ a ∈ l, ∀ b ∈ l, a ≠ b → adj5 a b = false := by
      intro l hl
      induction hl with
      | nil => intro _ ha; cases ha
      | @cons p ps hp _ ih =>
        intro a ha b hb hab
        cases ha with
        | head => cases hb with | head => exact absurd rfl hab | tail _ hb' => exact (hp b hb').2
        | tail _ ha' =>
          cases hb with
          | head => rw [adj5_symm]; exact (hp a ha').2
          | tail _ hb' => exact ih a ha' b hb' hab
    exact hord pts h.2.2 x hx y hy hxy
  hist := hist4OfCounts (computeHist4 pts)
  hist_ok := by
    open scoped Classical in
    intro t _ m
    have hnodup : pts.Nodup := by
      rw [List.nodup_iff_pairwise_ne]
      exact h.2.2.imp fun hxy => Nat.ne_of_lt hxy.1
    have hinj : ∀ x ∈ pts, ∀ y ∈ pts, word5Of1 (rot5Nat x) = word5Of1 (rot5Nat y) → x = y := by
      intro x hx y hy hEq
      by_contra hne
      have hadj : adj5 x y = false := by
        have hord : ∀ l : List ℕ, l.Pairwise (fun a b => a < b ∧ adj5 a b = false) →
            ∀ a ∈ l, ∀ b ∈ l, a ≠ b → adj5 a b = false := by
          intro l hl
          induction hl with
          | nil => intro _ ha; cases ha
          | @cons p ps hp _ ih =>
            intro a ha b hb hab
            cases ha with
            | head => cases hb with | head => exact absurd rfl hab | tail _ hb' => exact (hp b hb').2
            | tail _ ha' =>
              cases hb with
              | head => rw [adj5_symm]; exact (hp a ha').2
              | tail _ hb' => exact ih a ha' b hb' hab
        exact hord pts h.2.2 x hx y hy hne
      have hsep : PWSeparated (word5Of1 (rot5Nat x)) (word5Of1 (rot5Nat y)) := by
        rw [pwSeparated_word5Of1_iff, adj5_rot5Nat]; exact hadj
      exact pwSeparated_ne hsep hEq
    have hsum_eq :
        (∑ u ∈ ((pts.map fun x => word5Of1 (rot5Nat x)).toFinset.filter
            fun u => wordContactMask seedEven seedOdd u = m), (t⁻¹) ^ specCount u) =
        ((pts.countP fun x => pointMaskNat (rot5Nat x) == m.val : ℕ) : ℝ) * (t⁻¹) ^ 5 := by
      have hsc : ∀ u ∈ ((pts.map fun x => word5Of1 (rot5Nat x)).toFinset.filter
            fun u => wordContactMask seedEven seedOdd u = m), (t⁻¹) ^ specCount u = (t⁻¹) ^ 5 := by
        intro u hu
        rw [Finset.mem_filter, List.mem_toFinset, List.mem_map] at hu
        rcases hu.1 with ⟨x, _, rfl⟩
        rw [specCount_word5Of1]
      rw [Finset.sum_congr rfl hsc, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hfilt_eq :
          ((pts.map fun x => word5Of1 (rot5Nat x)).toFinset.filter
            fun u => wordContactMask seedEven seedOdd u = m) =
          ((pts.filter fun x => pointMaskNat (rot5Nat x) == m.val).map
            fun x => word5Of1 (rot5Nat x)).toFinset := by
        ext u
        simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hm⟩
          refine ⟨x, ⟨hx, ?_⟩, rfl⟩
          rw [← wordContactMask_word5Of1 (rot5Nat_lt x), hm]
        · rintro ⟨x, ⟨hx, hm⟩, rfl⟩
          refine ⟨⟨x, hx, rfl⟩, ?_⟩
          apply Fin.ext
          rw [wordContactMask_word5Of1 (rot5Nat_lt x), hm]
      rw [hfilt_eq]
      have hnodup_f : ((pts.filter fun x => pointMaskNat (rot5Nat x) == m.val).map
          fun x => word5Of1 (rot5Nat x)).Nodup := by
        rw [List.nodup_map_iff_inj_on (hnodup.filter _)]
        intro x hx y hy
        exact hinj x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1
      rw [List.toFinset_card_of_nodup hnodup_f, List.length_map, List.countP_eq_length_filter]
    rw [hsum_eq]
    have hc := computeHist4_count pts
    fin_cases m <;> simp only [hist4OfCounts, Hist4Poly.get]
    · rw [← hc.1]; split_ifs with h0
      · simp [polyEval, beq_iff_eq.mp h0]
      · simp [polyEval]
    · rw [← hc.2.1]; split_ifs with h0
      · simp [polyEval, beq_iff_eq.mp h0]
      · simp [polyEval]
    · rw [← hc.2.2.1]; split_ifs with h0
      · simp [polyEval, beq_iff_eq.mp h0]
      · simp [polyEval]
    · rw [← hc.2.2.2]; split_ifs with h0
      · simp [polyEval, beq_iff_eq.mp h0]
      · simp [polyEval]

/-- Rotated `CodedBlock` for each of the 82 factors. -/
noncomputable def factorBlock (i : Fin 82) : CodedBlock seedEven seedOdd 1 :=
  codedBlockOfRot5 (allFactors_indep i)

lemma factorBlock_hist_eq (i : Fin 82) :
    (factorBlock i).hist = hist4OfCounts (factorHist4[i.val]!) := by
  have h := beq_iff_eq.mp (List.all_eq_true.mp factorHist4_ok i.val (List.mem_range.mpr i.isLt))
  simp [factorBlock, codedBlockOfRot5, h]

lemma factorBlock_sep {i j : Fin 82} (h : factorSepBool i.val j.val = true) :
    BlockSep seedEven seedOdd (factorBlock i) (factorBlock j) := by
  have hsep := factorSepBool_sound h
  intro u hu v hv
  simp only [factorBlock, codedBlockOfRot5, List.mem_toFinset, List.mem_map] at hu hv
  rcases hu with ⟨x, hx, rfl⟩
  rcases hv with ⟨y, hy, rfl⟩
  rw [pwSeparated_word5Of1_iff, adj5_rot5Nat]
  exact hsep x hx y hy

/-- Rotated `CodedBlock` for each of the 18 refinement DAG leaves. -/
noncomputable def dagLeafBlock (i : Fin 18) : CodedBlock seedEven seedOdd 1 :=
  codedBlockOfRot5 (allDagLeaves_indep i)

lemma dagLeafBlock_hist_eq (i : Fin 18) :
    (dagLeafBlock i).hist = hist4OfCounts (dagLeafHist4[i.val]!) := by
  have h := beq_iff_eq.mp (List.all_eq_true.mp dagLeafHist4_ok i.val (List.mem_range.mpr i.isLt))
  simp [dagLeafBlock, codedBlockOfRot5, h]

end C9aShannon.Factors
