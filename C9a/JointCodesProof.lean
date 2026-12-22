module

public import C9a.RefinementDAG
public import C9a.Side9Proof
public import C9a.PrivateDAGProof
public import C9a.JointData

@[expose] public section

namespace C9aShannon.JointCodes

open C9aShannon C9aShannon.Factors C9aShannon.Side9 C9aShannon.RefDAG
open C9aShannon.PrivDAGData C9aShannon.PrivateDAG C9aShannon.JointData C9aShannon.FastLookup

/-!
# Pillar 4b: Unified Private DAG & 384 Certified Joint Codes (`C9a/JointCodesProof.lean`)

Constructs and kernel-verifies:
1. Ordinary unrotated powers `seedXPow m` (`(N ∪ (A ∪ D))^m`, widths `1..9`).
2. All 384 joint shapes (`345` base + `39` `*`-omission variant shapes, using the 13-label public
   refinement DAG `RefinementDAG` and 30-tree compressed private DAG `PrivateDAGProof`) as
   pairwise-separated finite `ShapeWord` codes with exact `List (Option Bool)` role-profile
   polynomials (where `none` = private entry OR `*`-omitted public entry `emptyPW`, `some false` = P,
   `some true` = Q).
3. Symbolic `allShapeTables_nodup` and exact `closedPoly` definitions for `closedShape2` / `closedShape3`.
-/

/-! ## 1. Helper Lemmas for `Hist4Poly`, Nonzero `specCount`, & Unrotated `seedXBlock` -/

lemma polyEval_hist4_total (t : ℝ) (h : Hist4Poly) :
    polyEval t h.total =
      polyEval t h.m0 + polyEval t h.m1 + polyEval t h.m2 + polyEval t h.m3 := by
  unfold Hist4Poly.total Hist4Poly.roleP Hist4Poly.roleQ
  simp only [polyEval_add]; ring

lemma polyEval_hist4_conv_total (t : ℝ) (a b : Hist4Poly) :
    polyEval t (a.conv b).total = polyEval t a.total * polyEval t b.total := by
  rw [polyEval_hist4_total, polyEval_hist4_total, polyEval_hist4_total]
  unfold Hist4Poly.conv
  simp only [polyEval_sum, polyEval_add, polyEval_mul, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  ring

lemma polyEval_hist4_add_total (t : ℝ) (a b : Hist4Poly) :
    polyEval t (a.add b).total = polyEval t a.total + polyEval t b.total := by
  rw [polyEval_hist4_total, polyEval_hist4_total, polyEval_hist4_total]
  unfold Hist4Poly.add
  simp only [polyEval_add]; ring

/-- Check that every term in a polynomial has strictly positive degree (`d ≥ 1`). -/
def polyNoDeg0 (p : Poly) : Bool :=
  p.all fun x => decide (0 < x.1)

def histNoDeg0 (h : Hist4Poly) : Bool :=
  polyNoDeg0 h.m0 && polyNoDeg0 h.m1 && polyNoDeg0 h.m2 && polyNoDeg0 h.m3

private def polyCoeffSum : Poly → ℕ
  | [] => 0
  | (_, c) :: rest => c + polyCoeffSum rest

private lemma polyEval_le_coeffSum_mul_inv {t : ℝ} (ht : 1 < t) :
    ∀ {p : Poly}, polyNoDeg0 p = true → polyEval t p ≤ (polyCoeffSum p : ℝ) * t⁻¹
  | [], _ => by simp [polyEval, polyCoeffSum]
  | (d, c) :: rest, hp => by
    unfold polyNoDeg0 at hp
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    have ih := polyEval_le_coeffSum_mul_inv ht hp.2
    have ht0 : 0 < t := by linarith
    have hinv_pos : 0 < t⁻¹ := inv_pos.mpr ht0
    have hinv_le1 : t⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]; exact Or.inr ht.le
    have hpow_le : (t⁻¹) ^ (5 * d) ≤ t⁻¹ := by
      have h1 : 1 ≤ 5 * d := by omega
      calc (t⁻¹) ^ (5 * d) ≤ (t⁻¹) ^ 1 := pow_le_pow_of_le_one hinv_pos.le hinv_le1 h1
        _ = t⁻¹ := pow_one _
    simp only [polyEval, polyCoeffSum, Nat.cast_add]
    have hc : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    have hmul : (c : ℝ) * (t⁻¹) ^ (5 * d) ≤ (c : ℝ) * t⁻¹ :=
      mul_le_mul_of_nonneg_left hpow_le hc
    linarith

lemma codedBlock_specCount_pos {w : ℕ} (cb : CodedBlock seedEven seedOdd w)
    (hnd : histNoDeg0 cb.hist = true) {u : Word5 w} (hu : u ∈ cb.words) :
    0 < specCount u := by
  open scoped Classical in
  by_contra hnot
  have hsc0 : specCount u = 0 := by omega
  set m := wordContactMask seedEven seedOdd u
  set p := cb.hist.get m
  have hp_nd : polyNoDeg0 p = true := by
    have hall : ∀ m0 : Fin 4, polyNoDeg0 (cb.hist.get m0) = true := by
      intro ⟨v, hv⟩
      unfold histNoDeg0 at hnd
      simp only [Bool.and_eq_true] at hnd
      interval_cases v
      · exact hnd.1.1.1
      · exact hnd.1.1.2
      · exact hnd.1.2
      · exact hnd.2
    exact hall m
  set S : ℝ := (polyCoeffSum p : ℝ)
  set t : ℝ := S + 2
  have hS0 : 0 ≤ S := Nat.cast_nonneg _
  have ht1 : 1 < t := by linarith
  have ht0 : 0 < t := by linarith
  have hu_mem : u ∈ cb.words.filter (fun v => wordContactMask seedEven seedOdd v = m) :=
    Finset.mem_filter.mpr ⟨hu, rfl⟩
  have h1_le : (1 : ℝ) ≤ ∑ v ∈ cb.words.filter (fun v => wordContactMask seedEven seedOdd v = m),
      (t⁻¹) ^ specCount v := by
    calc (1 : ℝ) = (t⁻¹) ^ specCount u := by rw [hsc0, pow_zero]
      _ ≤ _ := Finset.single_le_sum (fun v _ => pow_nonneg (inv_nonneg.mpr ht0.le) _) hu_mem
  have hwt := cb.hist_ok t ht0 m
  have hle := polyEval_le_coeffSum_mul_inv ht1 hp_nd
  have hlt1 : S * t⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one ht0]; linarith
  linarith

private theorem all_root_no_deg0 :
    (List.range 9).all (fun k => (List.range 13).all fun lbl =>
      histNoDeg0 (DAGData.dagHistT.get ((DAGData.rootMaps[k]!).2[lbl]!))) = true := by
  decide +kernel

lemma rootBlock_specCount_pos (k : Fin 9) (lbl : Fin 13) {u : Word5 (k.val + 1)}
    (hu : u ∈ (rootBlock k lbl).words) : 0 < specCount u := by
  apply codedBlock_specCount_pos (rootBlock k lbl) _ hu
  have hk := List.all_eq_true.mp all_root_no_deg0 k.val (List.mem_range.mpr k.isLt)
  exact List.all_eq_true.mp hk lbl.val (List.mem_range.mpr lbl.isLt)

/-- Unrotated width-1 `CodedBlock` from any `IsIndepSet5 pts` (for `seedX = N ∪ A ∪ D`). -/
def computeHist4Raw (pts : List ℕ) : ℕ × ℕ × ℕ × ℕ :=
  pts.foldl (fun acc x =>
    match pointMaskNat x with
    | 0 => (acc.1 + 1, acc.2.1, acc.2.2.1, acc.2.2.2)
    | 1 => (acc.1, acc.2.1 + 1, acc.2.2.1, acc.2.2.2)
    | 2 => (acc.1, acc.2.1, acc.2.2.1 + 1, acc.2.2.2)
    | _ => (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2 + 1)) (0, 0, 0, 0)

private lemma computeHist4Raw_count (pts : List ℕ) :
    let h := computeHist4Raw pts
    h.1 = pts.countP (fun x => pointMaskNat x == 0) ∧
    h.2.1 = pts.countP (fun x => pointMaskNat x == 1) ∧
    h.2.2.1 = pts.countP (fun x => pointMaskNat x == 2) ∧
    h.2.2.2 = pts.countP (fun x => pointMaskNat x == 3) := by
  have hbound : ∀ x, pointMaskNat x ≤ 3 := by intro x; unfold pointMaskNat; split_ifs <;> omega
  have hgen : ∀ (l : List ℕ) (a0 a1 a2 a3 : ℕ),
      let r := l.foldl (fun acc x =>
        match pointMaskNat x with
        | 0 => (acc.1 + 1, acc.2.1, acc.2.2.1, acc.2.2.2)
        | 1 => (acc.1, acc.2.1 + 1, acc.2.2.1, acc.2.2.2)
        | 2 => (acc.1, acc.2.1, acc.2.2.1 + 1, acc.2.2.2)
        | _ => (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2 + 1)) (a0, a1, a2, a3)
      r.1 = a0 + l.countP (fun x => pointMaskNat x == 0) ∧
      r.2.1 = a1 + l.countP (fun x => pointMaskNat x == 1) ∧
      r.2.2.1 = a2 + l.countP (fun x => pointMaskNat x == 2) ∧
      r.2.2.2 = a3 + l.countP (fun x => pointMaskNat x == 3) := by
    intro l
    induction l with
    | nil => intro a0 a1 a2 a3; simp
    | cons x xs ih =>
      intro a0 a1 a2 a3
      simp only [List.foldl_cons, List.countP_cons]
      have hx := hbound x
      rcases hm : pointMaskNat x with _ | _ | _ | _ | k
      · have := ih (a0 + 1) a1 a2 a3; simpa [hm, Nat.add_assoc, Nat.add_comm] using this
      · have := ih a0 (a1 + 1) a2 a3; simpa [hm, Nat.add_assoc, Nat.add_comm] using this
      · have := ih a0 a1 (a2 + 1) a3; simpa [hm, Nat.add_assoc, Nat.add_comm] using this
      · have := ih a0 a1 a2 (a3 + 1); simpa [hm, Nat.add_assoc, Nat.add_comm] using this
      · omega
  simpa [computeHist4Raw] using hgen pts 0 0 0 0

noncomputable def codedBlockRaw {pts : List ℕ} (h : IsIndepSet5 pts) :
    CodedBlock seedEven seedOdd 1 where
  words := (pts.map word5Of1).toFinset
  valid := by
    intro u hu v hv hne
    rw [List.mem_toFinset, List.mem_map] at hu hv
    rcases hu with ⟨x, hx, rfl⟩; rcases hv with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun heq => hne (by subst heq; rfl)
    rw [pwSeparated_word5Of1_iff]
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
  hist := hist4OfCounts (computeHist4Raw pts)
  hist_ok := by
    open scoped Classical in
    intro t _ m
    have hnodup : pts.Nodup := by
      rw [List.nodup_iff_pairwise_ne]
      exact h.2.2.imp fun hxy => Nat.ne_of_lt hxy.1
    have hinj : ∀ x ∈ pts, ∀ y ∈ pts, word5Of1 x = word5Of1 y → x = y := by
      intro x hx y hy hEq
      apply decode5_inj (h.2.1 x hx) (h.2.1 y hy)
      funext j
      have := congrFun hEq (⟨0, by omega⟩, j)
      simpa [word5Of1] using this
    have hsum_eq :
        (∑ u ∈ ((pts.map word5Of1).toFinset.filter
            fun u => wordContactMask seedEven seedOdd u = m), (t⁻¹) ^ specCount u) =
        ((pts.countP fun x => pointMaskNat x == m.val : ℕ) : ℝ) * (t⁻¹) ^ 5 := by
      have hsc : ∀ u ∈ ((pts.map word5Of1).toFinset.filter
            fun u => wordContactMask seedEven seedOdd u = m), (t⁻¹) ^ specCount u = (t⁻¹) ^ 5 := by
        intro u hu
        rw [Finset.mem_filter, List.mem_toFinset, List.mem_map] at hu
        rcases hu.1 with ⟨x, _, rfl⟩; rw [specCount_word5Of1]
      rw [Finset.sum_congr rfl hsc, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hfilt_eq :
          ((pts.map word5Of1).toFinset.filter fun u => wordContactMask seedEven seedOdd u = m) =
          ((pts.filter fun x => pointMaskNat x == m.val).map word5Of1).toFinset := by
        ext u
        simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hm⟩
          refine ⟨x, ⟨hx, ?_⟩, rfl⟩
          rw [← wordContactMask_word5Of1 (h.2.1 x hx), hm]
        · rintro ⟨x, ⟨hx, hm⟩, rfl⟩
          refine ⟨⟨x, hx, rfl⟩, ?_⟩
          apply Fin.ext; rw [wordContactMask_word5Of1 (h.2.1 x hx), hm]
      rw [hfilt_eq]
      have hnodup_f : ((pts.filter fun x => pointMaskNat x == m.val).map word5Of1).Nodup := by
        rw [List.nodup_map_iff_inj_on (hnodup.filter _)]
        intro x hx y hy; exact hinj x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1
      rw [List.toFinset_card_of_nodup hnodup_f, List.length_map, List.countP_eq_length_filter]
    rw [hsum_eq]
    have hc := computeHist4Raw_count pts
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

/-- Unrotated seed block `factor_k` (`k : Fin 7`). -/
noncomputable def rawSeedBlock (k : Fin 7) : CodedBlock seedEven seedOdd 1 :=
  codedBlockRaw (allFactors_indep ⟨k.val, by omega⟩)

theorem rawSeed_123_sep :
    factorSepBool 1 2 = true ∧ factorSepBool 1 3 = true ∧ factorSepBool 2 3 = true := by
  decide +kernel

private theorem rawSeed_123_hist :
    computeHist4Raw FactorsData.factor_1 = (0, 322, 0, 0) ∧
    computeHist4Raw FactorsData.factor_2 = (0, 0, 19, 0) ∧
    computeHist4Raw FactorsData.factor_3 = (0, 0, 26, 0) := by
  decide +kernel

lemma rawSeedBlock_sep {i j : Fin 7} (h : factorSepBool i.val j.val = true) :
    BlockSep seedEven seedOdd (rawSeedBlock i) (rawSeedBlock j) := by
  have hsep := factorSepBool_sound h
  intro u hu v hv
  simp only [rawSeedBlock, codedBlockRaw, List.mem_toFinset, List.mem_map] at hu hv
  rcases hu with ⟨x, hx, rfl⟩; rcases hv with ⟨y, hy, rfl⟩
  rw [pwSeparated_word5Of1_iff]
  exact hsep x hx y hy

/-- Ordinary 5D seed `X = N ∪ (A ∪ D)` (`322` even + `45` odd = `367` words). -/
noncomputable def seedXBlock : CodedBlock seedEven seedOdd 1 :=
  CodedBlock.union seedEven seedOdd (rawSeedBlock ⟨1, by omega⟩)
    (CodedBlock.union seedEven seedOdd (rawSeedBlock ⟨2, by omega⟩) (rawSeedBlock ⟨3, by omega⟩)
      (rawSeedBlock_sep rawSeed_123_sep.2.2))
    (fun u hu v hv => by
      open scoped Classical in
      simp only [CodedBlock.union, Finset.mem_union] at hv
      rcases hv with hv2 | hv3
      · exact rawSeedBlock_sep rawSeed_123_sep.1 u hu v hv2
      · exact rawSeedBlock_sep rawSeed_123_sep.2.1 u hu v hv3)

private lemma rawSeedBlock_hist (k : Fin 7) :
    (rawSeedBlock k).hist = hist4OfCounts (computeHist4Raw FactorsData.allFactors[k.val]!) := rfl

lemma seedXBlock_hist : seedXBlock.hist = ⟨[], [(1, 322)], [(1, 45)], []⟩ := by
  change ((rawSeedBlock ⟨1, by omega⟩).hist).add
    (((rawSeedBlock ⟨2, by omega⟩).hist).add (rawSeedBlock ⟨3, by omega⟩).hist) = _
  rw [rawSeedBlock_hist, rawSeedBlock_hist, rawSeedBlock_hist]
  have hf1 : FactorsData.allFactors[1]! = FactorsData.factor_1 := by
    rw [getElem!_pos FactorsData.allFactors 1 (by decide)]; rfl
  have hf2 : FactorsData.allFactors[2]! = FactorsData.factor_2 := by
    rw [getElem!_pos FactorsData.allFactors 2 (by decide)]; rfl
  have hf3 : FactorsData.allFactors[3]! = FactorsData.factor_3 := by
    rw [getElem!_pos FactorsData.allFactors 3 (by decide)]; rfl
  rw [hf1, hf2, hf3, rawSeed_123_hist.1, rawSeed_123_hist.2.1, rawSeed_123_hist.2.2]
  decide

/-- `m`-fold Cartesian power `X^m` (`m ≥ 1`) for ordinary singleton codes `1, 11..18`. -/
noncomputable def seedXPowAux : (k : ℕ) → CodedBlock seedEven seedOdd (k + 1)
  | 0 => seedXBlock
  | k + 1 => CodedBlock.prod seedEven seedOdd (seedXPowAux k) seedXBlock

noncomputable def seedXPow : (m : ℕ) → 0 < m → CodedBlock seedEven seedOdd m
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | m + 1, _ => seedXPowAux m

def seedXPowHist : ℕ → Hist4Poly
  | 0 => ⟨[], [(0, 1)], [], []⟩
  | 1 => ⟨[], [(1, 322)], [(1, 45)], []⟩
  | m + 2 => (seedXPowHist (m + 1)).conv ⟨[], [(1, 322)], [(1, 45)], []⟩

lemma seedXPow_hist (m : ℕ) (hm : 0 < m) : (seedXPow m hm).hist = seedXPowHist m := by
  match m with
  | 0 => omega
  | 1 => exact seedXBlock_hist
  | m + 2 =>
    change ((seedXPow (m + 1) (Nat.succ_pos _)).hist).conv seedXBlock.hist = _
    rw [seedXPow_hist (m + 1) (Nat.succ_pos _), seedXBlock_hist]
    rfl

private theorem seedXPow_no_deg0 :
    (List.range 9).all (fun k => histNoDeg0 (seedXPowHist (k + 1))) = true := by
  decide +kernel

private theorem side9_no_deg0 :
    polyNoDeg0 Side9Data.side9PolyP && polyNoDeg0 Side9Data.side9PolyQ = true := by
  decide +kernel

lemma seedXPow_specCount_pos {m : ℕ} (hm : 0 < m) (hle : m ≤ 9) {u : Word5 m}
    (hu : u ∈ (seedXPow m hm).words) : 0 < specCount u := by
  apply codedBlock_specCount_pos (seedXPow m hm) _ hu
  rw [seedXPow_hist m hm]
  have h := List.all_eq_true.mp seedXPow_no_deg0 (m - 1) (List.mem_range.mpr (by omega))
  simpa [show m - 1 + 1 = m by omega] using h

lemma side9Code_specCount_pos {u : Word5 9} (hu : u ∈ side9Code.words) : 0 < specCount u := by
  open scoped Classical in
  by_contra hnot
  have hsc0 : specCount u = 0 := by omega
  have hnd := side9_no_deg0
  simp only [Bool.and_eq_true] at hnd
  have hp_nd : polyNoDeg0 (polyAdd Side9Data.side9PolyP Side9Data.side9PolyQ) = true := by
    have hadd : ∀ (k : ℕ) (p q : Poly), polyNoDeg0 p = true → polyNoDeg0 q = true →
        polyNoDeg0 (polyAddFuel k p q) = true := by
      intro k; induction k with
      | zero => intro _ _ _ _; rfl
      | succ k ih =>
        intro p q hp hq
        cases p with
        | nil => exact hq
        | cons a p =>
          cases q with
          | nil => exact hp
          | cons b q =>
            rcases a with ⟨d1, c1⟩; rcases b with ⟨d2, c2⟩
            unfold polyNoDeg0 at hp hq
            simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp hq
            unfold polyAddFuel
            split_ifs
            · unfold polyNoDeg0; simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨hp.1, ih p ((d2, c2) :: q) hp.2 (by simp [polyNoDeg0, hq.1, hq.2])⟩
            · unfold polyNoDeg0; simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨hq.1, ih ((d1, c1) :: p) q (by simp [polyNoDeg0, hp.1, hp.2]) hq.2⟩
            · dsimp +zetaHave
              split_ifs
              · exact ih p q hp.2 hq.2
              · unfold polyNoDeg0
                simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨hp.1, ih p q hp.2 hq.2⟩
    exact hadd _ _ _ hnd.1 hnd.2
  set p := polyAdd Side9Data.side9PolyP Side9Data.side9PolyQ
  set S : ℝ := (polyCoeffSum p : ℝ)
  set t : ℝ := S + 2
  have hS0 : 0 ≤ S := Nat.cast_nonneg _
  have ht1 : 1 < t := by linarith
  have ht0 : 0 < t := by linarith
  have h1_le : (1 : ℝ) ≤ pwWeight t side9Code.words := by
    unfold pwWeight
    calc (1 : ℝ) = (t⁻¹) ^ specCount u := by rw [hsc0, pow_zero]
      _ ≤ _ := Finset.single_le_sum (fun v _ => pow_nonneg (inv_nonneg.mpr ht0.le) _) hu
  have htot : pwWeight t side9Code.words = polyEval t p := by
    rw [CodedBlock.total_weight seedEven seedOdd side9Code ht0, polyEval_hist4_total,
        polyEval_add, ← side9Code_hist_P, ← side9Code_hist_Q]
    unfold Hist4Poly.roleP Hist4Poly.roleQ
    simp only [polyEval_add]; ring
  have hle := polyEval_le_coeffSum_mul_inv ht1 hp_nd
  have hlt1 : S * t⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one ht0]; linarith
  linarith

/-! ## 2. All 384 Joint Shapes (`jointShapes[0..383]`) → Certified `ShapeWord` Codes -/

/-- Check if entry `e : Int` denotes one of the 36 public pools (`1..18` or `101..118`). -/
def isPubPoolEntry (e : Int) : Bool :=
  decide ((1 ≤ e ∧ e ≤ 18) ∨ (101 ≤ e ∧ e ≤ 118))

/-- Physical width of a shape/policy entry `k : Int`:
    `-9..-1` → `-k`, `1..9` → `k`, `10..18` → `k - 9`, `19..48` → `privTreeWidths[k - 19]`,
    `101..118` → `(k - 101) % 9 + 1`. -/
def entryWidth (k : Int) : ℕ :=
  if k < 0 then (-k).toNat
  else if k ≤ 9 then k.toNat
  else if k ≤ 18 then (k - 9).toNat
  else if k ≤ 48 then privTreeWidths[(k - 19).toNat]!
  else (k - 101).toNat % 9 + 1

lemma entryWidth_pos_check :
    (List.range numJointShapes).all (fun i =>
      (jointShapes[i]!).all fun k => decide (0 < entryWidth k) && decide (entryWidth k ≤ 15)) = true := by
  decide +kernel

/-- 13-row separation bitmask matrix for the 13 public root labels (`A..Z, J, K`). -/
def rootEdgeMat : Array ℕ :=
  (List.range 13).foldl (fun acc i =>
    let row := (List.range 13).foldl (fun m j => if isRootEdge i j then m ||| (1 <<< j) else m) 0
    acc.push row) #[]

def edgeBit (mat : Array ℕ) (i j : ℕ) : Bool :=
  fastBit (mat[i]!) j

private theorem rootEdgeMat_spec :
    ∀ a b : Fin 13, edgeBit rootEdgeMat a.val b.val = isRootEdge a.val b.val := by
  decide +kernel

/-- 13-row separation bitmask matrix for a shape entry `k` (`1..9` public or `19..48` private). -/
def entryEdgeMat (k : Int) : Array ℕ :=
  if k ≤ 9 then rootEdgeMat
  else privEdgeMats[(k - 19).toNat]!

/-- Check whether two rowset rows separate across a multi-entry shape `sh`. -/
def shapeRowsApart (sh : List Int) (r1 r2 : List (Option ℕ)) : Bool :=
  (sh.zip (r1.zip r2)).any fun (k, (o1, o2)) =>
    match o1, o2 with
    | some a, some b => edgeBit (entryEdgeMat k) a b
    | _, _ => false

def checkRowsetSep (sh : List Int) : List (List (Option ℕ)) → Bool
  | [] => true
  | r :: rest => rest.all (shapeRowsApart sh r) && checkRowsetSep sh rest

def rowsetForShape (sid : ℕ) : List (List (Option ℕ)) :=
  rowsets[shapeRowsetId[sid]!]!

/-- Check ALL 384 joint shapes: valid entries, valid lengths (`1, 3, 4`), valid rowset indices,
    and pairwise row separation across all 13 labels! -/
def checkAll384Shapes : Bool :=
  (jointShapes.size == numJointShapes) &&
  (shapeRowsetId.size == numJointShapes) &&
  (List.range numJointShapes).all fun i =>
    let sh := jointShapes[i]!
    decide (shapeRowsetId[i]! < rowsets.size) &&
    if sh.length == 1 then
      let k := sh[0]!
      decide (-9 ≤ k ∧ k < 0) || decide (k = 1) || decide (k = 9) || decide (11 ≤ k ∧ k ≤ 18)
    else
      (sh.length == 3 || sh.length == 4) &&
      sh.all (fun k => decide ((1 ≤ k ∧ k ≤ 9) ∨ (19 ≤ k ∧ k ≤ 48))) &&
      (rowsetForShape i).all (fun r => r.length == sh.length &&
        (sh.zip r).all fun (_, o) =>
          match o with | none => true | some a => decide (a < 13)) &&
      checkRowsetSep sh (rowsetForShape i)

theorem all_384_shapes_ok : checkAll384Shapes = true := by decide +kernel

/-- Exact role-profile `(none / some false / some true)` polynomial table for entry `(k, o)`.
    - Private entry (`k > 18`): always `none` (`*` → `[(0,1)]`, `some a` → `pPolyAt`).
    - Public entry (`1 ≤ k ≤ 9`): `none` (`*`-omission!) → `(none, [(0, 1)])`;
      `some a` → `(some false, h.roleP)` and/or `(some true, h.roleQ)`. -/
def entryRolePolys (k : Int) (o : Option ℕ) : List (Option Bool × Poly) :=
  if k > 18 then
    let p := match o with
      | none => [(0, 1)]
      | some a => privPolyT.get ((privRoots[(k - 19).toNat]!)[a]!)
    if p.isEmpty then [] else [(none, p)]
  else
    match o with
    | none => [(none, [(0, 1)])]
    | some a =>
      let h := DAGData.dagHistT.get ((DAGData.rootMaps[(k - 1).toNat]!).2[a]!)
      let p0 := h.roleP
      let p1 := h.roleQ
      (if p0.isEmpty then [] else [(some false, p0)]) ++
      (if p1.isEmpty then [] else [(some true, p1)])

def addRolePoly (roles : List (Option Bool)) (p : Poly) :
    List (List (Option Bool) × Poly) → List (List (Option Bool) × Poly)
  | [] => [(roles, p)]
  | (r, q) :: rest =>
    if r == roles then (r, polyAdd q p) :: rest
    else (r, q) :: addRolePoly roles p rest

def rowRolePolys : List (Int × Option ℕ) → List (List (Option Bool) × Poly)
  | [] => [([], [(0, 1)])]
  | (k, o) :: rest =>
    let tail := rowRolePolys rest
    (entryRolePolys k o).foldr (fun (b, p) acc =>
      tail.foldr (fun (rs, q) acc2 =>
        addRolePoly (b :: rs) (polyMul p q) acc2) acc) []

def computeShapeTable (sid : ℕ) : List (List (Option Bool) × Poly) :=
  let sh := jointShapes[sid]!
  if sh.length == 1 then
    let k := sh[0]!
    if k < 0 then [([some false], [(0, 1)])]
    else if k == 1 then [([some false], [(1, 322)]), ([some true], [(1, 45)])]
    else if k == 9 then [([some false], Side9Data.side9PolyP), ([some true], Side9Data.side9PolyQ)]
    else
      let h := seedXPowHist (k - 9).toNat
      [([some false], h.roleP), ([some true], h.roleQ)]
  else
    (rowsetForShape sid).foldr (fun r acc =>
      (rowRolePolys (sh.zip r)).foldr (fun (rs, p) acc2 => addRolePoly rs p acc2) acc) []

/-- Precomputed exact role-profile tables for all 384 joint shapes! -/
def allShapeTables : Array (List (List (Option Bool) × Poly)) :=
  Array.ofFn (n := numJointShapes) fun i => computeShapeTable i.val

lemma allShapeTables_getElem! (sid : ℕ) (hsid : sid < numJointShapes) :
    allShapeTables[sid]! = computeShapeTable sid := by
  unfold allShapeTables
  rw [getElem!_pos _ sid (by simp [hsid]), Array.getElem_ofFn]

/-- Lookup the exact polynomial of role profile `roles` in shape `sid` (empty `[]` if absent). -/
def lookupShapePoly (sid : ℕ) (roles : List (Option Bool)) : Poly :=
  match (allShapeTables[sid]!).find? (fun p => p.1 == roles) with
  | some (_, poly) => poly
  | none => []

/-- Closed internal codes `P(2), Q(2), P(3), Q(3)` polynomials directly from `allShapeTables`! -/
def closedPoly (is3 : Bool) (isQ : Bool) : Poly :=
  let sid := if is3 then closedShape3 else closedShape2
  let pos := if is3 then closedPos3 else closedPos2
  (allShapeTables[sid]!).foldr (fun (rs, p) acc =>
    if rs[pos]! == some isQ then polyAdd p acc else acc) []

/-! ## 3. Constructive `ShapeWord` Codes & Exact Role-Profile Weight Theorem -/

/-- A multi-entry tuple partial word for shape `sh : List Int`. -/
abbrev ShapeWord (sh : List Int) :=
  ∀ idx : Fin sh.length, Word5 (entryWidth (sh.get idx))

/-- Two `ShapeWord`s separate iff they separate in at least one entry. -/
def ShapeSep {sh : List Int} (u v : ShapeWord sh) : Prop :=
  ∃ idx : Fin sh.length, PWSeparated (u idx) (v idx)

/-- Total specified-letter count across all entries of a `ShapeWord`. -/
def shapeSpecCount {sh : List Int} (u : ShapeWord sh) : ℕ :=
  ∑ idx : Fin sh.length, specCount (u idx)

/-- Role profile (`List (Option Bool)`) of a `ShapeWord`:
    - Private entries (`k > 18`): `none`.
    - Negative wildcard singletons (`k < 0`): `some false`.
    - Positive public entries: `none` iff `specCount (u idx) = 0` (`*`-omission `emptyPW`),
      otherwise `some (Q?)` from contact mask `0 ∨ 2`. -/
noncomputable def shapeRoles {sh : List Int} (u : ShapeWord sh) : List (Option Bool) :=
  open scoped Classical in
  (List.finRange sh.length).map fun idx =>
    if sh.get idx > 18 then none
    else if sh.get idx < 0 then some false
    else if specCount (u idx) = 0 then none
    else some (decide (wordContactMask seedEven seedOdd (u idx) = ⟨0, by omega⟩ ∨
                       wordContactMask seedEven seedOdd (u idx) = ⟨2, by omega⟩))

/-- Helper: `lookup` into an `addRolePoly` association list sums polynomials with matching key. -/
def assocLookup (roles : List (Option Bool)) : List (List (Option Bool) × Poly) → Poly
  | [] => []
  | (r, p) :: rest => if r == roles then p else assocLookup roles rest

lemma assocLookup_addRolePoly (t : ℝ) (r0 roles : List (Option Bool)) (p : Poly)
    (l : List (List (Option Bool) × Poly)) (hnodup : (l.map Prod.fst).Nodup) :
    polyEval t (assocLookup roles (addRolePoly r0 p l)) =
      (if r0 = roles then polyEval t p else 0) + polyEval t (assocLookup roles l) := by
  induction l with
  | nil =>
    simp only [addRolePoly, assocLookup, beq_iff_eq]
    split_ifs <;> simp [polyEval]
  | cons hd tl ih =>
    rcases hd with ⟨r, q⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    unfold addRolePoly
    by_cases hrr : r = r0
    · subst hrr
      simp only [beq_self_eq_true, ↓reduceIte, assocLookup, beq_iff_eq]
      split_ifs with hrq
      · rw [polyEval_add]; ring
      · simp
    · have hbeq : (r == r0) = false := beq_false_of_ne hrr
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, assocLookup, beq_iff_eq]
      by_cases hrq : r = roles
      · subst hrq
        have hne : r0 ≠ r := Ne.symm hrr
        simp [hne]
      · simp only [hrq, ↓reduceIte]
        exact ih hnodup.2

lemma addRolePoly_nodup (r0 : List (Option Bool)) (p : Poly) (l : List (List (Option Bool) × Poly))
    (hnodup : (l.map Prod.fst).Nodup) :
    ((addRolePoly r0 p l).map Prod.fst).Nodup := by
  induction l with
  | nil => simp [addRolePoly]
  | cons hd tl ih =>
    rcases hd with ⟨r, q⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    unfold addRolePoly
    by_cases hrr : r = r0
    · subst hrr; simp [hnodup.1, hnodup.2]
    · have hbeq : (r == r0) = false := beq_false_of_ne hrr
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnodup.2⟩
      intro hmem
      have hsub : ∀ (m : List (List (Option Bool) × Poly)) (k : List (Option Bool)),
          k ∈ (addRolePoly r0 p m).map Prod.fst → k = r0 ∨ k ∈ m.map Prod.fst := by
        intro m
        induction m with
        | nil => intro k hk; simp [addRolePoly] at hk; exact Or.inl hk
        | cons x xs ihm =>
          intro k hk
          rcases x with ⟨rx, qx⟩
          unfold addRolePoly at hk
          split_ifs at hk with hrx
          · simp only [List.map_cons, List.mem_cons] at hk ⊢
            exact Or.inr hk
          · simp only [List.map_cons, List.mem_cons] at hk ⊢
            rcases hk with rfl | hkt
            · exact Or.inr (Or.inl rfl)
            · rcases ihm k hkt with rfl | hx
              · exact Or.inl rfl
              · exact Or.inr (Or.inr hx)
      rcases hsub tl r hmem with heq | hin
      · exact hrr heq
      · exact hnodup.1 hin

lemma assocLookup_eq_find (roles : List (Option Bool)) (l : List (List (Option Bool) × Poly)) :
    assocLookup roles l =
      match l.find? (fun p => p.1 == roles) with
      | some (_, poly) => poly
      | none => [] := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨r, q⟩
    simp only [assocLookup, List.find?]
    cases hr : (r == roles) <;> simp [ih]

/-- Symbolic `Nodup` for ALL 384 computed shape tables (zero kernel reduction needed in `JointEmbed`!). -/
theorem allShapeTables_nodup (sid : Fin numJointShapes) :
    ((allShapeTables[sid.val]!).map Prod.fst).Nodup := by
  rw [allShapeTables_getElem! sid.val sid.isLt]
  unfold computeShapeTable
  generalize jointShapes[sid.val]! = sh
  dsimp +zetaHave
  by_cases hlen1 : (sh.length == 1) = true
  · simp only [hlen1]; split_ifs <;> simp
  · simp only [hlen1, ↓reduceIte]
    have hadd_list_nd : ∀ (l : List (List (Option Bool) × Poly)) (acc : List (List (Option Bool) × Poly)),
        (acc.map Prod.fst).Nodup →
        ((l.foldr (fun x a => addRolePoly x.1 x.2 a) acc).map Prod.fst).Nodup := by
      intro l; induction l with
      | nil => intro acc h; exact h
      | cons x xs ihx => intro acc h; simp only [List.foldr_cons]; exact addRolePoly_nodup _ _ _ (ihx acc h)
    generalize rowsetForShape sid.val = rs_list
    induction rs_list with
    | nil => exact List.nodup_nil
    | cons r rest ih =>
      simp only [List.foldr_cons]
      exact hadd_list_nd _ _ ih

/-- Certified `Finset (Word5 (entryWidth k))` for a multi-entry shape component `(k, o)`. -/
noncomputable def entryWordSet (k : Int) (o : Option ℕ)
    (hk : (1 ≤ k ∧ k ≤ 9) ∨ (19 ≤ k ∧ k ≤ 48))
    (ho : match o with | none => True | some a => a < 13) :
    Finset (Word5 (entryWidth k)) :=
  open scoped Classical in
  match o, ho with
  | none, _ => {emptyPW (Fin (entryWidth k) × Fin 5)}
  | some a, ha =>
    if hle : k ≤ 9 then
      have hweq : (k - 1).toNat + 1 = entryWidth k := by unfold entryWidth; split_ifs <;> omega
      (rootBlock ⟨(k - 1).toNat, by omega⟩ ⟨a, ha⟩).words.image (castWord5 hweq)
    else
      have hweq : privTreeWidths[(k - 19).toNat]! = entryWidth k := by
        unfold entryWidth; split_ifs <;> omega
      (privWords ⟨(k - 19).toNat, by omega⟩ ⟨a, ha⟩).image (castWord5 hweq)

lemma entryWordSet_valid (k : Int) (o : Option ℕ)
    (hk : (1 ≤ k ∧ k ≤ 9) ∨ (19 ≤ k ∧ k ≤ 48))
    (ho : match o with | none => True | some a => a < 13) :
    IsPartialCode (entryWordSet k o hk ho) := by
  open scoped Classical in
  cases o with
  | none =>
    intro u hu v hv hne
    simp only [entryWordSet, Finset.mem_singleton] at hu hv
    subst hu; subst hv; exact absurd rfl hne
  | some a =>
    unfold entryWordSet
    split_ifs with hle
    · intro u hu v hv hne
      rw [Finset.mem_image] at hu hv
      rcases hu with ⟨u0, hu0, rfl⟩; rcases hv with ⟨v0, hv0, rfl⟩
      exact pwSeparated_castWord5 _ ((rootBlock ⟨(k - 1).toNat, by omega⟩ ⟨a, ho⟩).valid u0 hu0 v0 hv0
        fun e => hne (by subst e; rfl))
    · intro u hu v hv hne
      rw [Finset.mem_image] at hu hv
      rcases hu with ⟨u0, hu0, rfl⟩; rcases hv with ⟨v0, hv0, rfl⟩
      exact pwSeparated_castWord5 _ (privWords_valid ⟨(k - 19).toNat, by omega⟩ ⟨a, ho⟩ u0 hu0 v0 hv0
        fun e => hne (by subst e; rfl))

lemma entryWordSet_sep {k : Int} {o1 o2 : Option ℕ}
    (hk : (1 ≤ k ∧ k ≤ 9) ∨ (19 ≤ k ∧ k ≤ 48))
    (ho1 : match o1 with | none => True | some a => a < 13)
    (ho2 : match o2 with | none => True | some a => a < 13)
    (h : (match (motive := Option ℕ → Option ℕ → Bool) o1, o2 with
          | some a, some b => edgeBit (entryEdgeMat k) a b | _, _ => false) = true) :
    ∀ u ∈ entryWordSet k o1 hk ho1, ∀ v ∈ entryWordSet k o2 hk ho2, PWSeparated u v := by
  open scoped Classical in
  cases o1 with
  | none => cases h
  | some a =>
    cases o2 with
    | none => cases h
    | some b =>
      dsimp only at h
      unfold entryEdgeMat at h
      unfold entryWordSet
      by_cases hle : k ≤ 9
      · simp only [hle, ↓reduceIte, ↓reduceDIte] at h ⊢
        rw [rootEdgeMat_spec ⟨a, ho1⟩ ⟨b, ho2⟩] at h
        intro u hu v hv
        rw [Finset.mem_image] at hu hv
        rcases hu with ⟨u0, hu0, rfl⟩; rcases hv with ⟨v0, hv0, rfl⟩
        exact pwSeparated_castWord5 _ (rootBlock_sep ⟨(k - 1).toNat, by omega⟩ ⟨a, ho1⟩ ⟨b, ho2⟩ h u0 hu0 v0 hv0)
      · simp only [hle, ↓reduceIte, ↓reduceDIte] at h ⊢
        intro u hu v hv
        rw [Finset.mem_image] at hu hv
        rcases hu with ⟨u0, hu0, rfl⟩; rcases hv with ⟨v0, hv0, rfl⟩
        exact pwSeparated_castWord5 _ (privWords_sep ⟨(k - 19).toNat, by omega⟩ ⟨a, ho1⟩ ⟨b, ho2⟩ h u0 hu0 v0 hv0)

lemma entryWordSet_roleWt (k : Int) (o : Option ℕ)
    (hk : (1 ≤ k ∧ k ≤ 9) ∨ (19 ≤ k ∧ k ≤ 48))
    (ho : match o with | none => True | some a => a < 13)
    (t : ℝ) (ht : 0 < t) (b : Option Bool) :
    (open scoped Classical in
      ∑ u ∈ (entryWordSet k o hk ho).filter (fun u =>
        (if k > 18 then none
         else if k < 0 then some false
         else if specCount u = 0 then none
         else some (decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                            wordContactMask seedEven seedOdd u = ⟨2, by omega⟩))) = b),
        (t⁻¹) ^ (specCount u)) =
    polyEval t (match (entryRolePolys k o).find? (fun p => p.1 == b) with
      | some (_, p) => p | none => []) := by
  open scoped Classical in
  have hnotneg : ¬ (k < 0) := by omega
  by_cases hgt : k > 18
  · have hle : ¬ k ≤ 9 := by omega
    cases b with
    | some bv =>
      have hempty : ((entryWordSet k o hk ho).filter fun u =>
          (if k > 18 then none
           else if k < 0 then some false
           else if specCount u = 0 then none
           else some (decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                              wordContactMask seedEven seedOdd u = ⟨2, by omega⟩))) = some bv) = ∅ := by
        ext u; simp [hgt]
      rw [hempty, Finset.sum_empty]
      unfold entryRolePolys; simp only [hgt, ↓reduceIte]
      split_ifs <;> simp [polyEval]
    | none =>
      have hall_n : ((entryWordSet k o hk ho).filter fun u =>
          (if k > 18 then none
           else if k < 0 then some false
           else if specCount u = 0 then none
           else some (decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                              wordContactMask seedEven seedOdd u = ⟨2, by omega⟩))) = none) =
          entryWordSet k o hk ho := by
        ext u; simp [hgt]
      rw [hall_n]
      unfold entryWordSet entryRolePolys
      simp only [hle, hgt, ↓reduceDIte, ↓reduceIte]
      cases o with
      | none => simp [specCount_emptyPW, polyEval]
      | some a =>
        rw [Finset.sum_image (fun x _ y _ h => castWord5_inj _ h)]
        simp_rw [specCount_castWord5]
        change pwWeight t (privWords ⟨(k - 19).toNat, by omega⟩ ⟨a, ho⟩) = _
        rw [privWords_weight ⟨(k - 19).toNat, by omega⟩ ⟨a, ho⟩ t ht]
        set p := privPolyT.get ((privRoots[(k - 19).toNat]!)[a]!)
        cases hp : p.isEmpty with
        | true =>
          have hnil : p = [] := List.isEmpty_iff.mp hp
          simp [hnil, polyEval, PrivDAGCheck.pPolyAt, p]
        | false => simp [PrivDAGCheck.pPolyAt, p]
  · have hle : k ≤ 9 := by omega
    cases o with
    | none =>
      unfold entryWordSet entryRolePolys
      simp only [hgt, hnotneg, ↓reduceIte, Finset.filter_singleton, specCount_emptyPW]
      cases b with
      | none => simp [specCount_emptyPW, polyEval]
      | some bv => simp [polyEval]
    | some a =>
      let rb := rootBlock ⟨(k - 1).toNat, by omega⟩ ⟨a, ho⟩
      have hweq : (k - 1).toNat + 1 = entryWidth k := by
        simp only [entryWidth, hnotneg, hle, ↓reduceIte]; omega
      have hpos_rb : ∀ u0 ∈ rb.words, specCount u0 ≠ 0 := fun u0 hu0 =>
        Nat.ne_of_gt (rootBlock_specCount_pos ⟨(k - 1).toNat, by omega⟩ ⟨a, ho⟩ hu0)
      unfold entryWordSet entryRolePolys
      simp only [hle, hgt, hnotneg, ↓reduceDIte, ↓reduceIte]
      set h := DAGData.dagHistT.get ((DAGData.rootMaps[(k - 1).toNat]!).2[a]!)
      have hhist : rb.hist = h := rfl
      cases b with
      | none =>
        have hempty : ((rb.words.image (castWord5 hweq)).filter fun u =>
            (if specCount u = 0 then none
             else some (decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                                wordContactMask seedEven seedOdd u = ⟨2, by omega⟩))) = none) = ∅ := by
          ext u; simp only [Finset.mem_filter, Finset.mem_image, Finset.notMem_empty, iff_false, not_and]
          rintro ⟨u0, hu0, rfl⟩
          rw [specCount_castWord5]
          simp [hpos_rb u0 hu0]
        rw [hempty, Finset.sum_empty]
        cases hp0 : h.roleP.isEmpty <;> cases hp1 : h.roleQ.isEmpty <;> simp [polyEval, List.find?]
      | some bv =>
        have hfilt_img : ((rb.words.image (castWord5 hweq)).filter fun u =>
            (if specCount u = 0 then none
             else some (decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                                wordContactMask seedEven seedOdd u = ⟨2, by omega⟩))) = some bv) =
            (rb.words.filter fun u0 =>
              decide (wordContactMask seedEven seedOdd u0 = ⟨0, by omega⟩ ∨
                      wordContactMask seedEven seedOdd u0 = ⟨2, by omega⟩) = bv).image (castWord5 hweq) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨u0, hu0, rfl⟩, hcond⟩
            rw [specCount_castWord5] at hcond
            simp only [hpos_rb u0 hu0, ↓reduceIte, Option.some.injEq, wordContactMask_castWord5] at hcond
            exact ⟨u0, ⟨hu0, hcond⟩, rfl⟩
          · rintro ⟨u0, ⟨hu0, hcond⟩, rfl⟩
            refine ⟨⟨u0, hu0, rfl⟩, ?_⟩
            rw [specCount_castWord5]
            simp only [hpos_rb u0 hu0, ↓reduceIte, Option.some.injEq, wordContactMask_castWord5]
            exact hcond
        rw [hfilt_img, Finset.sum_image (fun x _ y _ h => castWord5_inj hweq h)]
        simp_rw [specCount_castWord5]
        cases bv with
        | false =>
          have hfilt : (rb.words.filter fun u0 => decide (wordContactMask seedEven seedOdd u0 = ⟨0, by omega⟩ ∨
              wordContactMask seedEven seedOdd u0 = ⟨2, by omega⟩) = false) = rb.roleP := by
            ext u0; simp only [CodedBlock.roleP, Finset.mem_filter, decide_eq_false_iff_not, not_or]
            constructor
            · rintro ⟨hu, h0, h2⟩
              refine ⟨hu, ?_⟩
              rcases hmu : wordContactMask seedEven seedOdd u0 with ⟨v, hv⟩
              interval_cases v
              · exact absurd (Fin.ext rfl) (hmu ▸ h0)
              · exact Or.inl rfl
              · exact absurd (Fin.ext rfl) (hmu ▸ h2)
              · exact Or.inr rfl
            · rintro ⟨hu, hm | hm⟩ <;> refine ⟨hu, ?_, ?_⟩ <;> intro heq <;> rw [hm] at heq <;> cases heq
          rw [hfilt]; change pwWeight t rb.roleP = _
          rw [CodedBlock.roleP_weight seedEven seedOdd rb ht, hhist]
          cases hp0 : h.roleP.isEmpty with
          | true =>
            have hnil : h.roleP = [] := List.isEmpty_iff.mp hp0
            cases hp1 : h.roleQ.isEmpty <;> simp [hnil, polyEval, List.find?]
          | false =>
            cases hp1 : h.roleQ.isEmpty <;> simp
        | true =>
          have hfilt : (rb.words.filter fun u0 => decide (wordContactMask seedEven seedOdd u0 = ⟨0, by omega⟩ ∨
              wordContactMask seedEven seedOdd u0 = ⟨2, by omega⟩) = true) = rb.roleQ := by
            ext u0; simp [CodedBlock.roleQ]
          rw [hfilt]; change pwWeight t rb.roleQ = _
          rw [CodedBlock.roleQ_weight seedEven seedOdd rb ht, hhist]
          cases hp0 : h.roleP.isEmpty <;> cases hp1 : h.roleQ.isEmpty with
          | true =>
            have hnil : h.roleQ = [] := List.isEmpty_iff.mp hp1
            simp [hnil, polyEval, List.find?]
          | false => simp [List.find?]

/-- **Master Joint-Code Existence Theorem**:
    Every one of the 384 joint shapes `sid : Fin numJointShapes` admits a genuine `ShapeSep`-separated
    finite code `W : Finset (ShapeWord sh)` whose exact `List (Option Bool)` role-profile weight at
    every `t > 0` equals `polyEval t (lookupShapePoly sid.val roles)`! -/
theorem shape_codes_exist (sid : Fin numJointShapes) :
    let sh := jointShapes[sid.val]!
    ∃ (W : Finset (ShapeWord sh)),
      (∀ u ∈ W, ∀ v ∈ W, u ≠ v → ShapeSep u v) ∧
      (∀ t : ℝ, 0 < t → ∀ roles : List (Option Bool),
        (open scoped Classical in
          ∑ u ∈ W.filter (fun u => shapeRoles u = roles), (t⁻¹) ^ (shapeSpecCount u)) =
        polyEval t (lookupShapePoly sid.val roles)) := by
  have h384 := all_384_shapes_ok
  unfold checkAll384Shapes at h384
  simp only [Bool.and_eq_true, beq_iff_eq] at h384
  have hsh := List.all_eq_true.mp h384.2 sid.val (List.mem_range.mpr sid.isLt)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsh
  have hsh_body := hsh.2
  have htbl_eq : allShapeTables[sid.val]! = computeShapeTable sid.val :=
    allShapeTables_getElem! sid.val sid.isLt
  dsimp only
  generalize hsh_def : jointShapes[sid.val]! = sh
  rw [hsh_def] at hsh_body
  by_cases hlen1 : sh.length = 1
  · -- Singleton shapes (`-9..-1`, `1`, `9`, `11..18`)!
    generalize hk_def : sh[0]! = k
    have hcb_ex : ∃ (cb : CodedBlock seedEven seedOdd (entryWidth k)),
        ∀ t : ℝ, 0 < t → ∀ b : Option Bool,
          (open scoped Classical in
            ∑ u ∈ cb.words.filter (fun u =>
              (if k > 18 then none
               else if k < 0 then some false
               else if specCount u = 0 then none
               else some (decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                                  wordContactMask seedEven seedOdd u = ⟨2, by omega⟩))) = b),
              (t⁻¹) ^ specCount u) =
          polyEval t (lookupShapePoly sid.val [b]) := by
      have hk_ok : (-9 ≤ k ∧ k < 0) ∨ k = 1 ∨ k = 9 ∨ (11 ≤ k ∧ k ≤ 18) := by
        simp only [hlen1, hk_def, ↓reduceIte,
          Bool.or_eq_true, decide_eq_true_eq] at hsh_body
        rcases hsh_body with ((h | h) | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      have hkn18 : ¬ k > 18 := by omega
      have hcomp : computeShapeTable sid.val =
          if k < 0 then [([some false], [(0, 1)])]
          else if k == 1 then [([some false], [(1, 322)]), ([some true], [(1, 45)])]
          else if k == 9 then [([some false], Side9Data.side9PolyP), ([some true], Side9Data.side9PolyQ)]
          else let h := seedXPowHist (k - 9).toNat; [([some false], h.roleP), ([some true], h.roleQ)] := by
        unfold computeShapeTable; rw [hsh_def]; dsimp +zetaHave; rw [hk_def]; simp [hlen1]
      rcases hk_ok with ⟨h1, h2⟩ | hk1 | hk9 | ⟨h1, h2⟩
      · -- Negative wildcard `-9..-1`
        have hwpos : 0 < entryWidth k := by unfold entryWidth; simp [h2]
        refine ⟨CodedBlock.wild seedEven seedOdd seedEven_nonempty seedOdd_nonempty hwpos, ?_⟩
        open scoped Classical in
        intro t _ b
        unfold lookupShapePoly
        rw [htbl_eq, hcomp]
        simp only [h2, ↓reduceIte, hkn18]
        cases b with
        | none =>
          simp [CodedBlock.wild, polyEval, List.find?]
        | some bv =>
          cases bv with
          | false =>
            simp [CodedBlock.wild, specCount_emptyPW, polyEval, List.find?]
          | true =>
            simp [CodedBlock.wild, polyEval, List.find?]
      · -- `k = 1`: `seedXBlock`
        have hweq : 1 = entryWidth k := by rw [hk1]; rfl
        refine ⟨hweq ▸ seedXBlock, ?_⟩
        open scoped Classical in
        intro t ht b
        unfold lookupShapePoly; rw [htbl_eq, hcomp]
        have hcast_wt : ∀ {w1 w2 : ℕ} (h : w1 = w2) (A : CodedBlock seedEven seedOdd w1),
            (∑ u ∈ (h ▸ A : CodedBlock seedEven seedOdd w2).words.filter (fun u =>
                (if specCount u = 0 then none
                 else some (decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                                    wordContactMask seedEven seedOdd u = ⟨2, by omega⟩))) = b), (t⁻¹) ^ specCount u) =
            (∑ u ∈ A.words.filter (fun u =>
                (if specCount u = 0 then none
                 else some (decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                                    wordContactMask seedEven seedOdd u = ⟨2, by omega⟩))) = b), (t⁻¹) ^ specCount u) := by
          intro w1 w2 h A; subst h; rfl
        have hnotneg : ¬ k < 0 := by omega
        simp only [hkn18, hnotneg, ↓reduceIte]
        rw [hcast_wt hweq, hk1]
        simp only [beq_self_eq_true, ↓reduceIte]
        have hpos_x : ∀ u ∈ seedXBlock.words, specCount u ≠ 0 := fun u hu =>
          Nat.ne_of_gt (seedXPow_specCount_pos (m := 1) (by omega) (by omega) hu)
        cases b with
        | none =>
          have hempty : (seedXBlock.words.filter fun u =>
              (if specCount u = 0 then none
               else some (decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                                  wordContactMask seedEven seedOdd u = ⟨2, by omega⟩))) = none) = ∅ := by
            ext u; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hu; simp [hpos_x u hu]
          rw [hempty, Finset.sum_empty]; simp [polyEval, List.find?]
        | some bv =>
          cases bv with
          | false =>
            have hf : (seedXBlock.words.filter fun u =>
                (if specCount u = 0 then none
                 else some (decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                                    wordContactMask seedEven seedOdd u = ⟨2, by omega⟩))) = some false) = seedXBlock.roleP := by
              ext u; simp only [CodedBlock.roleP, Finset.mem_filter]
              constructor
              · rintro ⟨hu, hcond⟩
                simp only [hpos_x u hu, ↓reduceIte, Option.some.injEq, decide_eq_false_iff_not, not_or] at hcond
                refine ⟨hu, ?_⟩
                rcases hmu : wordContactMask seedEven seedOdd u with ⟨v, hv⟩
                interval_cases v
                · exact absurd (Fin.ext rfl) (hmu ▸ hcond.1)
                · exact Or.inl rfl
                · exact absurd (Fin.ext rfl) (hmu ▸ hcond.2)
                · exact Or.inr rfl
              · rintro ⟨hu, hm | hm⟩ <;> refine ⟨hu, ?_⟩ <;> simp only [hpos_x u hu, ↓reduceIte, Option.some.injEq, decide_eq_false_iff_not, not_or] <;>
                  constructor <;> (intro heq; rw [hm] at heq; cases heq)
            rw [hf]; change pwWeight t seedXBlock.roleP = _
            rw [CodedBlock.roleP_weight seedEven seedOdd seedXBlock ht, seedXBlock_hist]; rfl
          | true =>
            have hf : (seedXBlock.words.filter fun u =>
                (if specCount u = 0 then none
                 else some (decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                                    wordContactMask seedEven seedOdd u = ⟨2, by omega⟩))) = some true) = seedXBlock.roleQ := by
              ext u; simp only [CodedBlock.roleQ, Finset.mem_filter]
              constructor
              · rintro ⟨hu, hcond⟩
                simp only [hpos_x u hu, ↓reduceIte, Option.some.injEq, decide_eq_true_eq] at hcond
                exact ⟨hu, hcond⟩
              · rintro ⟨hu, hcond⟩
                refine ⟨hu, ?_⟩; simp only [hpos_x u hu, ↓reduceIte, Option.some.injEq, decide_eq_true_eq]; exact hcond
            rw [hf]; change pwWeight t seedXBlock.roleQ = _
            rw [CodedBlock.roleQ_weight seedEven seedOdd seedXBlock ht, seedXBlock_hist]; rfl
      · -- `k = 9`: `side9Code`
        have hweq : 9 = entryWidth k := by rw [hk9]; rfl
        refine ⟨hweq ▸ side9Code, ?_⟩
        open scoped Classical in
        intro t ht b
        unfold lookupShapePoly; rw [htbl_eq, hcomp]
        have hcast_wt : ∀ {w1 w2 : ℕ} (h : w1 = w2) (A : CodedBlock seedEven seedOdd w1),
            (∑ u ∈ (h ▸ A : CodedBlock seedEven seedOdd w2).words.filter (fun u =>
                (if specCount u = 0 then none
                 else some (decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                                    wordContactMask seedEven seedOdd u = ⟨2, by omega⟩))) = b), (t⁻¹) ^ specCount u) =
            (∑ u ∈ A.words.filter (fun u =>
                (if specCount u = 0 then none
                 else some (decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                                    wordContactMask seedEven seedOdd u = ⟨2, by omega⟩))) = b), (t⁻¹) ^ specCount u) := by
          intro w1 w2 h A; subst h; rfl
        have hnotneg : ¬ k < 0 := by omega
        simp only [hkn18, hnotneg, ↓reduceIte]
        rw [hcast_wt hweq, hk9]
        simp only [show ((9 : Int) == 1) = false by decide,
          beq_self_eq_true, ↓reduceIte]
        have hpos_9 : ∀ u ∈ side9Code.words, specCount u ≠ 0 := fun u hu =>
          Nat.ne_of_gt (side9Code_specCount_pos hu)
        cases b with
        | none =>
          have hempty : (side9Code.words.filter fun u =>
              (if specCount u = 0 then none
               else some (decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                                  wordContactMask seedEven seedOdd u = ⟨2, by omega⟩))) = none) = ∅ := by
            ext u; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hu; simp [hpos_9 u hu]
          rw [hempty, Finset.sum_empty]; simp [polyEval, List.find?]
        | some bv =>
          cases bv with
          | false =>
            have hf : (side9Code.words.filter fun u =>
                (if specCount u = 0 then none
                 else some (decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                                    wordContactMask seedEven seedOdd u = ⟨2, by omega⟩))) = some false) = side9Code.roleP := by
              ext u; simp only [CodedBlock.roleP, Finset.mem_filter]
              constructor
              · rintro ⟨hu, hcond⟩
                simp only [hpos_9 u hu, ↓reduceIte, Option.some.injEq, decide_eq_false_iff_not, not_or] at hcond
                refine ⟨hu, ?_⟩
                rcases hmu : wordContactMask seedEven seedOdd u with ⟨v, hv⟩
                interval_cases v
                · exact absurd (Fin.ext rfl) (hmu ▸ hcond.1)
                · exact Or.inl rfl
                · exact absurd (Fin.ext rfl) (hmu ▸ hcond.2)
                · exact Or.inr rfl
              · rintro ⟨hu, hm | hm⟩ <;> refine ⟨hu, ?_⟩ <;> simp only [hpos_9 u hu, ↓reduceIte, Option.some.injEq, decide_eq_false_iff_not, not_or] <;>
                  constructor <;> (intro heq; rw [hm] at heq; cases heq)
            rw [hf]; change pwWeight t side9Code.roleP = _
            rw [CodedBlock.roleP_weight seedEven seedOdd side9Code ht, side9Code_hist_P]; rfl
          | true =>
            have hf : (side9Code.words.filter fun u =>
                (if specCount u = 0 then none
                 else some (decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                                    wordContactMask seedEven seedOdd u = ⟨2, by omega⟩))) = some true) = side9Code.roleQ := by
              ext u; simp only [CodedBlock.roleQ, Finset.mem_filter]
              constructor
              · rintro ⟨hu, hcond⟩
                simp only [hpos_9 u hu, ↓reduceIte, Option.some.injEq, decide_eq_true_eq] at hcond
                exact ⟨hu, hcond⟩
              · rintro ⟨hu, hcond⟩
                refine ⟨hu, ?_⟩; simp only [hpos_9 u hu, ↓reduceIte, Option.some.injEq, decide_eq_true_eq]; exact hcond
            rw [hf]; change pwWeight t side9Code.roleQ = _
            rw [CodedBlock.roleQ_weight seedEven seedOdd side9Code ht, side9Code_hist_Q]; rfl
      · -- `11 ≤ k ≤ 18`: `seedXPow (k - 9).toNat`
        have hmpos : 0 < (k - 9).toNat := by omega
        have hmle9 : (k - 9).toNat ≤ 9 := by omega
        have hweq : (k - 9).toNat = entryWidth k := by unfold entryWidth; split_ifs <;> omega
        refine ⟨hweq ▸ seedXPow (k - 9).toNat hmpos, ?_⟩
        open scoped Classical in
        intro t ht b
        unfold lookupShapePoly; rw [htbl_eq, hcomp]
        have hn0 : ¬ (k < 0) := by omega
        have hn1 : (k == 1) = false := by simp; omega
        have hn9 : (k == 9) = false := by simp; omega
        simp only [hn0, hn1, hn9, hkn18, Bool.false_eq_true, ↓reduceIte]
        have hcast_wt : ∀ {w1 w2 : ℕ} (h : w1 = w2) (A : CodedBlock seedEven seedOdd w1),
            (∑ u ∈ (h ▸ A : CodedBlock seedEven seedOdd w2).words.filter (fun u =>
                (if specCount u = 0 then none
                 else some (decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                                    wordContactMask seedEven seedOdd u = ⟨2, by omega⟩))) = b), (t⁻¹) ^ specCount u) =
            (∑ u ∈ A.words.filter (fun u =>
                (if specCount u = 0 then none
                 else some (decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                                    wordContactMask seedEven seedOdd u = ⟨2, by omega⟩))) = b), (t⁻¹) ^ specCount u) := by
          intro w1 w2 h A; subst h; rfl
        rw [hcast_wt hweq]
        have hpos_m : ∀ u ∈ (seedXPow (k - 9).toNat hmpos).words, specCount u ≠ 0 := fun u hu =>
          Nat.ne_of_gt (seedXPow_specCount_pos hmpos hmle9 hu)
        cases b with
        | none =>
          have hempty : ((seedXPow (k - 9).toNat hmpos).words.filter fun u =>
              (if specCount u = 0 then none
               else some (decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                                  wordContactMask seedEven seedOdd u = ⟨2, by omega⟩))) = none) = ∅ := by
            ext u; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hu; simp [hpos_m u hu]
          rw [hempty, Finset.sum_empty]; simp [polyEval, List.find?]
        | some bv =>
          cases bv with
          | false =>
            have hf : ((seedXPow (k - 9).toNat hmpos).words.filter fun u =>
                (if specCount u = 0 then none
                 else some (decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                                    wordContactMask seedEven seedOdd u = ⟨2, by omega⟩))) = some false) =
                (seedXPow (k - 9).toNat hmpos).roleP := by
              ext u; simp only [CodedBlock.roleP, Finset.mem_filter]
              constructor
              · rintro ⟨hu, hcond⟩
                simp only [hpos_m u hu, ↓reduceIte, Option.some.injEq, decide_eq_false_iff_not, not_or] at hcond
                refine ⟨hu, ?_⟩
                rcases hmu : wordContactMask seedEven seedOdd u with ⟨v, hv⟩
                interval_cases v
                · exact absurd (Fin.ext rfl) (hmu ▸ hcond.1)
                · exact Or.inl rfl
                · exact absurd (Fin.ext rfl) (hmu ▸ hcond.2)
                · exact Or.inr rfl
              · rintro ⟨hu, hm | hm⟩ <;> refine ⟨hu, ?_⟩ <;> simp only [hpos_m u hu, ↓reduceIte, Option.some.injEq, decide_eq_false_iff_not, not_or] <;>
                  constructor <;> (intro heq; rw [hm] at heq; cases heq)
            rw [hf]; change pwWeight t (seedXPow (k - 9).toNat hmpos).roleP = _
            rw [CodedBlock.roleP_weight seedEven seedOdd (seedXPow (k - 9).toNat hmpos) ht, seedXPow_hist]; rfl
          | true =>
            have hf : ((seedXPow (k - 9).toNat hmpos).words.filter fun u =>
                (if specCount u = 0 then none
                 else some (decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                                    wordContactMask seedEven seedOdd u = ⟨2, by omega⟩))) = some true) =
                (seedXPow (k - 9).toNat hmpos).roleQ := by
              ext u; simp only [CodedBlock.roleQ, Finset.mem_filter]
              constructor
              · rintro ⟨hu, hcond⟩
                simp only [hpos_m u hu, ↓reduceIte, Option.some.injEq, decide_eq_true_eq] at hcond
                exact ⟨hu, hcond⟩
              · rintro ⟨hu, hcond⟩
                refine ⟨hu, ?_⟩; simp only [hpos_m u hu, ↓reduceIte, Option.some.injEq, decide_eq_true_eq]; exact hcond
            rw [hf]; change pwWeight t (seedXPow (k - 9).toNat hmpos).roleQ = _
            rw [CodedBlock.roleQ_weight seedEven seedOdd (seedXPow (k - 9).toNat hmpos) ht, seedXPow_hist]; rfl
    rcases hcb_ex with ⟨cb, hcb⟩
    let toSW (u : Word5 (entryWidth k)) : ShapeWord sh := fun idx =>
      have hi0 : sh.get idx = k := by
        have h0 : idx.val = 0 := by omega
        simp only [← hk_def, List.get_eq_getElem, h0, List.getElem!_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : 0 < sh.length), Option.getD_some]
      castWord5 (congrArg entryWidth hi0.symm) u
    have htoSW_inj : Function.Injective toSW := by
      intro u v heq
      have h0 := congrFun heq ⟨0, by omega⟩
      exact castWord5_inj _ h0
    open scoped Classical in
    refine ⟨cb.words.image toSW, ?_, ?_⟩
    · intro x hx y hy hne
      rw [Finset.mem_image] at hx hy
      rcases hx with ⟨u, hu, rfl⟩; rcases hy with ⟨v, hv, rfl⟩
      refine ⟨⟨0, by omega⟩, ?_⟩
      exact pwSeparated_castWord5 _ (cb.valid u hu v hv fun e => hne (by subst e; rfl))
    · intro t ht roles
      have hsc_eq : ∀ u, shapeSpecCount (toSW u) = specCount u := by
        intro u; unfold shapeSpecCount
        have hsum1 : (∑ idx : Fin sh.length, specCount (toSW u idx)) = specCount (toSW u ⟨0, by omega⟩) := by
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · intro idx _ hne; exfalso; apply hne; ext; omega
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum1]; exact specCount_castWord5 _ u
      have hsr_eq : ∀ u, shapeRoles (toSW u) =
          [if k > 18 then none
           else if k < 0 then some false
           else if specCount u = 0 then none
           else some (decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                              wordContactMask seedEven seedOdd u = ⟨2, by omega⟩))] := by
        intro u
        unfold shapeRoles
        have hfr : List.finRange sh.length = [⟨0, by omega⟩] := by
          apply List.ext_getElem
          · simp [hlen1]
          · intro i h1 h2
            simp only [List.length_finRange] at h1
            have hi0 : i = 0 := by omega
            subst hi0; simp
        rw [hfr, List.map_singleton]
        apply congrArg (fun x => [x])
        have hi0 : sh.get ⟨0, by omega⟩ = k := by
          simp only [← hk_def, List.get_eq_getElem, List.getElem!_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : 0 < sh.length), Option.getD_some]
        simp only [hi0]
        dsimp only [toSW]
        rw [specCount_castWord5, wordContactMask_castWord5]
      cases roles with
      | nil =>
        have hempty : ((cb.words.image toSW).filter fun x => shapeRoles x = []) = ∅ := by
          ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.notMem_empty, iff_false, not_and]
          rintro ⟨u, _, rfl⟩; rw [hsr_eq]; simp
        rw [hempty, Finset.sum_empty]
        unfold lookupShapePoly; rw [htbl_eq]
        unfold computeShapeTable; rw [hsh_def]
        simp only [hlen1, beq_self_eq_true, ↓reduceIte]
        split_ifs <;> simp [List.find?, polyEval]
      | cons b rest =>
        cases rest with
        | cons b2 rest2 =>
          have hempty : ((cb.words.image toSW).filter fun x => shapeRoles x = b :: b2 :: rest2) = ∅ := by
            ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.notMem_empty, iff_false, not_and]
            rintro ⟨u, _, rfl⟩; rw [hsr_eq]; simp
          rw [hempty, Finset.sum_empty]
          unfold lookupShapePoly; rw [htbl_eq]
          unfold computeShapeTable; rw [hsh_def]
          simp only [hlen1, beq_self_eq_true, ↓reduceIte]
          split_ifs <;> simp [List.find?, polyEval]
        | nil =>
          have hfilt : ((cb.words.image toSW).filter fun x => shapeRoles x = [b]) =
              (cb.words.filter fun u =>
                (if k > 18 then none
                 else if k < 0 then some false
                 else if specCount u = 0 then none
                 else some (decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                                    wordContactMask seedEven seedOdd u = ⟨2, by omega⟩))) = b).image toSW := by
            ext x; simp only [Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨u, hu, rfl⟩, hr⟩
              rw [hsr_eq] at hr; injection hr with hb
              exact ⟨u, ⟨hu, hb⟩, rfl⟩
            · rintro ⟨u, ⟨hu, hb⟩, rfl⟩
              exact ⟨⟨u, hu, rfl⟩, by rw [hsr_eq, hb]⟩
          rw [hfilt, Finset.sum_image (fun a _ b' _ h => htoSW_inj h)]
          simp_rw [hsc_eq]
          exact hcb t ht b
  · -- Multi-entry shapes (`sh.length = 3` or `sh.length = 4`)!
    simp only [hlen1, ↓reduceIte,
      Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hsh_body
    rcases hsh_body with ⟨⟨⟨_, hk_all⟩, hrows_ok⟩, hsep_rows⟩
    have hrow_prod : ∀ (l : List Int) (r : List (Option ℕ))
        (hrl : r.length = l.length)
        (hkl : ∀ k ∈ l, (1 ≤ k ∧ k ≤ 9) ∨ (19 ≤ k ∧ k ≤ 48))
        (hko : ∀ ko ∈ l.zip r, match ko.2 with | none => True | some a => a < 13),
        ∃ (W : Finset (ShapeWord l)),
          (∀ u ∈ W, ∀ idx : Fin l.length,
            let k := l.get idx
            let o := r.get (idx.cast hrl.symm)
            u idx ∈ entryWordSet k o (hkl k (List.get_mem _ _))
              (by
                have hm : (k, o) ∈ l.zip r := by
                  rw [List.mem_iff_getElem]
                  exact ⟨idx.val, by simp [hrl], by simp [k, o]⟩
                exact hko (k, o) hm)) ∧
          (∀ u ∈ W, ∀ v ∈ W, u ≠ v → ShapeSep u v) ∧
          (∀ t : ℝ, 0 < t → ∀ roles : List (Option Bool),
            (open scoped Classical in
              ∑ u ∈ W.filter (fun u => shapeRoles u = roles), (t⁻¹) ^ shapeSpecCount u) =
            polyEval t (assocLookup roles (rowRolePolys (l.zip r)))) ∧
          ((rowRolePolys (l.zip r)).map Prod.fst).Nodup := by
      intro l
      induction l with
      | nil =>
        intro r hrl _ _
        cases r with
        | cons _ _ => simp at hrl
        | nil =>
          let w0 : ShapeWord [] := fun idx => Fin.elim0 idx
          refine ⟨{w0}, fun _ _ idx => Fin.elim0 idx, ?_, ?_, by simp [rowRolePolys]⟩
          · intro u hu v hv hne
            rw [Finset.mem_singleton] at hu hv; subst hu; subst hv; exact absurd rfl hne
          · open scoped Classical in
            intro t _ roles
            have hsr : shapeRoles w0 = [] := rfl
            have hsc : shapeSpecCount w0 = 0 := rfl
            simp only [Finset.filter_singleton, hsr, List.zip_nil_left, rowRolePolys, assocLookup, beq_iff_eq]
            split_ifs with hnil
            · simp [hsc, polyEval]
            · simp [polyEval]
      | cons k ls ihl =>
        intro r hrl hkl hko
        cases r with
        | nil => simp at hrl
        | cons o rs =>
          have hrl' : rs.length = ls.length := by simpa using hrl
          have hk0 : (1 ≤ k ∧ k ≤ 9) ∨ (19 ≤ k ∧ k ≤ 48) := hkl k List.mem_cons_self
          have ho0 : match (motive := Option ℕ → Prop) o with | none => True | some a => a < 13 :=
            hko (k, o) List.mem_cons_self
          obtain ⟨Wtail, htm, htsep, htwt, htnodup⟩ := ihl rs hrl'
            (fun x hx => hkl x (List.mem_cons_of_mem _ hx))
            (fun ko hmem => hko ko (List.mem_cons_of_mem _ hmem))
          let W0 := entryWordSet k o hk0 ho0
          let consSW (u0 : Word5 (entryWidth k)) (ut : ShapeWord ls) : ShapeWord (k :: ls) :=
            fun idx => Fin.cases u0 ut idx
          have hcons_inj : Function.Injective (fun p : Word5 (entryWidth k) × ShapeWord ls => consSW p.1 p.2) := by
            rintro ⟨u1, t1⟩ ⟨u2, t2⟩ hEq
            have h0 := congrFun hEq ⟨0, Nat.zero_lt_succ _⟩
            have ht : t1 = t2 := by
              funext j
              exact congrFun hEq j.succ
            subst ht
            exact Prod.ext h0 rfl
          open scoped Classical in
          let W := (W0 ×ˢ Wtail).image fun p => consSW p.1 p.2
          have hsc_cons : ∀ u0 ut, shapeSpecCount (consSW u0 ut) = specCount u0 + shapeSpecCount ut := by
            intro u0 ut; unfold shapeSpecCount
            change ∑ idx : Fin (ls.length + 1), specCount (consSW u0 ut idx) = _
            rw [Fin.sum_univ_succ]; rfl
          have hsr_cons : ∀ u0 ut, shapeRoles (consSW u0 ut) =
              (if k > 18 then none
               else if k < 0 then some false
               else if specCount u0 = 0 then none
               else some (decide (wordContactMask seedEven seedOdd u0 = ⟨0, by omega⟩ ∨
                                  wordContactMask seedEven seedOdd u0 = ⟨2, by omega⟩))) :: shapeRoles ut := by
            intro u0 ut; unfold shapeRoles
            change List.map _ (List.finRange (ls.length + 1)) = _
            rw [List.finRange_succ, List.map_cons, List.map_map]; rfl
          have hfold_nodup : ∀ (es : List (Option Bool × Poly)) (tl : List (List (Option Bool) × Poly)),
              (es.foldr (fun (b, p) acc =>
                tl.foldr (fun (rs', q) acc2 => addRolePoly (b :: rs') (polyMul p q) acc2) acc) [] |>.map Prod.fst).Nodup := by
            intro es tl
            have hstep : ∀ (bs : List (Option Bool × Poly)) (acc : List (List (Option Bool) × Poly)),
                (acc.map Prod.fst).Nodup →
                ((bs.foldr (fun (b, p) a =>
                  tl.foldr (fun (rs', q) a2 => addRolePoly (b :: rs') (polyMul p q) a2) a) acc).map Prod.fst).Nodup := by
              intro bs
              induction bs with
              | nil => intro acc h; exact h
              | cons bp rest ihb =>
                intro acc hacc
                simp only [List.foldr_cons]
                have hinner : ∀ (ts : List (List (Option Bool) × Poly)) (a : List (List (Option Bool) × Poly)),
                    (a.map Prod.fst).Nodup →
                    ((ts.foldr (fun (rs', q) a2 => addRolePoly (bp.1 :: rs') (polyMul bp.2 q) a2) a).map Prod.fst).Nodup := by
                  intro ts
                  induction ts with
                  | nil => intro a ha; exact ha
                  | cons t0 ts' iht =>
                    intro a ha; simp only [List.foldr_cons]
                    exact addRolePoly_nodup _ _ _ (iht a ha)
                exact hinner tl _ (ihb acc hacc)
            exact hstep es [] List.nodup_nil
          have hfold_eval : ∀ (t : ℝ) (es : List (Option Bool × Poly)) (tl : List (List (Option Bool) × Poly))
              (roles : List (Option Bool)),
              (es.map Prod.fst).Nodup → (tl.map Prod.fst).Nodup →
              polyEval t (assocLookup roles (es.foldr (fun (b, p) acc =>
                tl.foldr (fun (rs', q) acc2 => addRolePoly (b :: rs') (polyMul p q) acc2) acc) [])) =
              match roles with
              | [] => 0
              | b :: rs' =>
                polyEval t (assocLookup [b] (es.map fun p => ([p.1], p.2))) *
                polyEval t (assocLookup rs' tl) := by
            intro t es tl roles hes htl
            have hinner : ∀ (b : Option Bool) (p : Poly) (ts : List (List (Option Bool) × Poly))
                (acc : List (List (Option Bool) × Poly)),
                (acc.map Prod.fst).Nodup → (ts.map Prod.fst).Nodup →
                polyEval t (assocLookup roles (ts.foldr (fun (rs', q) a2 =>
                  addRolePoly (b :: rs') (polyMul p q) a2) acc)) =
                (match roles with
                 | [] => 0
                 | b' :: rs' => if b = b' then polyEval t p * polyEval t (assocLookup rs' ts) else 0) +
                polyEval t (assocLookup roles acc) := by
              intro b p ts
              induction ts with
              | nil =>
                intro acc _ _
                cases roles with
                | nil => simp only [List.foldr_nil, zero_add]
                | cons b' rs' => simp only [List.foldr_nil, assocLookup, polyEval, mul_zero, ite_self, zero_add]
              | cons rq ts' iht =>
                intro acc hacc hts
                rcases rq with ⟨r1, q1⟩
                simp only [List.map_cons, List.nodup_cons] at hts
                have hacc' : ((ts'.foldr (fun (rs', q) a2 =>
                    addRolePoly (b :: rs') (polyMul p q) a2) acc).map Prod.fst).Nodup := by
                  clear iht hts
                  induction ts' with
                  | nil => exact hacc
                  | cons x xs ihx => simp only [List.foldr_cons]; exact addRolePoly_nodup _ _ _ ihx
                simp only [List.foldr_cons]
                rw [assocLookup_addRolePoly t (b :: r1) roles (polyMul p q1) _ hacc',
                    iht acc hacc hts.2, polyEval_mul]
                cases roles with
                | nil => simp
                | cons b' rs' =>
                  simp only [assocLookup, beq_iff_eq, List.cons.injEq]
                  by_cases hbb : b = b'
                  · subst hbb
                    by_cases hrr : r1 = rs'
                    · subst hrr
                      have hnot : assocLookup r1 ts' = [] := by
                        have hmem_f : ∀ (m : List (List (Option Bool) × Poly)), r1 ∉ m.map Prod.fst → assocLookup r1 m = [] := by
                          intro m hm; induction m with
                          | nil => rfl
                          | cons y ys ihy =>
                            simp only [List.map_cons, List.mem_cons, not_or] at hm
                            simp [assocLookup, beq_false_of_ne (Ne.symm hm.1), ihy hm.2]
                        exact hmem_f ts' hts.1
                      simp [hnot, polyEval]
                    · simp [hrr]
                  · simp [hbb]
            have houter : ∀ (bs : List (Option Bool × Poly)), (bs.map Prod.fst).Nodup →
                polyEval t (assocLookup roles (bs.foldr (fun (b, p) acc =>
                  tl.foldr (fun (rs', q) a2 => addRolePoly (b :: rs') (polyMul p q) a2) acc) [])) =
                match (motive := List (Option Bool) → ℝ) roles with
                | [] => 0
                | b' :: rs' =>
                  polyEval t (assocLookup [b'] (bs.map fun p => ([p.1], p.2))) *
                  polyEval t (assocLookup rs' tl) := by
              intro bs
              induction bs with
              | nil =>
                intro _
                cases roles <;> simp [assocLookup, polyEval]
              | cons bp bs' ihb =>
                intro hbs
                rcases bp with ⟨b0, p0⟩
                simp only [List.map_cons, List.nodup_cons] at hbs
                simp only [List.foldr_cons]
                rw [hinner b0 p0 tl _ (hfold_nodup bs' tl) htl, ihb hbs.2]
                cases roles with
                | nil => simp
                | cons b' rs' =>
                  simp only [List.map_cons, assocLookup, beq_iff_eq, List.cons.injEq, and_true]
                  by_cases hbb : b0 = b'
                  · subst hbb
                    have hnot : assocLookup [b0] (bs'.map fun p => ([p.1], p.2)) = [] := by
                      have haux : ∀ (m : List (Option Bool × Poly)), b0 ∉ m.map Prod.fst →
                          assocLookup [b0] (m.map fun p => ([p.1], p.2)) = [] := by
                        intro m hm; induction m with
                        | nil => rfl
                        | cons y ys ihy =>
                          simp only [List.map_cons, List.mem_cons, not_or] at hm
                          have hne : ([y.1] == [b0]) = false := by simp [Ne.symm hm.1]
                          simp [assocLookup, hne, ihy hm.2]
                      exact haux bs' hbs.1
                    simp [hnot, polyEval]
                  · simp [hbb]
            exact houter es hes
          refine ⟨W, ?_, ?_, ?_, ?_⟩
          · intro u hu idx
            rw [Finset.mem_image] at hu
            rcases hu with ⟨⟨u0, ut⟩, hp, rfl⟩
            rw [Finset.mem_product] at hp
            refine Fin.cases ?_ (fun j => ?_) idx
            · exact hp.1
            · exact htm ut hp.2 j
          · intro u hu v hv hne
            rw [Finset.mem_image] at hu hv
            rcases hu with ⟨⟨u0, ut⟩, hpu, rfl⟩
            rcases hv with ⟨⟨v0, vt⟩, hpv, rfl⟩
            rw [Finset.mem_product] at hpu hpv
            by_cases h0 : u0 = v0
            · subst h0
              have htne : ut ≠ vt := fun e => hne (by subst e; rfl)
              rcases htsep ut hpu.2 vt hpv.2 htne with ⟨j, hsepj⟩
              exact ⟨j.succ, hsepj⟩
            · exact ⟨⟨0, Nat.zero_lt_succ _⟩, entryWordSet_valid k o hk0 ho0 u0 hpu.1 v0 hpv.1 h0⟩
          · intro t ht roles
            have herp_nd : ((entryRolePolys k o).map Prod.fst).Nodup := by
              unfold entryRolePolys
              by_cases hgt : k > 18
              · simp only [hgt, ↓reduceIte]
                split_ifs <;> simp
              · simp only [hgt, ↓reduceIte]
                cases o with
                | none => simp
                | some a =>
                  dsimp only
                  split_ifs <;> simp
            simp only [List.zip_cons_cons, rowRolePolys]
            rw [hfold_eval t (entryRolePolys k o) (rowRolePolys (ls.zip rs)) roles herp_nd htnodup]
            cases roles with
            | nil =>
              have hempty : (W.filter fun x => shapeRoles x = []) = ∅ := by
                ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                intro hx; rw [Finset.mem_image] at hx; rcases hx with ⟨⟨u0, ut⟩, _, rfl⟩
                rw [hsr_cons]; simp
              rw [hempty, Finset.sum_empty]
            | cons b rs' =>
              have hfilt : (W.filter fun x => shapeRoles x = b :: rs') =
                  ((W0.filter fun u0 =>
                      (if k > 18 then none
                       else if k < 0 then some false
                       else if specCount u0 = 0 then none
                       else some (decide (wordContactMask seedEven seedOdd u0 = ⟨0, by omega⟩ ∨
                                          wordContactMask seedEven seedOdd u0 = ⟨2, by omega⟩))) = b) ×ˢ
                   (Wtail.filter fun ut => shapeRoles ut = rs')).image fun p => consSW p.1 p.2 := by
                ext x; simp only [W, Finset.mem_filter, Finset.mem_image, Finset.mem_product]
                constructor
                · rintro ⟨⟨⟨u0, ut⟩, ⟨hu0, hut⟩, rfl⟩, hr⟩
                  rw [hsr_cons, List.cons.injEq] at hr
                  exact ⟨(u0, ut), ⟨⟨hu0, hr.1⟩, ⟨hut, hr.2⟩⟩, rfl⟩
                · rintro ⟨⟨u0, ut⟩, ⟨⟨hu0, hb⟩, ⟨hut, hrs'⟩⟩, rfl⟩
                  exact ⟨⟨(u0, ut), ⟨hu0, hut⟩, rfl⟩, by rw [hsr_cons, hb, hrs']⟩
              rw [hfilt, Finset.sum_image (fun a _ b' _ h => hcons_inj h)]
              simp_rw [hsc_cons, pow_add]
              rw [Finset.sum_product]
              dsimp only
              rw [← Finset.sum_mul_sum, htwt t ht rs']
              apply congrArg (· * _)
              rw [entryWordSet_roleWt k o hk0 ho0 t ht b]
              apply congrArg (polyEval t)
              rw [assocLookup_eq_find]
              have hfind_map : ((entryRolePolys k o).map fun p => ([p.1], p.2)).find? (fun p => p.1 == [b]) =
                  ((entryRolePolys k o).find? (fun p => p.1 == b)).map (fun p => ([p.1], p.2)) := by
                induction (entryRolePolys k o) with
                | nil => rfl
                | cons x xs ihx =>
                  simp only [List.map_cons, List.find?]
                  cases hxb : (x.1 == b)
                  · have : ([x.1] == [b]) = false := by simp at hxb ⊢; exact hxb
                    simp [this, ihx]
                  · have : ([x.1] == [b]) = true := by simp [beq_iff_eq] at hxb ⊢; exact hxb
                    simp [this]
              rw [hfind_map]
              cases (entryRolePolys k o).find? (fun p => p.1 == b) <;> rfl
          · simp only [List.zip_cons_cons, rowRolePolys]
            exact hfold_nodup _ _
    -- Fold over all rows in `rowsetForShape sid.val` using `hsep_rows`!
    have hfold_rows : ∀ (rs_list : List (List (Option ℕ)))
        (hrs_ok : ∀ r ∈ rs_list, r.length = sh.length ∧
          ∀ ko ∈ sh.zip r, match ko.2 with | none => True | some a => a < 13),
        checkRowsetSep sh rs_list = true →
        ∃ (W : Finset (ShapeWord sh)),
          (∀ u ∈ W, ∃ (r : List (Option ℕ)) (hr : r ∈ rs_list), ∀ idx : Fin sh.length,
            let k := sh.get idx
            let o := r.get (idx.cast (hrs_ok r hr).1.symm)
            u idx ∈ entryWordSet k o (hk_all k (List.get_mem _ _))
              (by
                have hrm := (hrs_ok r hr).2
                have hm : (k, o) ∈ sh.zip r := by
                  rw [List.mem_iff_getElem]
                  exact ⟨idx.val, by simp [(hrs_ok r hr).1], by simp [k, o]⟩
                exact hrm (k, o) hm)) ∧
          (∀ u ∈ W, ∀ v ∈ W, u ≠ v → ShapeSep u v) ∧
          (∀ t : ℝ, 0 < t → ∀ roles : List (Option Bool),
            (open scoped Classical in
              ∑ u ∈ W.filter (fun u => shapeRoles u = roles), (t⁻¹) ^ shapeSpecCount u) =
            polyEval t (assocLookup roles
              (rs_list.foldr (fun r acc =>
                (rowRolePolys (sh.zip r)).foldr (fun (rs', p) acc2 => addRolePoly rs' p acc2) acc) []))) ∧
          ((rs_list.foldr (fun r acc =>
            (rowRolePolys (sh.zip r)).foldr (fun (rs', p) acc2 => addRolePoly rs' p acc2) acc) []).map Prod.fst).Nodup := by
      intro rs_list
      induction rs_list with
      | nil =>
        intro _ _
        refine ⟨∅, fun _ h => absurd h (Finset.notMem_empty _),
          fun _ h _ _ _ => absurd h (Finset.notMem_empty _), ?_, List.nodup_nil⟩
        intro _ _ _; simp [assocLookup, polyEval]
      | cons r rest ihr =>
        intro hok hsp
        unfold checkRowsetSep at hsp
        simp only [Bool.and_eq_true, List.all_eq_true] at hsp
        have hr0 := hok r List.mem_cons_self
        obtain ⟨W0, h0mem, h0sep, h0wt, h0nd⟩ := hrow_prod sh r hr0.1 hk_all hr0.2
        obtain ⟨Wt, htmem, htsep, htwt, htnd⟩ := ihr (fun q hq => hok q (List.mem_cons_of_mem _ hq)) hsp.2
        have hsep0t : ∀ u ∈ W0, ∀ v ∈ Wt, ShapeSep u v := by
          intro u hu v hv
          rcases htmem v hv with ⟨r2, hr2, h2mem⟩
          have hap := hsp.1 r2 hr2
          unfold shapeRowsApart at hap
          rw [List.any_eq_true] at hap
          rcases hap with ⟨⟨k, ⟨o1, o2⟩⟩, hzip, hedge⟩
          rw [List.mem_iff_getElem] at hzip
          rcases hzip with ⟨i_d, hi_d, hget_d⟩
          have hr2len := (hok r2 (List.mem_cons_of_mem _ hr2)).1
          have hi_sh : i_d < sh.length := by simp [hr0.1, hr2len] at hi_d; exact hi_d
          let idx : Fin sh.length := ⟨i_d, hi_sh⟩
          have hk_eq : sh.get idx = k := by
            have := congrArg Prod.fst hget_d; simpa [idx, List.get_eq_getElem, List.getElem_zip] using this
          have ho1_eq : r.get (idx.cast hr0.1.symm) = o1 := by
            have := congrArg (fun x => x.2.1) hget_d; simpa [idx, List.get_eq_getElem, List.getElem_zip] using this
          have ho2_eq : r2.get (idx.cast hr2len.symm) = o2 := by
            have := congrArg (fun x => x.2.2) hget_d; simpa [idx, List.get_eq_getElem, List.getElem_zip] using this
          refine ⟨idx, ?_⟩
          have hu_i := h0mem u hu idx
          have hv_i := h2mem idx
          subst hk_eq; subst ho1_eq; subst ho2_eq
          dsimp only at hedge
          exact entryWordSet_sep (hk_all (sh.get idx) (List.get_mem _ _)) _ _ hedge (u idx) hu_i (v idx) hv_i
        open scoped Classical in
        have hdisj : Disjoint W0 Wt := by
          rw [Finset.disjoint_left]
          intro u hu0 hut
          rcases hsep0t u hu0 u hut with ⟨idx, hs⟩
          exact pwSeparated_ne hs rfl
        have hadd_list_nd : ∀ (l : List (List (Option Bool) × Poly)) (acc : List (List (Option Bool) × Poly)),
            (acc.map Prod.fst).Nodup →
            ((l.foldr (fun (rs', p) a => addRolePoly rs' p a) acc).map Prod.fst).Nodup := by
          intro l; induction l with
          | nil => intro acc h; exact h
          | cons x xs ihx => intro acc h; simp only [List.foldr_cons]; exact addRolePoly_nodup _ _ _ (ihx acc h)
        have hadd_list_ev : ∀ (t : ℝ) (roles : List (Option Bool)) (l : List (List (Option Bool) × Poly))
            (acc : List (List (Option Bool) × Poly)),
            (l.map Prod.fst).Nodup → (acc.map Prod.fst).Nodup →
            polyEval t (assocLookup roles (l.foldr (fun (rs', p) a => addRolePoly rs' p a) acc)) =
            polyEval t (assocLookup roles l) + polyEval t (assocLookup roles acc) := by
          intro t roles l
          induction l with
          | nil => intro acc _ _; simp [assocLookup, polyEval]
          | cons x xs ihx =>
            intro acc hl hacc
            rcases x with ⟨rx, px⟩
            simp only [List.map_cons, List.nodup_cons] at hl
            simp only [List.foldr_cons]
            rw [assocLookup_addRolePoly t rx roles px _ (hadd_list_nd xs acc hacc),
                ihx acc hl.2 hacc]
            simp only [assocLookup, beq_iff_eq]
            by_cases hrx : rx = roles
            · subst hrx
              have hnot : assocLookup rx xs = [] := by
                have haux : ∀ (m : List (List (Option Bool) × Poly)), rx ∉ m.map Prod.fst → assocLookup rx m = [] := by
                  intro m hm; induction m with
                  | nil => rfl
                  | cons y ys ihy =>
                    simp only [List.map_cons, List.mem_cons, not_or] at hm
                    simp [assocLookup, beq_false_of_ne (Ne.symm hm.1), ihy hm.2]
                exact haux xs hl.1
              simp [hnot, polyEval]
            · simp [hrx]
        refine ⟨W0 ∪ Wt, ?_, ?_, ?_, ?_⟩
        · intro u hu
          rw [Finset.mem_union] at hu
          rcases hu with hu0 | hut
          · exact ⟨r, List.mem_cons_self, h0mem u hu0⟩
          · rcases htmem u hut with ⟨r2, hr2, h2m⟩
            exact ⟨r2, List.mem_cons_of_mem _ hr2, h2m⟩
        · intro u hu v hv hne
          rw [Finset.mem_union] at hu hv
          rcases hu with hu0 | hut <;> rcases hv with hv0 | hvt
          · exact h0sep u hu0 v hv0 hne
          · exact hsep0t u hu0 v hvt
          · rcases hsep0t v hv0 u hut with ⟨idx, hs⟩; exact ⟨idx, pwSeparated_symm hs⟩
          · exact htsep u hut v hvt hne
        · intro t ht roles
          rw [Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj),
              h0wt t ht roles, htwt t ht roles]
          simp only [List.foldr_cons]
          rw [hadd_list_ev t roles (rowRolePolys (sh.zip r)) _ h0nd htnd]
        · simp only [List.foldr_cons]
          exact hadd_list_nd _ _ htnd
    have hrows_ok' : ∀ r ∈ rowsetForShape sid.val, r.length = sh.length ∧
        ∀ ko ∈ sh.zip r, match ko.2 with | none => True | some a => a < 13 := by
      intro r hr
      refine ⟨(hrows_ok r hr).1, fun ko hko => ?_⟩
      have h := (hrows_ok r hr).2 ko hko
      cases hm : ko.2 with
      | none => trivial
      | some a => rw [hm] at h; exact of_decide_eq_true h
    obtain ⟨W, _, hWsep, hWwt, _⟩ := hfold_rows (rowsetForShape sid.val) hrows_ok' hsep_rows
    refine ⟨W, hWsep, fun t ht roles => ?_⟩
    rw [hWwt t ht roles]
    unfold lookupShapePoly
    rw [htbl_eq, ← assocLookup_eq_find]
    unfold computeShapeTable
    rw [hsh_def]
    have hneq1 : (sh.length == 1) = false := beq_false_of_ne hlen1
    simp only [hneq1, Bool.false_eq_true, ↓reduceIte]

end C9aShannon.JointCodes
