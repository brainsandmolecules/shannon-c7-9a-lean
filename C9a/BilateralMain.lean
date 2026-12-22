module

public import C9a.BilateralTree

@[expose] public section

namespace C9aShannon

open scoped Nat
open BilateralTree

/-!
# Unconditional Bilateral Matching Main Theorem (`C9a/BilateralMain.lean`)

Assembles the recursive height-`h` subtree family (`treeFamily`), attaches its `F = L * R`
root children via sequential rank reservation (`rootSeqState`, `rootWord`, `root_alignment`),
proves the exact root expected-weight identity `E_root = E(h)^F`, executes the elementary
asymptotic choice of `(L, R, kN, h)` forcing `E(h) > 1`, and concludes:
1. `certifiedBilateral_exists_indepSet`: `∃ d > 0, ∃ S, IsIndepSet d S ∧ sys.t ^ d < S.card`,
2. `certifiedBilateral_lt_shannonCapacity`: `sys.t < shannonCapacityC7`.
-/

namespace BilateralMain

/-! ## 1. Elementary Real-Analysis Bounds for Asymptotic Parameter Choice -/

/-- For every `m ≥ 1`, `log (m + 1) / m ≤ 2 / √m`. -/
lemma log_add_one_div_le (m : ℕ) (hm : 0 < m) :
    Real.log ((m : ℝ) + 1) / (m : ℝ) ≤ 2 / Real.sqrt (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsq_pos : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hlog_sq : Real.log ((m : ℝ) + 1) = 2 * Real.log (Real.sqrt ((m : ℝ) + 1)) := by
    have h1 : (m : ℝ) + 1 = (Real.sqrt ((m : ℝ) + 1)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
    conv_lhs => rw [h1, Real.log_pow]
    ring
  have hlog_le : Real.log (Real.sqrt ((m : ℝ) + 1)) ≤ Real.sqrt ((m : ℝ) + 1) - 1 :=
    Real.log_le_sub_one_of_pos hsq_pos
  have hsq_sub : Real.sqrt ((m : ℝ) + 1) - 1 ≤ Real.sqrt (m : ℝ) := by
    have hle : Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt (m : ℝ) + 1 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Real.sqrt (m : ℝ) + 1)]
      apply Real.sqrt_le_sqrt
      nlinarith [Real.sq_sqrt hm_pos.le, Real.sqrt_nonneg (m : ℝ)]
    linarith
  have hnum : Real.log ((m : ℝ) + 1) ≤ 2 * Real.sqrt (m : ℝ) := by linarith
  have hdiv : Real.log ((m : ℝ) + 1) / (m : ℝ) ≤ (2 * Real.sqrt (m : ℝ)) / (m : ℝ) :=
    div_le_div_of_nonneg_right hnum hm_pos.le
  have hrew : (2 * Real.sqrt (m : ℝ)) / (m : ℝ) = 2 / Real.sqrt (m : ℝ) := by
    have hsm : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
    have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
    rw [div_eq_div_iff hm_pos.ne' hsm]
    nlinarith
  linarith

/-- For every `R ≥ 1`, `log (e * (1 + R)) / R ≤ 3 / √R`. -/
lemma log_exp_one_add_div_le (R : ℕ) (hR : 0 < R) :
    Real.log (Real.exp 1 * (1 + (R : ℝ))) / (R : ℝ) ≤ 3 / Real.sqrt (R : ℝ) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hlog_mul : Real.log (Real.exp 1 * (1 + (R : ℝ))) = 1 + Real.log ((R : ℝ) + 1) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp, add_comm 1 (R : ℝ)]
  rw [hlog_mul, add_div]
  have h1 : 1 / (R : ℝ) ≤ 1 / Real.sqrt (R : ℝ) := by
    have hsq_le : Real.sqrt (R : ℝ) ≤ (R : ℝ) := by
      have : Real.sqrt (R : ℝ) ≤ Real.sqrt ((R : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
      rwa [Real.sqrt_sq hR_pos.le] at this
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hR_pos) hsq_le
  have h2 := log_add_one_div_le R hR
  have hsum : 1 / Real.sqrt (R : ℝ) + 2 / Real.sqrt (R : ℝ) = 3 / Real.sqrt (R : ℝ) := by ring
  linarith

/-! ## 2. Recursive Height-`h` Subtree Family & Root Code -/

section RootTree

variable (sys : CertifiedBilateralSystem) (L R kN : ℕ)

/-- Recursive height-`rem` subtree family built from `leafFamily` and `internalFamily`. -/
noncomputable def treeFamily (hL : 0 < L) (hR : 0 < R) (hkN : 0 < kN) :
    ∀ rem : ℕ, SubtreeFamily sys L R kN rem
  | 0 => leafFamily sys L R kN hkN
  | rem + 1 => internalFamily sys L R kN hL hR hkN (treeFamily hL hR hkN rem)

/-- Root valid assignments for a height-`(h + 1)` tree: independent assignments on all `F = L * R` children. -/
abbrev RootAssign (hL : 0 < L) (hR : 0 < R) (hkN : 0 < kN) (h : ℕ)
    (sc : RootSched sys L R kN h) :=
  ∀ l : Fin L, ∀ r : Fin R, (treeFamily sys L R kN hL hR hkN h).Assign (sc l r)

/-- Sequential reservation at the root across all `F = L * R` children for pool `k`. -/
noncomputable def rootSeqState {hL : 0 < L} {hR : 0 < R} {hkN : 0 < kN} {h : ℕ}
    {sc : RootSched sys L R kN h} (A : RootAssign sys L R kN hL hR hkN h sc) (k : Pool) :
    {st : BilateralSystem.SeqState (Role × Word5 (poolWidth k))
        (multAt L R kN (h + 1) * sys.toBilateralSystem.B_pool k + mStep sys L R kN h) //
      st.avail.length = mStep sys L R kN h} :=
  have htot : (L * R) * (multAt L R kN h * sys.toBilateralSystem.B_pool k) + mStep sys L R kN h =
      multAt L R kN (h + 1) * sys.toBilateralSystem.B_pool k + mStep sys L R kN h := by
    simp only [multAt, F, pow_succ]; ring
  let fam := treeFamily sys L R kN hL hR hkN h
  let outs : Fin (L * R) → Fin (mStep sys L R kN h) → Option (Role × Word5 (poolWidth k)) :=
    fun f => let lr := finProdFinEquiv.symm f; fam.parOut (A lr.1 lr.2) k
  let hcnt : ∀ f : Fin (L * R),
      (Finset.univ.filter fun i : Fin (mStep sys L R kN h) => (outs f i).isSome).card =
      multAt L R kN h * sys.toBilateralSystem.B_pool k :=
    fun f => fam.parOut_isSomeCount (A (finProdFinEquiv.symm f).1 (finProdFinEquiv.symm f).2) k
  let st0 := BilateralSystem.runSeqState outs hcnt (L * R) le_rfl
  ⟨castSeqState htot st0.1, by rw [castSeqState_avail_length]; simpa using st0.2⟩

/-- Standalone partial word on `RootCoord h` produced by root assignment `A`. -/
noncomputable def rootWord {hL : 0 < L} {hR : 0 < R} {hkN : 0 < kN} {h : ℕ}
    {sc : RootSched sys L R kN h} (A : RootAssign sys L R kN hL hR hkN h sc) :
    PartialWord (RootCoord sys L R kN h)
  | Sum.inl ⟨k, (rk, e)⟩ =>
    match (rootSeqState sys L R kN A k).1.val rk with
    | some (_, w) => embedExtra (poolWidth_le k) w e
    | none => none
  | Sum.inr (l, r, sub) => (treeFamily sys L R kN hL hR hkN h).word (A l r) sub

/-- **Root Alignment Theorem**: For any fixed root schedule `sc`, distinct root assignments produce
    pairwise separated standalone partial words (`IsPartialCode`). -/
theorem root_alignment {hL : 0 < L} {hR : 0 < R} {hkN : 0 < kN} {h : ℕ}
    {sc : RootSched sys L R kN h} (A₁ A₂ : RootAssign sys L R kN hL hR hkN h sc)
    (hns : ¬ PWSeparated (rootWord sys L R kN A₁) (rootWord sys L R kN A₂)) :
    A₁ = A₂ := by
  let fam := treeFamily sys L R kN hL hR hkN h
  have hchild : ∀ f : ℕ, ∀ hf : f < L * R,
      let lr := finProdFinEquiv.symm ⟨f, hf⟩
      A₁ lr.1 lr.2 = A₂ lr.1 lr.2 := by
    intro f
    induction f using Nat.strong_induction_on with
    | ind f ihf =>
      intro hf
      let fF : Fin (L * R) := ⟨f, hf⟩
      let lr := finProdFinEquiv.symm fF
      apply fam.alignment (A₁ lr.1 lr.2) (A₂ lr.1 lr.2)
      · rintro ⟨sub, a, b, ha, hb, hna⟩
        exact hns ⟨Sum.inr (lr.1, lr.2, sub), a, b, ha, hb, hna⟩
      · rintro ⟨k, i, p₁, p₂, h1, h2, hsep⟩
        have htot : (L * R) * (multAt L R kN h * sys.toBilateralSystem.B_pool k) + mStep sys L R kN h =
            multAt L R kN (h + 1) * sys.toBilateralSystem.B_pool k + mStep sys L R kN h := by
          simp only [multAt, F, pow_succ]; ring
        let outs₁ : Fin (L * R) → Fin (mStep sys L R kN h) → Option (Role × Word5 (poolWidth k)) :=
          fun g => let gLR := finProdFinEquiv.symm g; fam.parOut (A₁ gLR.1 gLR.2) k
        let outs₂ : Fin (L * R) → Fin (mStep sys L R kN h) → Option (Role × Word5 (poolWidth k)) :=
          fun g => let gLR := finProdFinEquiv.symm g; fam.parOut (A₂ gLR.1 gLR.2) k
        let hcnt₁ : ∀ g : Fin (L * R),
            (Finset.univ.filter fun j : Fin (mStep sys L R kN h) => (outs₁ g j).isSome).card =
            multAt L R kN h * sys.toBilateralSystem.B_pool k :=
          fun g => fam.parOut_isSomeCount (A₁ (finProdFinEquiv.symm g).1 (finProdFinEquiv.symm g).2) k
        let hcnt₂ : ∀ g : Fin (L * R),
            (Finset.univ.filter fun j : Fin (mStep sys L R kN h) => (outs₂ g j).isSome).card =
            multAt L R kN h * sys.toBilateralSystem.B_pool k :=
          fun g => fam.parOut_isSomeCount (A₂ (finProdFinEquiv.symm g).1 (finProdFinEquiv.symm g).2) k
        let prev₁ := BilateralSystem.runSeqState outs₁ hcnt₁ f (Nat.le_of_lt hf)
        let prev₂ := BilateralSystem.runSeqState outs₂ hcnt₂ f (Nat.le_of_lt hf)
        have hprev_eq : prev₁.1 = prev₂.1 :=
          BilateralSystem.runSeqState_congr outs₁ outs₂ hcnt₁ hcnt₂ f (Nat.le_of_lt hf) fun g hg => by
            dsimp only [outs₁, outs₂]
            rw [ihf g.val hg g.isLt]
        let rk0 : Fin ((L * R) * (multAt L R kN h * sys.toBilateralSystem.B_pool k) + mStep sys L R kN h) :=
          prev₁.1.res (by rw [prev₁.2]; omega) i
        have hrk_eq : prev₁.1.res (by rw [prev₁.2]; omega) i =
            prev₂.1.res (by rw [prev₂.2]; omega) i := by
          dsimp only [BilateralSystem.SeqState.res]
          have aux : ∀ (s₁ s₂ : BilateralSystem.SeqState (Role × Word5 (poolWidth k))
                ((L * R) * (multAt L R kN h * sys.toBilateralSystem.B_pool k) + mStep sys L R kN h))
              (h₁ : mStep sys L R kN h ≤ s₁.avail.length)
              (h₂ : mStep sys L R kN h ≤ s₂.avail.length),
              s₁ = s₂ → s₁.avail.get ⟨i.val, lt_of_lt_of_le i.isLt h₁⟩ =
                        s₂.avail.get ⟨i.val, lt_of_lt_of_le i.isLt h₂⟩ := by
            rintro s _ _ _ rfl; rfl
          exact aux prev₁.1 prev₂.1 (by rw [prev₁.2]; omega) (by rw [prev₂.2]; omega) hprev_eq
        let rk : Fin (multAt L R kN (h + 1) * sys.toBilateralSystem.B_pool k + mStep sys L R kN h) :=
          rk0.cast htot
        have hv1 : (rootSeqState sys L R kN A₁ k).1.val rk = some p₁ := by
          change (castSeqState htot (BilateralSystem.runSeqState outs₁ hcnt₁ (L * R) le_rfl).1).val rk = some p₁
          rw [seqState_cast_val]
          have hc : rk.cast htot.symm = rk0 := by ext; rfl
          rw [hc]
          exact BilateralSystem.runSeqState_preserves_val outs₁ hcnt₁ fF i p₁ h1
        have hv2 : (rootSeqState sys L R kN A₂ k).1.val rk = some p₂ := by
          change (castSeqState htot (BilateralSystem.runSeqState outs₂ hcnt₂ (L * R) le_rfl).1).val rk = some p₂
          rw [seqState_cast_val]
          have hc : rk.cast htot.symm = rk0 := by ext; rfl
          rw [hc]
          dsimp only [rk0]
          rw [hrk_eq]
          exact BilateralSystem.runSeqState_preserves_val outs₂ hcnt₂ fF i p₂ h2
        rcases pwSeparated_embedExtra (poolWidth_le k) hsep with ⟨e, a, b, ha, hb, hna⟩
        refine hns ⟨Sum.inl ⟨k, (rk, e)⟩, a, b, ?_, ?_, hna⟩
        · dsimp only [rootWord]; rw [hv1]; exact ha
        · dsimp only [rootWord]; rw [hv2]; exact hb
  funext l r
  have hf := hchild (finProdFinEquiv (l, r)).val (finProdFinEquiv (l, r)).isLt
  dsimp only at hf
  have hfin : (⟨(finProdFinEquiv (l, r)).val, (finProdFinEquiv (l, r)).isLt⟩ : Fin (L * R)) =
      finProdFinEquiv (l, r) := rfl
  rw [hfin, Equiv.symm_apply_apply] at hf
  exact hf

/-- Exact `specCount` of `rootWord A`: equals total child `specCount + parOutSpec` with ZERO overhead! -/
lemma root_specCount_eq {hL : 0 < L} {hR : 0 < R} {hkN : 0 < kN} {h : ℕ}
    {sc : RootSched sys L R kN h} (A : RootAssign sys L R kN hL hR hkN h sc) :
    specCount (rootWord sys L R kN A) =
    ∑ l : Fin L, ∑ r : Fin R,
      (specCount ((treeFamily sys L R kN hL hR hkN h).word (A l r)) +
       parOutSpec sys L R kN (treeFamily sys L R kN hL hR hkN h) (A l r)) := by
  let fam := treeFamily sys L R kN hL hR hkN h
  unfold specCount
  rw [Finset.card_filter]
  change (∑ p : (Σ k : Pool, Fin (multAt L R kN (h + 1) * sys.toBilateralSystem.B_pool k + mStep sys L R kN h) × ExtraCoord) ⊕
      (Fin L × Fin R × SubtreeCoord sys L R kN h),
      if (rootWord sys L R kN A p).isSome then 1 else 0) = _
  rw [Fintype.sum_sum_type]
  have hroot_sum :
      (∑ p : (Σ k : Pool, Fin (multAt L R kN (h + 1) * sys.toBilateralSystem.B_pool k + mStep sys L R kN h) × ExtraCoord),
        if (rootWord sys L R kN A (Sum.inl p)).isSome then 1 else 0) =
      ∑ l : Fin L, ∑ r : Fin R, parOutSpec sys L R kN fam (A l r) := by
    rw [Fintype.sum_sigma]
    have hk_eq : ∀ k : Pool,
        (∑ rke : Fin (multAt L R kN (h + 1) * sys.toBilateralSystem.B_pool k + mStep sys L R kN h) × ExtraCoord,
          if (rootWord sys L R kN A (Sum.inl ⟨k, rke⟩)).isSome then 1 else 0) =
        ∑ l : Fin L, ∑ r : Fin R, ∑ i : Fin (mStep sys L R kN h),
          match fam.parOut (A l r) k i with | some (_, w) => specCount w | none => 0 := by
      intro k
      rw [Fintype.sum_prod_type]
      have hrk : ∀ rk : Fin (multAt L R kN (h + 1) * sys.toBilateralSystem.B_pool k + mStep sys L R kN h),
          (∑ e : ExtraCoord,
            if (rootWord sys L R kN A (Sum.inl ⟨k, (rk, e)⟩)).isSome then 1 else 0) =
          match (rootSeqState sys L R kN A k).1.val rk with
          | some (_, w) => specCount w | none => 0 := by
        intro rk
        dsimp only [rootWord]
        have haux : ∀ ov : Option (Role × Word5 (poolWidth k)),
            (∑ e : ExtraCoord,
              if (match ov with
                  | some (_, w) => embedExtra (poolWidth_le k) w e
                  | none => none).isSome then 1 else 0) =
            match ov with | some (_, w) => specCount w | none => 0 := by
          rintro (_ | ⟨a, w⟩)
          · simp
          · rw [← Finset.card_filter]; exact specCount_embedExtra (poolWidth_le k) w
        exact haux ((rootSeqState sys L R kN A k).1.val rk)
      rw [Finset.sum_congr rfl fun rk _ => hrk rk]
      have htot : (L * R) * (multAt L R kN h * sys.toBilateralSystem.B_pool k) + mStep sys L R kN h =
          multAt L R kN (h + 1) * sys.toBilateralSystem.B_pool k + mStep sys L R kN h := by
        simp only [multAt, F, pow_succ]; ring
      let outs : Fin (L * R) → Fin (mStep sys L R kN h) → Option (Role × Word5 (poolWidth k)) :=
        fun f => let lr := finProdFinEquiv.symm f; fam.parOut (A lr.1 lr.2) k
      let hcnt : ∀ f : Fin (L * R),
          (Finset.univ.filter fun i : Fin (mStep sys L R kN h) => (outs f i).isSome).card =
          multAt L R kN h * sys.toBilateralSystem.B_pool k :=
        fun f => fam.parOut_isSomeCount (A (finProdFinEquiv.symm f).1 (finProdFinEquiv.symm f).2) k
      have hre : (∑ rk : Fin (multAt L R kN (h + 1) * sys.toBilateralSystem.B_pool k + mStep sys L R kN h),
          match (rootSeqState sys L R kN A k).1.val rk with | some (_, w) => specCount w | none => 0) =
          ∑ rk : Fin ((L * R) * (multAt L R kN h * sys.toBilateralSystem.B_pool k) + mStep sys L R kN h),
            match (BilateralSystem.runSeqState outs hcnt (L * R) le_rfl).1.val rk with
            | some p => specCount p.2 | none => 0 := by
        refine Fintype.sum_equiv (finCongr htot.symm) _ _ fun rk => ?_
        change (match (castSeqState htot (BilateralSystem.runSeqState outs hcnt (L * R) le_rfl).1).val rk with
            | some (_, w) => specCount w | none => 0) = _
        rw [seqState_cast_val]
        have hc : rk.cast htot.symm = (finCongr htot.symm) rk := rfl
        rw [hc]
        cases (BilateralSystem.runSeqState outs hcnt (L * R) le_rfl).1.val ((finCongr htot.symm) rk) <;> rfl
      rw [hre]
      have hs := BilateralSystem.runSeqState_sum outs hcnt (fun p => specCount p.2) (L * R) le_rfl
      have hs' : (∑ rk : Fin ((L * R) * (multAt L R kN h * sys.toBilateralSystem.B_pool k) + mStep sys L R kN h),
          match (BilateralSystem.runSeqState outs hcnt (L * R) le_rfl).1.val rk with
          | some p => specCount p.2 | none => 0) =
          ∑ f : Fin (L * R), ∑ i : Fin (mStep sys L R kN h),
            match outs f i with | some (_, w) => specCount w | none => 0 := by
        convert hs using 1
        · refine Finset.sum_congr rfl fun rk _ => ?_
          cases (BilateralSystem.runSeqState outs hcnt (L * R) le_rfl).1.val rk <;> rfl
        · refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun i _ => ?_
          cases outs f i <;> rfl
      rw [hs']
      symm
      have hprod := (Fintype.sum_prod_type (fun p : Fin L × Fin R =>
        ∑ i : Fin (mStep sys L R kN h),
          match fam.parOut (A p.1 p.2) k i with | some (_, w) => specCount w | none => 0)).symm
      exact hprod.trans (Fintype.sum_equiv finProdFinEquiv _ _ fun lr => by
        dsimp only [outs]; rw [Equiv.symm_apply_apply])
    simp_rw [hk_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    rfl
  have hsub_sum :
      (∑ p : Fin L × Fin R × SubtreeCoord sys L R kN h,
        if (rootWord sys L R kN A (Sum.inr p)).isSome then 1 else 0) =
      ∑ l : Fin L, ∑ r : Fin R, specCount (fam.word (A l r)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.card_filter]; rfl
  rw [hroot_sum, hsub_sum, add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => (Finset.sum_add_distrib).symm

open scoped Classical in
/-- **Root Expected Weight Identity**:
    For every root schedule `sc`, `rootCode sc` is a genuine standalone `IsPartialCode` on `RootCoord h`,
    and its expected weight over `RootSched h` is EXACTLY `(subtreeExpectedWt (treeFamily h)) ^ (F L R)`! -/
theorem expected_weight_root (hL : 0 < L) (hR : 0 < R) (hkN : 0 < kN) (h : ℕ) :
    ∃ (rootCode : RootSched sys L R kN h → Finset (PartialWord (RootCoord sys L R kN h))),
      (∀ sc, IsPartialCode (rootCode sc)) ∧
      (∑ sc : RootSched sys L R kN h, rootProb sys L R kN sc * pwWeight sys.t (rootCode sc)) =
      (subtreeExpectedWt sys L R kN (treeFamily sys L R kN hL hR hkN h)) ^ (F L R) := by
  let fam := treeFamily sys L R kN hL hR hkN h
  let _ : ∀ s, Fintype (fam.Assign s) := fam.assignFintype
  let rootCode (sc : RootSched sys L R kN h) : Finset (PartialWord (RootCoord sys L R kN h)) :=
    Finset.univ.image (fun A : RootAssign sys L R kN hL hR hkN h sc => rootWord sys L R kN A)
  refine ⟨rootCode, ?_, ?_⟩
  · intro sc u hu v hv hne
    rcases Finset.mem_image.mp hu with ⟨A₁, _, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨A₂, _, rfl⟩
    by_contra hns
    exact hne (congrArg (rootWord sys L R kN) (root_alignment sys L R kN A₁ A₂ hns))
  · have hwt_sc : ∀ sc : RootSched sys L R kN h,
        pwWeight sys.t (rootCode sc) =
        ∏ l : Fin L, ∏ r : Fin R,
          ∑ A : fam.Assign (sc l r),
            (sys.t⁻¹) ^ (specCount (fam.word A) + parOutSpec sys L R kN fam A) := by
      intro sc
      unfold pwWeight rootCode
      rw [Finset.sum_image]
      · simp_rw [root_specCount_eq, ← Finset.prod_pow_eq_pow_sum]
        have hpi := (Fintype.prod_sum (fun (l : Fin L) (g : ∀ r : Fin R, fam.Assign (sc l r)) =>
          ∏ r : Fin R, (sys.t⁻¹) ^ (specCount (fam.word (g r)) + parOutSpec sys L R kN fam (g r)))).symm
        change (∑ A : ∀ l : Fin L, ∀ r : Fin R, fam.Assign (sc l r),
          ∏ l : Fin L, ∏ r : Fin R,
            (sys.t⁻¹) ^ (specCount (fam.word (A l r)) + parOutSpec sys L R kN fam (A l r))) = _
        rw [hpi]
        refine Finset.prod_congr rfl fun l _ => ?_
        exact Fintype.prod_sum (fun (r : Fin R) (a : fam.Assign (sc l r)) =>
          (sys.t⁻¹) ^ (specCount (fam.word a) + parOutSpec sys L R kN fam a)) |>.symm
      · intro A₁ _ A₂ _ hEq
        dsimp only at hEq
        by_contra hne
        apply hne
        apply root_alignment sys L R kN A₁ A₂
        rw [hEq]
        rintro ⟨i, a, b, ha, hb, hna⟩
        rw [ha] at hb; injection hb with hab; subst hab
        exact hna (adjC7_refl a)
    simp_rw [hwt_sc, rootProb, ← Finset.prod_mul_distrib]
    have hL_f := (Fintype.prod_sum (fun (_ : Fin L) (g : Fin R → SubtreeSched sys L R kN h) =>
      ∏ r : Fin R, schedProb sys L R kN (g r) *
        ∑ A : fam.Assign (g r),
          (sys.t⁻¹) ^ (specCount (fam.word A) + parOutSpec sys L R kN fam A))).symm
    change (∑ sc : Fin L → Fin R → SubtreeSched sys L R kN h,
      ∏ l : Fin L, ∏ r : Fin R, schedProb sys L R kN (sc l r) *
        ∑ A : fam.Assign (sc l r),
          (sys.t⁻¹) ^ (specCount (fam.word A) + parOutSpec sys L R kN fam A)) = _
    rw [hL_f]
    have hrow : ∀ _l : Fin L,
        (∑ cSl : Fin R → SubtreeSched sys L R kN h,
          ∏ r : Fin R, schedProb sys L R kN (cSl r) *
            ∑ A : fam.Assign (cSl r),
              (sys.t⁻¹) ^ (specCount (fam.word A) + parOutSpec sys L R kN fam A)) =
        (subtreeExpectedWt sys L R kN fam) ^ R := by
      intro _l
      rw [(Fintype.prod_sum (fun (_r : Fin R) (s : SubtreeSched sys L R kN h) =>
        schedProb sys L R kN s *
          ∑ A : fam.Assign s,
            (sys.t⁻¹) ^ (specCount (fam.word A) + parOutSpec sys L R kN fam A))).symm]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rfl
    rw [Finset.prod_congr rfl fun l _ => hrow l]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm R L]

/-! ## 3. Log-Recursion Lower Bound & Explicit Asymptotic Choice `(L, R, kN, h)` -/

/-- `subtreeExpectedWt (treeFamily rem) > 0` for every height `rem`. -/
lemma subtreeExpectedWt_pos (hL : 0 < L) (hR : 0 < R) (hkN : 0 < kN) :
    ∀ rem : ℕ, 0 < subtreeExpectedWt sys L R kN (treeFamily sys L R kN hL hR hkN rem)
  | 0 => by
    have hleaf := expected_weight_leaf sys L R kN hkN
    have hcard_pos : (0 : ℝ) < (sys.activeSigs.card : ℝ) :=
      Nat.cast_pos.mpr sys.hactive_nonempty.card_pos
    have hρ_pos : 0 < sys.ρ := lt_trans zero_lt_one sys.hρ_gt
    have ht_pos : 0 < sys.t := lt_of_lt_of_le zero_lt_one sys.ht
    have hrhs_pos : 0 < (sys.ρ / ((sys.activeSigs.card : ℝ) * sys.t ^ 90)) ^ (nCopy sys L R kN 0) :=
      pow_pos (div_pos hρ_pos (mul_pos hcard_pos (pow_pos ht_pos 90))) _
    have hpref_pos : 0 < ((nCopy sys L R kN 0 + 1 : ℝ) ^ sys.toBilateralSystem.totalAlts) := by
      positivity
    have hmul_pos : 0 < ((nCopy sys L R kN 0 + 1 : ℝ) ^ sys.toBilateralSystem.totalAlts) *
        subtreeExpectedWt sys L R kN (leafFamily sys L R kN hkN) :=
      lt_of_lt_of_le hrhs_pos hleaf
    exact pos_of_mul_pos_right hmul_pos hpref_pos.le
  | rem + 1 => by
    have ih := subtreeExpectedWt_pos hL hR hkN rem
    have hint := expected_weight_internal sys L R kN hL hR hkN (treeFamily sys L R kN hL hR hkN rem)
    have hρ_pos : 0 < sys.ρ := lt_trans zero_lt_one sys.hρ_gt
    have ht_pos : 0 < sys.t := lt_of_lt_of_le zero_lt_one sys.ht
    have hrhs_pos : 0 < (subtreeExpectedWt sys L R kN (treeFamily sys L R kN hL hR hkN rem)) ^ (F L R) *
        sys.ρ ^ (nCopy sys L R kN (rem + 1)) :=
      mul_pos (pow_pos ih _) (pow_pos hρ_pos _)
    have hsc_pos : 0 < ∏ k : Pool,
        (Real.exp 1 * (1 + (batchMult L R kN rem * sys.toBilateralSystem.B_pool k : ℝ) /
          (mStep sys L R kN rem : ℝ))) ^ (mStep sys L R kN rem) :=
      Finset.prod_pos fun k _ => pow_pos (mul_pos (Real.exp_pos 1) (by positivity)) _
    have hpref_pos : 0 < ((nCopy sys L R kN (rem + 1) + 1 : ℝ) ^ sys.toBilateralSystem.totalAlts) *
        (((batchW sys L R kN rem + 1 : ℝ) ^ sys.activeSigs.card) *
          ∏ k : Pool, (Real.exp 1 * (1 + (batchMult L R kN rem * sys.toBilateralSystem.B_pool k : ℝ) /
            (mStep sys L R kN rem : ℝ))) ^ (mStep sys L R kN rem)) ^ L *
        ((37 : ℝ) * sys.t ^ 45) ^ (batchW sys L R kN rem) := by
      apply mul_pos (mul_pos (by positivity) (pow_pos (mul_pos (by positivity) hsc_pos) _))
      exact pow_pos (mul_pos (by norm_num) (pow_pos ht_pos 45)) _
    have hmul_pos := lt_of_lt_of_le hrhs_pos hint
    exact pos_of_mul_pos_right hmul_pos hpref_pos.le

/-- Clean spare-cost upper bound using `B_pool k ≤ 2 * Z`:
    `spareCost ≤ (exp 1 * (1 + R)) ^ (18 * mStep rem)`. -/
lemma spareCost_le (hL : 0 < L) (hR : 0 < R) (hkN : 0 < kN) (rem : ℕ) :
    (∏ k : Pool,
      (Real.exp 1 * (1 + (batchMult L R kN rem * sys.toBilateralSystem.B_pool k : ℝ) /
        (mStep sys L R kN rem : ℝ))) ^ (mStep sys L R kN rem)) ≤
    (Real.exp 1 * (1 + (R : ℝ))) ^ (36 * mStep sys L R kN rem) := by
  have hm_pos : 0 < multAt L R kN rem := multAt_pos L R kN hL hR hkN rem
  have hm_step_pos : (0 : ℝ) < (mStep sys L R kN rem : ℝ) := Nat.cast_pos.mpr (mStep_pos sys L R kN hL hR hkN rem)
  have hterm : ∀ k : Pool,
      (Real.exp 1 * (1 + (batchMult L R kN rem * sys.toBilateralSystem.B_pool k : ℝ) /
        (mStep sys L R kN rem : ℝ))) ^ (mStep sys L R kN rem) ≤
      (Real.exp 1 * (1 + (R : ℝ))) ^ (mStep sys L R kN rem) := by
    intro k
    have hBk : (sys.toBilateralSystem.B_pool k : ℝ) ≤ 2 * (sys.Z : ℝ) := by
      exact_mod_cast sys.toBilateralSystem.B_pool_le_two_Z k
    have hfrac : (batchMult L R kN rem * sys.toBilateralSystem.B_pool k : ℝ) / (mStep sys L R kN rem : ℝ) ≤ (R : ℝ) := by
      rw [div_le_iff₀ hm_step_pos]
      have hcast_b : (batchMult L R kN rem : ℝ) = (R : ℝ) * (multAt L R kN rem : ℝ) := by
        simp [batchMult]
      have hcast_m : (mStep sys L R kN rem : ℝ) = 3456 * ((multAt L R kN rem : ℝ) * (sys.Z : ℝ)) := by
        simp [mStep, nCopy]
      rw [hcast_b, hcast_m]
      have hmnn : (0 : ℝ) ≤ (R : ℝ) * (multAt L R kN rem : ℝ) := by positivity
      have hZnn : (0 : ℝ) ≤ (sys.Z : ℝ) := Nat.cast_nonneg _
      nlinarith
    apply pow_le_pow_left₀ (mul_nonneg (Real.exp_pos 1).le (by positivity))
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos 1).le
  have hprod_le_set : ∀ s : Finset Pool,
      (∏ k ∈ s,
        (Real.exp 1 * (1 + (batchMult L R kN rem * sys.toBilateralSystem.B_pool k : ℝ) /
          (mStep sys L R kN rem : ℝ))) ^ (mStep sys L R kN rem)) ≤
      ∏ _k ∈ s, (Real.exp 1 * (1 + (R : ℝ))) ^ (mStep sys L R kN rem) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hks ih =>
      rw [Finset.prod_insert hks, Finset.prod_insert hks]
      exact mul_le_mul (hterm k) ih
        (Finset.prod_nonneg fun _ _ => pow_nonneg (mul_nonneg (Real.exp_pos 1).le (by positivity)) _)
        (pow_nonneg (mul_nonneg (Real.exp_pos 1).le (by positivity)) _)
  have hprod_le := hprod_le_set Finset.univ
  refine le_trans hprod_le (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm (mStep sys L R kN rem) 36]

/-- Per-copy log-weight step inequality for `a(rem) = log (E(rem)) / n(rem)`:
    `a(rem + 1) ≥ a(rem) + log ρ - (J + |activeSigs|) * 2 / √kN - 373248 / √R - log (37 * t^45) / L`! -/
lemma log_expected_step (hL : 0 < L) (hR : 0 < R) (hkN : 0 < kN) (rem : ℕ) :
    let E (m : ℕ) := subtreeExpectedWt sys L R kN (treeFamily sys L R kN hL hR hkN m)
    Real.log (E (rem + 1)) / (nCopy sys L R kN (rem + 1) : ℝ) ≥
    Real.log (E rem) / (nCopy sys L R kN rem : ℝ) + Real.log sys.ρ -
      ((sys.toBilateralSystem.totalAlts + sys.activeSigs.card : ℝ) * (2 / Real.sqrt (kN : ℝ)) +
       (373248 : ℝ) / Real.sqrt (R : ℝ) +
       Real.log (37 * sys.t ^ 45) / (L : ℝ)) := by
  intro E
  let B := sys.toBilateralSystem
  let n := nCopy sys L R kN (rem + 1)
  let W := batchW sys L R kN rem
  let mS := mStep sys L R kN rem
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (multAt_pos L R kN hL hR hkN (rem + 1)) sys.hZ_pos)
  have hW_pos : (0 : ℝ) < (W : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (batchMult_pos L R kN hL hR hkN rem) sys.hZ_pos)
  have hn_rem_pos : (0 : ℝ) < (nCopy sys L R kN rem : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (multAt_pos L R kN hL hR hkN rem) sys.hZ_pos)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hkN_pos : (0 : ℝ) < (kN : ℝ) := Nat.cast_pos.mpr hkN
  have ht_pos : 0 < sys.t := lt_of_lt_of_le zero_lt_one sys.ht
  have hρ_pos : 0 < sys.ρ := lt_trans zero_lt_one sys.hρ_gt
  have hE_pos : 0 < E rem := subtreeExpectedWt_pos sys L R kN hL hR hkN rem
  have hE1_pos : 0 < E (rem + 1) := subtreeExpectedWt_pos sys L R kN hL hR hkN (rem + 1)
  -- Take logs of `expected_weight_internal` with `spareCost_le`:
  have hint := expected_weight_internal sys L R kN hL hR hkN (treeFamily sys L R kN hL hR hkN rem)
  have hsp := spareCost_le sys L R kN hL hR hkN rem
  have hbound :
      (E rem) ^ (F L R) * sys.ρ ^ n ≤
      ((n + 1 : ℝ) ^ B.totalAlts) *
      (((W + 1 : ℝ) ^ sys.activeSigs.card) * (Real.exp 1 * (1 + (R : ℝ))) ^ (36 * mS)) ^ L *
      ((37 : ℝ) * sys.t ^ 45) ^ W * E (rem + 1) := by
    refine le_trans hint ?_
    apply mul_le_mul_of_nonneg_right _ hE1_pos.le
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (mul_nonneg (by norm_num) (pow_nonneg ht_pos.le 45)) _)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀
    · exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => pow_nonneg (mul_nonneg (Real.exp_pos 1).le (by positivity)) _)
    · exact mul_le_mul_of_nonneg_left hsp (by positivity)
  have hlog := Real.log_le_log (mul_pos (pow_pos hE_pos _) (pow_pos hρ_pos _)) hbound
  -- Expand both sides of `hlog`:
  have h19_pos : (0 : ℝ) < 37 * sys.t ^ 45 := mul_pos (by norm_num) (pow_pos ht_pos 45)
  have hsp_base_pos : (0 : ℝ) < Real.exp 1 * (1 + (R : ℝ)) := mul_pos (Real.exp_pos 1) (by positivity)
  have hlhs_log : Real.log ((E rem) ^ (F L R) * sys.ρ ^ n) =
      (F L R : ℝ) * Real.log (E rem) + (n : ℝ) * Real.log sys.ρ := by
    rw [Real.log_mul (pow_pos hE_pos _).ne' (pow_pos hρ_pos _).ne', Real.log_pow, Real.log_pow]
  have hrhs_log :
      Real.log (((n + 1 : ℝ) ^ B.totalAlts) *
        (((W + 1 : ℝ) ^ sys.activeSigs.card) * (Real.exp 1 * (1 + (R : ℝ))) ^ (36 * mS)) ^ L *
        ((37 : ℝ) * sys.t ^ 45) ^ W * E (rem + 1)) =
      (B.totalAlts : ℝ) * Real.log ((n : ℝ) + 1) +
      (L : ℝ) * ((sys.activeSigs.card : ℝ) * Real.log ((W : ℝ) + 1) +
        ((36 * mS : ℕ) : ℝ) * Real.log (Real.exp 1 * (1 + (R : ℝ)))) +
      (W : ℝ) * Real.log (37 * sys.t ^ 45) + Real.log (E (rem + 1)) := by
    have hp1 : (0 : ℝ) < ((n + 1 : ℝ) ^ B.totalAlts) := by positivity
    have hp2 : (0 : ℝ) < (((W + 1 : ℝ) ^ sys.activeSigs.card) * (Real.exp 1 * (1 + (R : ℝ))) ^ (36 * mS)) ^ L :=
      pow_pos (mul_pos (by positivity) (pow_pos hsp_base_pos _)) _
    have hp3 : (0 : ℝ) < ((37 : ℝ) * sys.t ^ 45) ^ W := pow_pos h19_pos _
    rw [Real.log_mul (mul_pos (mul_pos hp1 hp2) hp3).ne' hE1_pos.ne',
        Real.log_mul (mul_pos hp1 hp2).ne' hp3.ne',
        Real.log_mul hp1.ne' hp2.ne',
        Real.log_pow, Real.log_pow, Real.log_pow,
        Real.log_mul (by positivity : ((W + 1 : ℝ) ^ sys.activeSigs.card) ≠ 0) (pow_pos hsp_base_pos _).ne',
        Real.log_pow, Real.log_pow]
  rw [hlhs_log, hrhs_log] at hlog
  -- Divide `hlog` by `n = L * W = L * R * nCopy rem`!
  have hdiv := div_le_div_of_nonneg_right hlog hn_pos.le
  have hn_eq_LW : (n : ℝ) = (L : ℝ) * (W : ℝ) := by
    exact_mod_cast (L_mul_batchW sys L R kN rem).symm
  have hn_eq_Fn : (n : ℝ) = (F L R : ℝ) * (nCopy sys L R kN rem : ℝ) := by
    have : nCopy sys L R kN (rem + 1) = F L R * nCopy sys L R kN rem := by
      simp only [nCopy, multAt, F, pow_succ]; ring
    exact_mod_cast this
  have h18mS : ((L : ℝ) * ((36 * mS : ℕ) : ℝ)) / (n : ℝ) = (124416 : ℝ) / (R : ℝ) := by
    have hEq : L * (36 * mS) * R = 124416 * n := by
      simp only [mS, mStep, n, nCopy, multAt, F, pow_succ]; ring
    have hEqR : (L : ℝ) * ((36 * mS : ℕ) : ℝ) * (R : ℝ) = 124416 * (n : ℝ) := by exact_mod_cast hEq
    rw [div_eq_div_iff hn_pos.ne' hR_pos.ne']; exact hEqR
  have hterm_E : ((F L R : ℝ) * Real.log (E rem)) / (n : ℝ) =
      Real.log (E rem) / (nCopy sys L R kN rem : ℝ) := by
    rw [hn_eq_Fn]; field_simp [hn_rem_pos.ne', (Nat.cast_pos.mpr (Nat.mul_pos hL hR) : (0 : ℝ) < (F L R : ℝ)).ne']
  have hterm_ρ : ((n : ℝ) * Real.log sys.ρ) / (n : ℝ) = Real.log sys.ρ :=
    mul_div_cancel_left₀ _ hn_pos.ne'
  have hterm_W : ((L : ℝ) * ((sys.activeSigs.card : ℝ) * Real.log ((W : ℝ) + 1))) / (n : ℝ) =
      (sys.activeSigs.card : ℝ) * (Real.log ((W : ℝ) + 1) / (W : ℝ)) := by
    rw [hn_eq_LW]; field_simp [hL_pos.ne', hW_pos.ne']
  have hterm_19 : ((W : ℝ) * Real.log (37 * sys.t ^ 45)) / (n : ℝ) =
      Real.log (37 * sys.t ^ 45) / (L : ℝ) := by
    rw [hn_eq_LW]; field_simp [hL_pos.ne', hW_pos.ne']
  -- Bound `log (n+1) / n ≤ 2 / √kN`, `log (W+1) / W ≤ 2 / √kN`, `124416 * log(e*(1+R)) / R ≤ 373248 / √R`!
  have hkN_le_n : kN ≤ n := by
    have h1 : 1 ≤ (F L R) ^ (rem + 1) * sys.Z :=
      Nat.mul_pos (pow_pos (Nat.mul_pos hL hR) _) sys.hZ_pos
    calc kN = kN * 1 := (Nat.mul_one kN).symm
      _ ≤ kN * ((F L R) ^ (rem + 1) * sys.Z) := Nat.mul_le_mul_left kN h1
      _ = n := by simp only [n, nCopy, multAt]; ring
  have hkN_le_W : kN ≤ W := by
    have h1 : 1 ≤ R * (F L R) ^ rem * sys.Z :=
      Nat.mul_pos (Nat.mul_pos hR (pow_pos (Nat.mul_pos hL hR) _)) sys.hZ_pos
    calc kN = kN * 1 := (Nat.mul_one kN).symm
      _ ≤ kN * (R * (F L R) ^ rem * sys.Z) := Nat.mul_le_mul_left kN h1
      _ = W := by simp only [W, batchW, batchMult, multAt]; ring
  have hlog_n : Real.log ((n : ℝ) + 1) / (n : ℝ) ≤ 2 / Real.sqrt (kN : ℝ) :=
    le_trans (log_add_one_div_le n (lt_of_lt_of_le hkN hkN_le_n))
      (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hkN_pos)
        (Real.sqrt_le_sqrt (Nat.cast_le.mpr hkN_le_n)))
  have hlog_W : Real.log ((W : ℝ) + 1) / (W : ℝ) ≤ 2 / Real.sqrt (kN : ℝ) :=
    le_trans (log_add_one_div_le W (lt_of_lt_of_le hkN hkN_le_W))
      (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hkN_pos)
        (Real.sqrt_le_sqrt (Nat.cast_le.mpr hkN_le_W)))
  have hlog_R : (124416 : ℝ) * (Real.log (Real.exp 1 * (1 + (R : ℝ))) / (R : ℝ)) ≤
      (373248 : ℝ) / Real.sqrt (R : ℝ) := by
    have h := log_exp_one_add_div_le R hR
    have hmul := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 124416)
    refine le_trans hmul (le_of_eq ?_)
    ring
  have hJ_le : ((B.totalAlts : ℝ) * Real.log ((n : ℝ) + 1)) / (n : ℝ) ≤
      (B.totalAlts : ℝ) * (2 / Real.sqrt (kN : ℝ)) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hlog_n (Nat.cast_nonneg _)
  have hA_le : (sys.activeSigs.card : ℝ) * (Real.log ((W : ℝ) + 1) / (W : ℝ)) ≤
      (sys.activeSigs.card : ℝ) * (2 / Real.sqrt (kN : ℝ)) :=
    mul_le_mul_of_nonneg_left hlog_W (Nat.cast_nonneg _)
  have hsp_eq : ((L : ℝ) * (((36 * mS : ℕ) : ℝ) * Real.log (Real.exp 1 * (1 + (R : ℝ))))) / (n : ℝ) =
      (124416 : ℝ) * (Real.log (Real.exp 1 * (1 + (R : ℝ))) / (R : ℝ)) := by
    rw [← mul_assoc, mul_div_right_comm, h18mS]; ring
  -- Assemble the divided log inequality:
  have hdiv_exp :
      Real.log (E rem) / (nCopy sys L R kN rem : ℝ) + Real.log sys.ρ ≤
      ((B.totalAlts : ℝ) * Real.log ((n : ℝ) + 1)) / (n : ℝ) +
      (sys.activeSigs.card : ℝ) * (Real.log ((W : ℝ) + 1) / (W : ℝ)) +
      (124416 : ℝ) * (Real.log (Real.exp 1 * (1 + (R : ℝ))) / (R : ℝ)) +
      Real.log (37 * sys.t ^ 45) / (L : ℝ) +
      Real.log (E (rem + 1)) / (n : ℝ) := by
    have hl : ((F L R : ℝ) * Real.log (E rem) + (n : ℝ) * Real.log sys.ρ) / (n : ℝ) =
        Real.log (E rem) / (nCopy sys L R kN rem : ℝ) + Real.log sys.ρ := by
      rw [add_div, hterm_E, hterm_ρ]
    have hr :
        ((B.totalAlts : ℝ) * Real.log ((n : ℝ) + 1) +
          (L : ℝ) * ((sys.activeSigs.card : ℝ) * Real.log ((W : ℝ) + 1) +
            ((36 * mS : ℕ) : ℝ) * Real.log (Real.exp 1 * (1 + (R : ℝ)))) +
          (W : ℝ) * Real.log (37 * sys.t ^ 45) + Real.log (E (rem + 1))) / (n : ℝ) =
        ((B.totalAlts : ℝ) * Real.log ((n : ℝ) + 1)) / (n : ℝ) +
        (sys.activeSigs.card : ℝ) * (Real.log ((W : ℝ) + 1) / (W : ℝ)) +
        (124416 : ℝ) * (Real.log (Real.exp 1 * (1 + (R : ℝ))) / (R : ℝ)) +
        Real.log (37 * sys.t ^ 45) / (L : ℝ) +
        Real.log (E (rem + 1)) / (n : ℝ) := by
      rw [add_div, add_div, add_div, mul_add, add_div, hterm_W, hsp_eq, hterm_19]
      ring
    rw [hl, hr] at hdiv
    exact hdiv
  linarith

end RootTree

/-! ## 4. Main Theorems: `certifiedBilateral_exists_indepSet` & `certifiedBilateral_lt_shannonCapacity` -/

open scoped Classical in
/-- **Unconditional Bilateral Matching Theorem (Partial-Code → Ordinary Independent Set)**:
    Any `sys : CertifiedBilateralSystem` (with `t ≥ 1` and gain floor `ρ > 1`) yields an
    explicit finite dimension `d > 0` and ordinary independent set `S ⊆ (Fin d → Fin 7)`
    in `C_7^{\boxtimes d}` strictly beating `sys.t ^ d`! -/
theorem certifiedBilateral_exists_indepSet (sys : CertifiedBilateralSystem) :
    ∃ d : ℕ, 0 < d ∧ ∃ S : Finset (Fin d → Fin 7),
      IsIndepSet d S ∧ sys.t ^ d < (S.card : ℝ) := by
  let δ : ℝ := Real.log sys.ρ
  have hδ : 0 < δ := Real.log_pos sys.hρ_gt
  have ht_pos : 0 < sys.t := lt_of_lt_of_le zero_lt_one sys.ht
  -- Choose concrete `(L, R, kN)` so total per-copy overhead ≤ δ / 2!
  let L : ℕ := Nat.ceil (8 * Real.log (37 * sys.t ^ 45) / δ) + 1
  let sR : ℕ := Nat.ceil (8 * (373248 : ℝ) / δ) + 1
  let R : ℕ := sR * sR
  let sk : ℕ := Nat.ceil (8 * ((sys.toBilateralSystem.totalAlts + sys.activeSigs.card : ℕ) : ℝ) / δ) + 1
  let kN : ℕ := sk * sk
  have hL : 0 < L := Nat.succ_pos _
  have hsR : 0 < sR := Nat.succ_pos _
  have hR : 0 < R := Nat.mul_pos hsR hsR
  have hsk : 0 < sk := Nat.succ_pos _
  have hkN : 0 < kN := Nat.mul_pos hsk hsk
  have hL_bound : Real.log (37 * sys.t ^ 45) / (L : ℝ) ≤ δ / 8 := by
    have hL_gt : 8 * Real.log (37 * sys.t ^ 45) / δ < (L : ℝ) := by
      have hle := Nat.le_ceil (8 * Real.log (37 * sys.t ^ 45) / δ)
      have hcast : (L : ℝ) = (Nat.ceil (8 * Real.log (37 * sys.t ^ 45) / δ) : ℝ) + 1 := by simp [L]
      linarith
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    rw [div_le_iff₀ hL_pos]
    have h1 := (div_lt_iff₀ hδ).mp hL_gt
    linarith
  have hR_bound : (373248 : ℝ) / Real.sqrt (R : ℝ) ≤ δ / 8 := by
    have hsqrtR : Real.sqrt (R : ℝ) = (sR : ℝ) := by
      have : (R : ℝ) = (sR : ℝ) ^ 2 := by simp [R, sq]
      rw [this, Real.sqrt_sq (Nat.cast_nonneg _)]
    rw [hsqrtR]
    have hsR_gt : 8 * (373248 : ℝ) / δ < (sR : ℝ) := by
      have hle := Nat.le_ceil (8 * (373248 : ℝ) / δ)
      have hcast : (sR : ℝ) = (Nat.ceil (8 * (373248 : ℝ) / δ) : ℝ) + 1 := by simp [sR]
      linarith
    have hsR_pos : (0 : ℝ) < (sR : ℝ) := Nat.cast_pos.mpr hsR
    rw [div_le_iff₀ hsR_pos]
    have h1 := (div_lt_iff₀ hδ).mp hsR_gt
    linarith
  have hkN_bound :
      ((sys.toBilateralSystem.totalAlts + sys.activeSigs.card : ℝ) * (2 / Real.sqrt (kN : ℝ))) ≤ δ / 4 := by
    have hsqrtk : Real.sqrt (kN : ℝ) = (sk : ℝ) := by
      have : (kN : ℝ) = (sk : ℝ) ^ 2 := by simp [kN, sq]
      rw [this, Real.sqrt_sq (Nat.cast_nonneg _)]
    rw [hsqrtk]
    have hsk_gt : 8 * ((sys.toBilateralSystem.totalAlts + sys.activeSigs.card : ℕ) : ℝ) / δ < (sk : ℝ) := by
      have hle := Nat.le_ceil (8 * ((sys.toBilateralSystem.totalAlts + sys.activeSigs.card : ℕ) : ℝ) / δ)
      have hcast : (sk : ℝ) =
          (Nat.ceil (8 * ((sys.toBilateralSystem.totalAlts + sys.activeSigs.card : ℕ) : ℝ) / δ) : ℝ) + 1 := by
        simp [sk]
      linarith
    have hsk_pos : (0 : ℝ) < (sk : ℝ) := Nat.cast_pos.mpr hsk
    have h1 := (div_lt_iff₀ hδ).mp hsk_gt
    have hcast_sum : ((sys.toBilateralSystem.totalAlts + sys.activeSigs.card : ℕ) : ℝ) =
        (sys.toBilateralSystem.totalAlts : ℝ) + (sys.activeSigs.card : ℝ) := by push_cast; rfl
    rw [hcast_sum] at h1
    have hmul_eq :
        ((sys.toBilateralSystem.totalAlts : ℝ) + (sys.activeSigs.card : ℝ)) * (2 / (sk : ℝ)) =
        (2 * ((sys.toBilateralSystem.totalAlts : ℝ) + (sys.activeSigs.card : ℝ))) / (sk : ℝ) := by
      ring
    rw [hmul_eq, div_le_iff₀ hsk_pos]
    linarith
  -- Step induction: `a(h) ≥ a(0) + h * (δ / 2)`!
  let a (rem : ℕ) : ℝ :=
    Real.log (subtreeExpectedWt sys L R kN (treeFamily sys L R kN hL hR hkN rem)) /
      (nCopy sys L R kN rem : ℝ)
  have ha_step : ∀ rem : ℕ, a (rem + 1) ≥ a rem + δ / 2 := by
    intro rem
    have hs := log_expected_step sys L R kN hL hR hkN rem
    dsimp only [a]
    linarith
  have ha_ind : ∀ h : ℕ, a h ≥ a 0 + (h : ℝ) * (δ / 2) := by
    intro h
    induction h with
    | zero => simp
    | succ m ih =>
      have hs := ha_step m
      push_cast
      linarith
  -- Choose `h` large enough that `a h > 0`, hence `subtreeExpectedWt (treeFamily h) > 1`!
  obtain ⟨h, hh_def⟩ : ∃ h : ℕ, h = Nat.ceil (2 * (|a 0| + 1) / δ) + 1 := ⟨_, rfl⟩
  have ha_h_pos : 0 < a h := by
    have hh_gt : 2 * (|a 0| + 1) / δ < (h : ℝ) := by
      have hle := Nat.le_ceil (2 * (|a 0| + 1) / δ)
      have hcast : (h : ℝ) = (Nat.ceil (2 * (|a 0| + 1) / δ) : ℝ) + 1 := by simp [hh_def]
      linarith
    have h1 := (div_lt_iff₀ hδ).mp hh_gt
    have h2 := ha_ind h
    have habs : -|a 0| ≤ a 0 := neg_abs_le (a 0)
    linarith
  have hE_gt_one : 1 < subtreeExpectedWt sys L R kN (treeFamily sys L R kN hL hR hkN h) := by
    have hE_pos := subtreeExpectedWt_pos sys L R kN hL hR hkN h
    have hn_pos : (0 : ℝ) < (nCopy sys L R kN h : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (multAt_pos L R kN hL hR hkN h) sys.hZ_pos)
    have hlog_pos : 0 < Real.log (subtreeExpectedWt sys L R kN (treeFamily sys L R kN hL hR hkN h)) := by
      have hmul := mul_pos ha_h_pos hn_pos
      dsimp only [a] at hmul
      rwa [div_mul_cancel₀ _ hn_pos.ne'] at hmul
    rwa [Real.log_pos_iff hE_pos.le] at hlog_pos
  -- Apply `expected_weight_root` and average over `RootSched h` to extract a concrete schedule `sc` with `pwWeight > 1`!
  rcases expected_weight_root sys L R kN hL hR hkN h with ⟨rootCode, hPC, hAvg⟩
  have hAvg_gt : 1 < ∑ sc : RootSched sys L R kN h, rootProb sys L R kN sc * pwWeight sys.t (rootCode sc) := by
    rw [hAvg]
    exact one_lt_pow₀ hE_gt_one (Nat.mul_pos hL hR).ne'
  have hex_sc : ∃ sc : RootSched sys L R kN h, 1 < pwWeight sys.t (rootCode sc) := by
    by_contra hall
    push Not at hall
    have hle : (∑ sc : RootSched sys L R kN h, rootProb sys L R kN sc * pwWeight sys.t (rootCode sc)) ≤
        ∑ sc : RootSched sys L R kN h, rootProb sys L R kN sc :=
      Finset.sum_le_sum fun sc _ => by
        have h1 := mul_le_mul_of_nonneg_left (hall sc) (rootProb_nonneg sys L R kN sc)
        simpa using h1
    rw [sum_rootProb sys L R kN h] at hle
    linarith
  rcases hex_sc with ⟨sc, hW_gt⟩
  -- Reindex `RootCoord h` to `Fin N` (`N > 0`) and invoke `exists_indepSet_of_partialCode`!
  let N := Fintype.card (RootCoord sys L R kN h)
  have hN_pos : 0 < N := by
    have hm_pos : 0 < mStep sys L R kN h := mStep_pos sys L R kN hL hR hkN h
    have hne : Nonempty (RootCoord sys L R kN h) :=
      ⟨Sum.inl ⟨⟨0, by omega⟩, (⟨0, by omega⟩, (⟨0, by omega⟩, ⟨0, by omega⟩))⟩⟩
    exact Fintype.card_pos
  let e : RootCoord sys L R kN h ≃ Fin N := Fintype.equivFin (RootCoord sys L R kN h)
  rcases isPartialCode_reindex e (hPC sc) with ⟨hPC_fin, hWt_fin⟩
  have hW_fin : 1 < pwWeight sys.t ((rootCode sc).image (reindexPW e)) := by
    rw [hWt_fin sys.t]; exact hW_gt
  exact exists_indepSet_of_partialCode hN_pos sys.ht hPC_fin hW_fin

/-- **Unconditional Shannon Capacity Lower Bound from any `CertifiedBilateralSystem`**:
    `sys.t < shannonCapacityC7`! -/
theorem certifiedBilateral_lt_shannonCapacity (sys : CertifiedBilateralSystem) :
    sys.t < shannonCapacityC7 := by
  rcases certifiedBilateral_exists_indepSet sys with ⟨d, hd, S, hS, hineq⟩
  have hle_max : (S.card : ℝ) ≤ (maxIndepSet d : ℝ) := by
    exact_mod_cast card_le_maxIndepSet hS
  have ht_lt_max : sys.t ^ d < (maxIndepSet d : ℝ) := lt_of_lt_of_le hineq hle_max
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have ht_nn : 0 ≤ sys.t := le_trans zero_le_one sys.ht
  have hroot : sys.t < (maxIndepSet d : ℝ) ^ ((d : ℝ)⁻¹) := by
    have h1 := Real.rpow_lt_rpow (pow_nonneg ht_nn d) ht_lt_max (inv_pos.mpr hd_pos)
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht_nn,
        mul_inv_cancel₀ hd_pos.ne', Real.rpow_one] at h1
    exact h1
  have hle_sup : (maxIndepSet d : ℝ) ^ ((d : ℝ)⁻¹) ≤ shannonCapacityC7 :=
    le_ciSup shannonCapacityC7_bddAbove ⟨d, hd⟩
  exact lt_of_lt_of_le hroot hle_sup

end BilateralMain
end C9aShannon
