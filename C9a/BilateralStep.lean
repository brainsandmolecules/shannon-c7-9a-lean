module

public import C9a.BilateralCount

@[expose] public section

namespace C9aShannon

open scoped Nat

/-!
# Sequential Rank Reservation & Exact Matching Step (`C9a/BilateralStep.lean`)

Implements the exact non-dependent sequential rank reservation mechanism (`runSeqRes`)
for a matching step of `R` children (or `F` children at the root), proves exact consumed
rank counts, exact uniform matching permutation probability (`step_matching_prob`) via
`card_matching_perms`, and the exact collapsed single-batch weight lower bound
(`batch_step_weight_bound`) via `factorial_collapse_identity`, `multinomial_bounds`,
and `choose_add_le_exp_pow`.
-/

/-! ## 0. Polymorphic Helpers (O(1) Elaboration on Abstract Types) -/

private lemma sum_sig_poly {P : Type*} [Fintype P]
    (f : Option ((P × Bool) × Option (P × Bool)) → ℕ) :
    (∑ σ : Option ((P × Bool) × Option (P × Bool)), f σ) =
    f none + ∑ s : P × Bool, (f (some (s, none)) + ∑ t : P × Bool, f (some (s, some t))) := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_option]

private lemma multinomial_univ_eq_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (f : ι → ℕ) (hsupp : ∀ i, i ∉ s → f i = 0) :
    Nat.multinomial Finset.univ f = Nat.multinomial s f := by
  have hspec1 := Nat.multinomial_spec Finset.univ f
  have hspec2 := Nat.multinomial_spec s f
  have hsum_eq : ∑ i : ι, f i = ∑ i ∈ s, f i := by
    symm; exact Finset.sum_subset (Finset.subset_univ _) fun i _ hni => hsupp i hni
  have hprod_eq : ∏ i : ι, (f i)! = ∏ i ∈ s, (f i)! := by
    symm; exact Finset.prod_subset (Finset.subset_univ _) fun i _ hni => by rw [hsupp i hni]; rfl
  rw [hsum_eq, hprod_eq] at hspec1
  have hpos_p : 0 < ∏ i ∈ s, (f i)! := Finset.prod_pos fun _ _ => Nat.factorial_pos _
  exact Nat.eq_of_mul_eq_mul_left hpos_p (hspec1.trans hspec2.symm)

private lemma prod_le_prod_nn {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) (hfg : ∀ a ∈ s, f a ≤ g a) :
    ∏ a ∈ s, f a ≤ ∏ a ∈ s, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have hft : ∀ x ∈ t, 0 ≤ f x := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hfgt : ∀ x ∈ t, f x ≤ g x := fun x hx => hfg x (Finset.mem_insert_of_mem hx)
    exact mul_le_mul hfga (ih hft hfgt) (Finset.prod_nonneg hft) (le_trans hfa hfga)

private lemma hcoll_active_poly {P : Type*} [Fintype P] [DecidableEq P]
    (active : Finset (Option ((P × Bool) × Option (P × Bool))))
    (N : Option ((P × Bool) × Option (P × Bool)) → ℕ)
    (hsupp : ∀ σ, σ ∉ active → N σ = 0)
    (a : P × Bool → ℕ) (p0 : Option P → ℕ) (ps : P × Bool → Option P → ℕ)
    (gS gP : P → Option (P × Bool) → ℕ)
    (ha : ∀ s, a s = N (some (s, none)) + ∑ t, N (some (s, some t)))
    (hp0 : p0 none = N none ∧ ∀ k, p0 (some k) = a (k, false) + a (k, true))
    (hps : ∀ s, ps s none = N (some (s, none)) ∧
      ∀ k, ps s (some k) = N (some (s, some (k, false))) + N (some (s, some (k, true))))
    (hgS : ∀ k, gS k none = p0 (some k) ∧ ∀ s, gS k (some s) = ps s (some k))
    (hgP : ∀ k, gP k none = a (k, false) ∧ ∀ s, gP k (some s) = N (some (s, some (k, false)))) :
    Nat.multinomial Finset.univ p0 *
    (∏ s : P × Bool, Nat.multinomial Finset.univ (ps s)) *
    (∏ k : P, ∏ g : Option (P × Bool), Nat.choose (gS k g) (gP k g)) =
    Nat.multinomial active N := by
  have h1 := factorial_collapse_identity N
  set a0 : P × Bool → ℕ := fun s => N (some (s, none)) + ∑ t, N (some (s, some t))
  set p0' : Option P → ℕ := fun | none => N none | some k => a0 (k, false) + a0 (k, true)
  set ps' : P × Bool → Option P → ℕ := fun s => fun
    | none => N (some (s, none))
    | some k => N (some (s, some (k, false))) + N (some (s, some (k, true)))
  have ha_eq : a0 = a := funext fun s => (ha s).symm
  have hp0_eq : p0' = p0 := by
    funext ok; cases ok with
    | none => exact hp0.1.symm
    | some k => dsimp only [p0']; rw [ha_eq, hp0.2 k]
  have hps_eq : ps' = ps := by
    funext s ok; cases ok with
    | none => exact (hps s).1.symm
    | some k => exact ((hps s).2 k).symm
  have hgrp : (∏ k : P, ∏ g : Option (P × Bool), Nat.choose (gS k g) (gP k g)) =
      (∏ k : P, Nat.choose (p0 (some k)) (a (k, false))) *
      (∏ s : P × Bool, ∏ k : P, Nat.choose (ps s (some k)) (N (some (s, some (k, false))))) := by
    simp_rw [Fintype.prod_option, Finset.prod_mul_distrib]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_congr rfl fun k _ => by rw [(hgS k).1, (hgP k).1]
    · rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun k _ => by
        rw [(hgS k).2 s, (hgP k).2 s]
  rw [hgrp, ← mul_assoc, ← multinomial_univ_eq_subset active N hsupp]
  change ((Nat.multinomial Finset.univ p0' * ∏ s, Nat.multinomial Finset.univ (ps' s)) *
          ∏ k, (p0' (some k)).choose (a0 (k, false))) *
        ∏ s, ∏ k, (ps' s (some k)).choose (N (some (s, some (k, false)))) =
      Nat.multinomial Finset.univ N at h1
  rwa [ha_eq, hp0_eq, hps_eq] at h1

namespace BilateralSystem

variable (sys : BilateralSystem)

/-! ## 1. Canonical Signature & Group Counts from `Nsig σ := C_sig σ * sigV σ` -/

/-- Exact integer signature multiplicity `Nsig σ = C_sig σ * V_σ` (0 outside `activeSigs`). -/
def Nsig (σ : Sig18) : ℕ := sys.C_sig σ * sys.sigV σ

/-- Number of signatures starting with type `s : Typ`. -/
def aTyp (s : Typ) : ℕ :=
  sys.Nsig (some (s, none)) + ∑ t : Typ, sys.Nsig (some (s, some t))

/-- Group-0 (`first mark`) pool counts (`none` = empty signature, `some k` = pool `k`). -/
def p0Pool : Option Pool → ℕ
  | none => sys.Nsig none
  | some k => sys.aTyp (k, false) + sys.aTyp (k, true)

/-- Group-`s` (`second mark` after first type `s`) pool counts. -/
def psPool (s : Typ) : Option Pool → ℕ
  | none => sys.Nsig (some (s, none))
  | some k => sys.Nsig (some (s, some (k, false))) + sys.Nsig (some (s, some (k, true)))

/-- Active place count in pool `k` belonging to group `g : Option Typ`. -/
def grpSize (k : Pool) : Option Typ → ℕ
  | none => sys.p0Pool (some k)
  | some s => sys.psPool s (some k)

/-- Target role-P (`false`) count in pool `k` belonging to group `g : Option Typ`. -/
def grpP (k : Pool) : Option Typ → ℕ
  | none => sys.aTyp (k, false)
  | some s => sys.Nsig (some (s, some (k, false)))

/-- Target role-Q (`true`) count in pool `k` belonging to group `g : Option Typ`. -/
def grpQ (k : Pool) : Option Typ → ℕ
  | none => sys.aTyp (k, true)
  | some s => sys.Nsig (some (s, some (k, true)))

lemma grpSize_eq_add (k : Pool) (g : Option Typ) :
    sys.grpSize k g = sys.grpP k g + sys.grpQ k g := by
  cases g <;> rfl

lemma grpP_le_grpSize (k : Pool) (g : Option Typ) : sys.grpP k g ≤ sys.grpSize k g := by
  rw [sys.grpSize_eq_add]; omega

lemma sum_Nsig_eq_Z : ∑ σ : Sig18, sys.Nsig σ = sys.Z := by
  rw [sys.hZ_eq]
  symm
  refine Finset.sum_subset (Finset.subset_univ sys.activeSigs) fun σ _ hni => ?_
  change sys.C_sig σ * sys.sigV σ = 0
  rw [sys.hC_zero σ hni, zero_mul]

lemma sum_p0Pool_eq_Z : ∑ ok : Option Pool, sys.p0Pool ok = sys.Z := by
  rw [← sys.sum_Nsig_eq_Z, sum_sig_poly sys.Nsig, Fintype.sum_option]
  dsimp only [p0Pool, aTyp]
  apply congrArg (sys.Nsig none + ·)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_bool, add_comm]

lemma sum_psPool_eq_aTyp (s : Typ) : ∑ ok : Option Pool, sys.psPool s ok = sys.aTyp s := by
  rw [Fintype.sum_option]
  dsimp only [psPool, aTyp]
  apply congrArg (sys.Nsig (some (s, none)) + ·)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_bool, add_comm]

lemma sum_aTyp_le_Z : ∑ s : Typ, sys.aTyp s ≤ sys.Z := by
  rw [← sys.sum_p0Pool_eq_Z, Fintype.sum_option]
  dsimp only [p0Pool]
  rw [Fintype.sum_prod_type]
  have heq : (∑ k : Pool, ∑ a : Role, sys.aTyp (k, a)) =
      ∑ k : Pool, (sys.aTyp (k, false) + sys.aTyp (k, true)) :=
    Finset.sum_congr rfl fun k _ => by rw [Fintype.sum_bool, add_comm]
  rw [heq]
  omega

private lemma sum_grp_role_eq_B (k : Pool) (r : Role) :
    sys.aTyp (k, r) + ∑ s : Typ, sys.Nsig (some (s, some (k, r))) = sys.B (k, r) := by
  rw [sys.hB_eq (k, r)]
  have hsub : (∑ σ ∈ sys.activeSigs, sys.C_sig σ * (∑ z : sys.Alt σ, sys.N_alt σ z) * sigMult σ (k, r)) =
      ∑ σ : Sig18, sys.Nsig σ * sigMult σ (k, r) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hni => ?_
    change (sys.C_sig σ * sys.sigV σ) * sigMult σ (k, r) = 0
    rw [sys.hC_zero σ hni, zero_mul, zero_mul]
  rw [hsub, sum_sig_poly (fun σ => sys.Nsig σ * sigMult σ (k, r))]
  have hnone : sys.Nsig none * sigMult none (k, r) = 0 := by simp [sigMult, sigToList]
  rw [hnone, zero_add]
  have hinner : ∀ s : Typ,
      sys.Nsig (some (s, none)) * sigMult (some (s, none)) (k, r) +
      (∑ t : Typ, sys.Nsig (some (s, some t)) * sigMult (some (s, some t)) (k, r)) =
      (if s = (k, r) then sys.aTyp s else 0) + sys.Nsig (some (s, some (k, r))) := by
    intro s
    have h1 : sigMult (some (s, none)) (k, r) = if s = (k, r) then 1 else 0 := by
      unfold sigMult sigToList
      by_cases h : s = (k, r) <;> simp [h]
    have h2 : ∀ t : Typ, sigMult (some (s, some t)) (k, r) =
        (if s = (k, r) then 1 else 0) + (if t = (k, r) then 1 else 0) := by
      intro t
      unfold sigMult sigToList
      by_cases hs : s = (k, r) <;> by_cases ht : t = (k, r) <;> simp [hs, ht, eq_comm, add_comm]
    rw [h1]
    simp_rw [h2, mul_add, Finset.sum_add_distrib]
    have ht_sum : (∑ t : Typ, sys.Nsig (some (s, some t)) * (if t = (k, r) then 1 else 0)) =
        sys.Nsig (some (s, some (k, r))) := by
      rw [Finset.sum_eq_single (k, r)]
      · simp
      · intro t _ ht; simp [ht]
      · intro hni; exact absurd (Finset.mem_univ _) hni
    rw [ht_sum, ← add_assoc]
    apply congrArg (· + sys.Nsig (some (s, some (k, r))))
    by_cases hs : s = (k, r)
    · subst hs; simp [aTyp]
    · simp [hs]
  simp_rw [hinner, Finset.sum_add_distrib]
  apply congrArg (· + ∑ s : Typ, sys.Nsig (some (s, some (k, r))))
  symm
  rw [Finset.sum_eq_single (k, r)]
  · simp
  · intro s _ hs; simp [hs]
  · intro hni; exact absurd (Finset.mem_univ _) hni

lemma sum_grpP_eq_B (k : Pool) : ∑ g : Option Typ, sys.grpP k g = sys.B (k, false) := by
  rw [Fintype.sum_option]
  exact sys.sum_grp_role_eq_B k false

lemma sum_grpQ_eq_B (k : Pool) : ∑ g : Option Typ, sys.grpQ k g = sys.B (k, true) := by
  rw [Fintype.sum_option]
  exact sys.sum_grp_role_eq_B k true

lemma sum_grpSize_eq_B_pool (k : Pool) : ∑ g : Option Typ, sys.grpSize k g = sys.B_pool k := by
  simp_rw [sys.grpSize_eq_add, Finset.sum_add_distrib, sys.sum_grpP_eq_B, sys.sum_grpQ_eq_B]
  rfl

lemma B_pool_le_two_Z (k : Pool) : sys.B_pool k ≤ 2 * sys.Z := by
  have hlen : ∀ σ : Sig18, sigMult σ (k, false) + sigMult σ (k, true) ≤ 2 := by
    intro σ
    cases σ with
    | none => simp [sigMult, sigToList]
    | some p =>
      rcases p with ⟨s1, opt2⟩
      cases opt2 with
      | none =>
        unfold sigMult sigToList
        by_cases h1 : s1 = (k, false) <;> by_cases h2 : s1 = (k, true) <;> simp [h1, h2]
      | some s2 =>
        unfold sigMult sigToList
        have hsum1 : List.count (k, false) [s1, s2] ≤ 2 := by
          have := List.count_le_length (a := (k, false)) (l := [s1, s2]); simpa using this
        have hsum2 : List.count (k, true) [s1, s2] ≤ 2 := by
          have := List.count_le_length (a := (k, true)) (l := [s1, s2]); simpa using this
        -- Actually (k, false) ≠ (k, true), so at most 1 per element!
        have hne : (k, false) ≠ (k, true) := by simp
        simp only [List.count_cons, List.count_nil, beq_iff_eq]
        by_cases ha : s1 = (k, false) <;> by_cases hb : s1 = (k, true) <;>
        by_cases hc : s2 = (k, false) <;> by_cases hd : s2 = (k, true) <;>
        simp_all
  calc sys.B_pool k
      = sys.B (k, false) + sys.B (k, true) := rfl
    _ = ∑ σ ∈ sys.activeSigs,
          sys.C_sig σ * (∑ z : sys.Alt σ, sys.N_alt σ z) *
            (sigMult σ (k, false) + sigMult σ (k, true)) := by
        rw [sys.hB_eq, sys.hB_eq, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ _ => by ring
    _ ≤ ∑ σ ∈ sys.activeSigs,
          sys.C_sig σ * (∑ z : sys.Alt σ, sys.N_alt σ z) * 2 :=
        Finset.sum_le_sum fun σ _ => Nat.mul_le_mul_left _ (hlen σ)
    _ = 2 * sys.Z := by rw [← Finset.sum_mul, ← sys.hZ_eq, mul_comm]

/-! ## 2. Sequential Rank Reservation Engine (`SeqRes`) -/

/-- Canonical enumeration of `Fin n × ParSlot ≃ Fin (3456 * n)`. -/
noncomputable def slotEquiv (n : ℕ) : (Fin n × ParSlot) ≃ Fin (3456 * n) :=
  (Equiv.prodComm (Fin n) ParSlot).trans
    ((Equiv.prodCongr (Fintype.equivFinOfCardEq card_parSlot) (Equiv.refl (Fin n))).trans
      finProdFinEquiv)

/-- Sequential rank reservation state after processing `j` children (`0 ≤ j ≤ R`) in pool `k`,
    where each child consumes exactly `cPerChild` ranks out of `Tot = R * cPerChild + mStep`. -/
structure SeqState (α : Type*) (Tot : ℕ) where
  avail : List (Fin Tot)
  val : Fin Tot → Option α
  avail_nodup : avail.Nodup
  avail_iff : ∀ rk : Fin Tot, rk ∈ avail ↔ val rk = none

/-- Reserved rank map from `Fin mStep` into `Fin Tot` (first `mStep` entries of `st.avail`). -/
def SeqState.res {α : Type*} {Tot mStep : ℕ}
    (st : SeqState α Tot) (hge : mStep ≤ st.avail.length) (i : Fin mStep) : Fin Tot :=
  st.avail.get ⟨i.val, lt_of_lt_of_le i.isLt hge⟩

lemma SeqState.res_injective {α : Type*} {Tot mStep : ℕ}
    (st : SeqState α Tot) (hge : mStep ≤ st.avail.length) :
    Function.Injective (st.res hge) := fun i j hEq => by
  have hnd := List.nodup_iff_injective_get.mp st.avail_nodup
  exact Fin.ext (congrArg (fun x : Fin st.avail.length => x.val) (hnd hEq))

lemma SeqState.res_mem_avail {α : Type*} {Tot mStep : ℕ}
    (st : SeqState α Tot) (hge : mStep ≤ st.avail.length) (i : Fin mStep) :
    st.res hge i ∈ st.avail :=
  List.get_mem st.avail ⟨i.val, lt_of_lt_of_le i.isLt hge⟩

/-- Advance sequential reservation by one child whose output on its `mStep` reserved slots
    is `out : Fin mStep → Option α` (consuming `cPerChild` slots). -/
def stepSeqState {α : Type*} {Tot mStep : ℕ}
    (st : SeqState α Tot) (hge : mStep ≤ st.avail.length)
    (out : Fin mStep → Option α) : SeqState α Tot :=
  let findIdx (rk : Fin Tot) : Option (Fin mStep) :=
    (List.finRange mStep).find? fun i => decide (st.res hge i = rk)
  let newVal (rk : Fin Tot) : Option α :=
    match findIdx rk with
    | some i =>
      match out i with
      | some a => some a
      | none => st.val rk
    | none => st.val rk
  let newAvail : List (Fin Tot) := st.avail.filter fun rk => (newVal rk).isNone
  { avail := newAvail
    val := newVal
    avail_nodup := st.avail_nodup.filter _
    avail_iff := by
      intro rk
      simp only [newAvail, List.mem_filter, Option.isNone_iff_eq_none]
      constructor
      · intro h; exact h.2
      · intro hnv
        refine ⟨?_, hnv⟩
        rw [st.avail_iff]
        dsimp only [newVal] at hnv
        cases hf : findIdx rk with
        | none => simpa [hf] using hnv
        | some i =>
          cases ho : out i with
          | none => simpa [hf, ho] using hnv
          | some a => simp [hf, ho] at hnv }

lemma stepSeqState_res_val {α : Type*} {Tot mStep : ℕ}
    (st : SeqState α Tot) (hge : mStep ≤ st.avail.length)
    (out : Fin mStep → Option α) (i : Fin mStep) (a : α) (ho : out i = some a) :
    (stepSeqState st hge out).val (st.res hge i) = some a := by
  dsimp only [stepSeqState]
  have hfind : (List.finRange mStep).find?
      (fun j => decide (st.res hge j = st.res hge i)) = some i := by
    cases hf : (List.finRange mStep).find?
        (fun j => decide (st.res hge j = st.res hge i)) with
    | none =>
      exfalso
      have := List.find?_eq_none.mp hf i (List.mem_finRange i)
      simp at this
    | some j =>
      have hpred := List.find?_some hf
      simp only [decide_eq_true_eq] at hpred
      rw [st.res_injective hge hpred]
  rw [hfind]
  simp [ho]

lemma stepSeqState_old_val {α : Type*} {Tot mStep : ℕ}
    (st : SeqState α Tot) (hge : mStep ≤ st.avail.length)
    (out : Fin mStep → Option α) (rk : Fin Tot) (a : α) (hv : st.val rk = some a) :
    (stepSeqState st hge out).val rk = some a := by
  have hnotmem : rk ∉ st.avail := by
    rw [st.avail_iff, hv]; simp
  dsimp only [stepSeqState]
  cases hf : (List.finRange mStep).find?
      (fun j => decide (st.res hge j = rk)) with
  | none => exact hv
  | some j =>
    exfalso
    have hpred := List.find?_some hf
    simp only [decide_eq_true_eq] at hpred
    exact hnotmem (hpred ▸ st.res_mem_avail hge j)

lemma stepSeqState_val_eq_or_old {α : Type*} {Tot mStep : ℕ}
    (st : SeqState α Tot) (hge : mStep ≤ st.avail.length)
    (out : Fin mStep → Option α) (rk : Fin Tot) :
    (stepSeqState st hge out).val rk = st.val rk ∨
    ∃ i : Fin mStep, st.res hge i = rk ∧
      st.val rk = none ∧ ∃ a : α, out i = some a ∧ (stepSeqState st hge out).val rk = some a := by
  dsimp only [stepSeqState]
  cases hf : (List.finRange mStep).find?
      (fun j => decide (st.res hge j = rk)) with
  | none => exact Or.inl rfl
  | some j =>
    cases ho : out j with
    | none => exact Or.inl (by simp [ho])
    | some a =>
      right
      have hpred := List.find?_some hf
      simp only [decide_eq_true_eq] at hpred
      have hmem : rk ∈ st.avail := hpred ▸ st.res_mem_avail hge j
      exact ⟨j, hpred, (st.avail_iff rk).mp hmem, a, ho, by simp [ho]⟩

/-- Exact cardinality update for any Bool predicate `P : α → Bool` under `stepSeqState`! -/
lemma stepSeqState_count {α : Type*} {Tot mStep : ℕ}
    (st : SeqState α Tot) (hge : mStep ≤ st.avail.length)
    (out : Fin mStep → Option α) (P : α → Bool) :
    (Finset.univ.filter fun rk : Fin Tot =>
      (match (stepSeqState st hge out).val rk with | some a => P a | none => false) = true).card =
    (Finset.univ.filter fun rk : Fin Tot =>
      (match st.val rk with | some a => P a | none => false) = true).card +
    (Finset.univ.filter fun i : Fin mStep =>
      (match out i with | some a => P a | none => false) = true).card := by
  let S_old := Finset.univ.filter fun rk : Fin Tot =>
    (match st.val rk with | some a => P a | none => false) = true
  let S_new := Finset.univ.filter fun i : Fin mStep =>
    (match out i with | some a => P a | none => false) = true
  have hdisj : Disjoint S_old (S_new.image (st.res hge)) := by
    rw [Finset.disjoint_left]
    intro rk h1 h2
    rcases Finset.mem_image.mp h2 with ⟨i, _, rfl⟩
    have hnone : st.val (st.res hge i) = none := (st.avail_iff _).mp (st.res_mem_avail hge i)
    have hm := (Finset.mem_filter.mp h1).2
    rw [hnone] at hm
    simp at hm
  have hunion : (Finset.univ.filter fun rk : Fin Tot =>
      (match (stepSeqState st hge out).val rk with | some a => P a | none => false) = true) =
      S_old ∪ S_new.image (st.res hge) := by
    ext rk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image, S_old, S_new]
    constructor
    · intro h
      rcases stepSeqState_val_eq_or_old st hge out rk with heq | ⟨i, hri, _, a, ho, hnv⟩
      · left; rwa [← heq]
      · right; refine ⟨i, ?_, hri⟩
        rw [hnv] at h; rw [ho]; exact h
    · rintro (hold | ⟨i, hi, rfl⟩)
      · cases hv : st.val rk with
        | none => rw [hv] at hold; simp at hold
        | some a =>
          rw [hv] at hold
          rw [stepSeqState_old_val st hge out rk a hv]
          exact hold
      · cases ho : out i with
        | none => rw [ho] at hi; simp at hi
        | some a =>
          rw [ho] at hi
          rw [stepSeqState_res_val st hge out i a ho]
          exact hi
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (st.res_injective hge)]

/-- Exact sum update for `f : α → ℕ` under `stepSeqState` (used for `specCount` conservation!). -/
lemma stepSeqState_sum {α : Type*} {Tot mStep : ℕ}
    (st : SeqState α Tot) (hge : mStep ≤ st.avail.length)
    (out : Fin mStep → Option α) (f : α → ℕ) :
    (∑ rk : Fin Tot, match (stepSeqState st hge out).val rk with | some a => f a | none => 0) =
    (∑ rk : Fin Tot, match st.val rk with | some a => f a | none => 0) +
    (∑ i : Fin mStep, match out i with | some a => f a | none => 0) := by
  let gNew : Fin Tot → ℕ := fun rk =>
    match (stepSeqState st hge out).val rk with | some a => f a | none => 0
  let gOld : Fin Tot → ℕ := fun rk =>
    match st.val rk with | some a => f a | none => 0
  have hsplit : ∑ rk : Fin Tot, gNew rk =
      (∑ rk ∈ Finset.univ.filter (fun rk => rk ∉ Finset.univ.image (st.res hge)), gNew rk) +
      (∑ rk ∈ Finset.univ.image (st.res hge), gNew rk) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun rk => rk ∉ Finset.univ.image (st.res hge)) gNew]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext rk; simp
  have hsplit_old : ∑ rk : Fin Tot, gOld rk =
      (∑ rk ∈ Finset.univ.filter (fun rk => rk ∉ Finset.univ.image (st.res hge)), gOld rk) +
      (∑ rk ∈ Finset.univ.image (st.res hge), gOld rk) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun rk => rk ∉ Finset.univ.image (st.res hge)) gOld]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext rk; simp
  have hout : ∀ rk ∈ Finset.univ.filter (fun rk => rk ∉ Finset.univ.image (st.res hge)), gNew rk = gOld rk := by
    intro rk hrk
    have hni := (Finset.mem_filter.mp hrk).2
    dsimp only [gNew, gOld]
    rcases stepSeqState_val_eq_or_old st hge out rk with heq | ⟨i, hri, _, _, _, _⟩
    · rw [heq]
    · exfalso; exact hni (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hri⟩)
  have hold_img : ∑ rk ∈ Finset.univ.image (st.res hge), gOld rk = 0 := by
    apply Finset.sum_eq_zero
    intro rk hrk
    rcases Finset.mem_image.mp hrk with ⟨i, _, rfl⟩
    dsimp only [gOld]
    rw [(st.avail_iff _).mp (st.res_mem_avail hge i)]
  have hnew_img : ∑ rk ∈ Finset.univ.image (st.res hge), gNew rk =
      ∑ i : Fin mStep, match out i with | some a => f a | none => 0 := by
    rw [Finset.sum_image (fun x _ y _ h => st.res_injective hge h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [gNew]
    cases ho : out i with
    | some a => rw [stepSeqState_res_val st hge out i a ho]
    | none =>
      rcases stepSeqState_val_eq_or_old st hge out (st.res hge i) with heq | ⟨j, hrj, _, a, hoj, _⟩
      · rw [heq, (st.avail_iff _).mp (st.res_mem_avail hge i)]
      · have hij : j = i := st.res_injective hge hrj
        subst hij; rw [ho] at hoj; cases hoj
  change ∑ rk : Fin Tot, gNew rk = (∑ rk : Fin Tot, gOld rk) + _
  rw [hsplit, hsplit_old, hold_img, add_zero, hnew_img, Finset.sum_congr rfl hout]

lemma stepSeqState_avail_len {α : Type*} {Tot mStep : ℕ}
    (st : SeqState α Tot) (hge : mStep ≤ st.avail.length)
    (out : Fin mStep → Option α) :
    (stepSeqState st hge out).avail.length +
      (Finset.univ.filter fun i : Fin mStep => (out i).isSome).card = st.avail.length := by
  classical
  have h1 := stepSeqState_count st hge out (fun _ => true)
  have hcard : ∀ (s : SeqState α Tot),
      s.avail.length + (Finset.univ.filter fun rk : Fin Tot => (s.val rk).isSome).card = Tot := by
    intro s
    have hmem_len : s.avail.length = (Finset.univ.filter fun rk : Fin Tot => s.val rk = none).card := by
      rw [← List.toFinset_card_of_nodup s.avail_nodup]
      congr 1; ext rk; simp [s.avail_iff]
    have hfilt_eq : (Finset.univ.filter fun rk : Fin Tot => (s.val rk).isSome) =
        (Finset.univ.filter fun rk : Fin Tot => ¬ (s.val rk = none)) := by
      ext rk; simp [Option.isSome_iff_ne_none]
    rw [hmem_len, hfilt_eq]
    have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin Tot)))
      (p := fun rk : Fin Tot => s.val rk = none)
    simpa only [Finset.card_univ, Fintype.card_fin] using hcomp
  have heq_t : ∀ (v : Option α), (match v with | some _ => true | none => false) = v.isSome := by
    intro v; cases v <;> rfl
  have hcard1 := hcard st
  have hcard2 := hcard (stepSeqState st hge out)
  simp_rw [heq_t] at h1
  omega

/-- Initial empty sequential state (`avail = List.finRange Tot`, `val = none`). -/
def initSeqState (α : Type*) (Tot : ℕ) : SeqState α Tot where
  avail := List.finRange Tot
  val := fun _ => none
  avail_nodup := List.nodup_finRange Tot
  avail_iff := fun rk => by simp [List.mem_finRange]

/-- Run `j` steps (`0 ≤ j ≤ R`) of sequential reservation given outputs `outs : Fin R → Fin mStep → Option α`
    where each child consumes exactly `cPerChild` slots out of `Tot = R * cPerChild + mStep`. -/
def runSeqState {α : Type*} {R cPerChild mStep : ℕ}
    (outs : Fin R → Fin mStep → Option α)
    (hcnt : ∀ r : Fin R, (Finset.univ.filter fun i : Fin mStep => (outs r i).isSome).card = cPerChild) :
    ∀ j : ℕ, j ≤ R →
      {st : SeqState α (R * cPerChild + mStep) // st.avail.length = (R - j) * cPerChild + mStep}
  | 0, _ => ⟨initSeqState α (R * cPerChild + mStep), by simp [initSeqState]⟩
  | j + 1, hj =>
    let prev := runSeqState outs hcnt j (Nat.le_of_succ_le hj)
    have hge : mStep ≤ prev.1.avail.length := by rw [prev.2]; omega
    ⟨stepSeqState prev.1 hge (outs ⟨j, hj⟩), by
      have hlen := stepSeqState_avail_len prev.1 hge (outs ⟨j, hj⟩)
      rw [hcnt ⟨j, hj⟩, prev.2] at hlen
      have hsub : (R - j) * cPerChild = (R - (j + 1)) * cPerChild + cPerChild := by
        have h1 : R - j = (R - (j + 1)) + 1 := by omega
        rw [h1, Nat.add_mul, one_mul]
      omega⟩

lemma runSeqState_count {α : Type*} {R cPerChild mStep : ℕ}
    (outs : Fin R → Fin mStep → Option α)
    (hcnt : ∀ r : Fin R, (Finset.univ.filter fun i : Fin mStep => (outs r i).isSome).card = cPerChild)
    (P : α → Bool) (j : ℕ) (hj : j ≤ R) :
    (Finset.univ.filter fun rk : Fin (R * cPerChild + mStep) =>
      (match (runSeqState outs hcnt j hj).1.val rk with | some a => P a | none => false) = true).card =
    ∑ r : Fin j,
      (Finset.univ.filter fun i : Fin mStep =>
        (match outs ⟨r.val, lt_of_lt_of_le r.isLt hj⟩ i with | some a => P a | none => false) = true).card := by
  induction j with
  | zero => simp [runSeqState, initSeqState]
  | succ j ih =>
    have hstep : (runSeqState outs hcnt (j + 1) hj).1 =
        stepSeqState (runSeqState outs hcnt j (Nat.le_of_succ_le hj)).1
          (by rw [(runSeqState outs hcnt j (Nat.le_of_succ_le hj)).2]; omega)
          (outs ⟨j, hj⟩) := rfl
    rw [hstep, stepSeqState_count, ih (Nat.le_of_succ_le hj), Fin.sum_univ_castSucc]
    rfl

lemma runSeqState_sum {α : Type*} {R cPerChild mStep : ℕ}
    (outs : Fin R → Fin mStep → Option α)
    (hcnt : ∀ r : Fin R, (Finset.univ.filter fun i : Fin mStep => (outs r i).isSome).card = cPerChild)
    (f : α → ℕ) (j : ℕ) (hj : j ≤ R) :
    (∑ rk : Fin (R * cPerChild + mStep),
      match (runSeqState outs hcnt j hj).1.val rk with | some a => f a | none => 0) =
    ∑ r : Fin j, ∑ i : Fin mStep,
      match outs ⟨r.val, lt_of_lt_of_le r.isLt hj⟩ i with | some a => f a | none => 0 := by
  induction j with
  | zero => simp [runSeqState, initSeqState]
  | succ j ih =>
    dsimp only [runSeqState]
    rw [stepSeqState_sum, ih (Nat.le_of_succ_le hj), Fin.sum_univ_castSucc]
    rfl

/-- Any word written by child `r` at slot `i` (`outs r i = some a`) persists unchanged in the
    final state `runSeqState outs hcnt R le_rfl` at child `r`'s reserved rank! -/
lemma runSeqState_preserves_val {α : Type*} {R cPerChild mStep : ℕ}
    (outs : Fin R → Fin mStep → Option α)
    (hcnt : ∀ r : Fin R, (Finset.univ.filter fun i : Fin mStep => (outs r i).isSome).card = cPerChild)
    (r : Fin R) (i : Fin mStep) (a : α) (ho : outs r i = some a) :
    let prev := runSeqState outs hcnt r.val (Nat.le_of_lt r.isLt)
    let rk := prev.1.res (by rw [prev.2]; omega) i
    (runSeqState outs hcnt R le_rfl).1.val rk = some a := by
  intro prev rk
  have hmono : ∀ j (hj : j ≤ R), r.val + 1 ≤ j →
      (runSeqState outs hcnt j hj).1.val rk = some a := by
    intro j
    induction j with
    | zero => intro _ h; omega
    | succ j ih =>
      intro hj hge
      by_cases heq : j = r.val
      · subst heq
        dsimp only [runSeqState]
        exact stepSeqState_res_val prev.1 _ (outs ⟨r.val, hj⟩) i a (by simpa using ho)
      · dsimp only [runSeqState]
        exact stepSeqState_old_val _ _ _ rk a (ih (Nat.le_of_succ_le hj) (by omega))
  exact hmono R le_rfl (by omega)

/-- Agreement of the first `r` children implies identical `runSeqState` at step `r`! -/
lemma runSeqState_congr {α : Type*} {R cPerChild mStep : ℕ}
    (outs₁ outs₂ : Fin R → Fin mStep → Option α)
    (hcnt₁ : ∀ r : Fin R, (Finset.univ.filter fun i : Fin mStep => (outs₁ r i).isSome).card = cPerChild)
    (hcnt₂ : ∀ r : Fin R, (Finset.univ.filter fun i : Fin mStep => (outs₂ r i).isSome).card = cPerChild)
    (j : ℕ) (hj : j ≤ R)
    (heq : ∀ r : Fin R, r.val < j → outs₁ r = outs₂ r) :
    (runSeqState outs₁ hcnt₁ j hj).1 = (runSeqState outs₂ hcnt₂ j hj).1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hprev := ih (Nat.le_of_succ_le hj) (fun r hr => heq r (by omega))
    have hcur := heq ⟨j, hj⟩ (Nat.lt_succ_self j)
    dsimp only [runSeqState]
    have aux : ∀ (s₁ s₂ : SeqState α (R * cPerChild + mStep))
        (h₁ : mStep ≤ s₁.avail.length) (h₂ : mStep ≤ s₂.avail.length)
        (o₁ o₂ : Fin mStep → Option α),
        s₁ = s₂ → o₁ = o₂ → stepSeqState s₁ h₁ o₁ = stepSeqState s₂ h₂ o₂ := by
      rintro s _ _ _ o _ rfl rfl; rfl
    exact aux _ _ _ _ _ _ hprev hcur

/-! ## 3. Exact Step Matching Permutation Probability (`step_matching_prob`) -/

/-- Canonical non-dependent domain type for pool-`k` step permutations:
    `active places (Σ g, Fin (mult * grpSize k g)) ⊕ spare places (Fin mStep)`. -/
abbrev PlaceIdx (sys : BilateralSystem) (mult mStep : ℕ) (k : Pool) :=
  (Σ g : Option Typ, Fin (mult * sys.grpSize k g)) ⊕ Fin mStep

/-- Step permutation type for pool `k` (`PlaceIdx ≃ Fin (mult * B_pool k + mStep)`). -/
abbrev StepPerm (sys : BilateralSystem) (mult mStep : ℕ) (k : Pool) :=
  sys.PlaceIdx mult mStep k ≃ Fin (mult * sys.B_pool k + mStep)

/-- Matching predicate for a pool-`k` permutation `π` against final rank labels `rankRole : Fin Tot → Option Role`:
    1. Every spare place maps to an unconsumed rank (`rankRole (π (Sum.inr s)) = none`), AND
    2. For every group `g : Option Typ`, the number of active places in group `g` mapped to
       role `P` (`false`) equals `mult * grpP k g`. -/
def stepPermMatches (mult mStep : ℕ) (k : Pool)
    (rankRole : Fin (mult * sys.B_pool k + mStep) → Option Role)
    (π : sys.StepPerm mult mStep k) : Prop :=
  (∀ s : Fin mStep, rankRole (π (Sum.inr s)) = none) ∧
  (∀ g : Option Typ,
    (Finset.univ.filter fun x : Fin (mult * sys.grpSize k g) =>
      rankRole (π (Sum.inl ⟨g, x⟩)) = some false).card = mult * sys.grpP k g)

open scoped Classical in
/-- **Exact Matching Permutation Count (`matching_count.tex` eq. (hyper))**:
    Whenever `rankRole` has exact counts `mult * B (k, false)` of `some false`,
    `mult * B (k, true)` of `some true`, and `mStep` of `none`:
    the number of matching permutations `π : StepPerm mult mStep k` is EXACTLY
    `(∏ g, Nat.choose (mult * grpSize k g) (mult * grpP k g)) * (bP! * bQ! * mStep!)`,
    and the total number of permutations is `(bP + bQ + mStep)!`! -/
theorem card_stepPermMatches (mult mStep : ℕ) (k : Pool)
    (rankRole : Fin (mult * sys.B_pool k + mStep) → Option Role)
    (hP : (Finset.univ.filter fun rk => rankRole rk = some false).card = mult * sys.B (k, false))
    (hQ : (Finset.univ.filter fun rk => rankRole rk = some true).card = mult * sys.B (k, true))
    (hN : (Finset.univ.filter fun rk => rankRole rk = none).card = mStep) :
    Fintype.card {π : sys.StepPerm mult mStep k // sys.stepPermMatches mult mStep k rankRole π} =
    (∏ g : Option Typ, Nat.choose (mult * sys.grpSize k g) (mult * sys.grpP k g)) *
      ((mult * sys.B (k, false))! * (mult * sys.B (k, true))! * mStep !) := by
  let Tot := mult * sys.B_pool k + mStep
  let bP := mult * sys.B (k, false)
  let bQ := mult * sys.B (k, true)
  -- Construct an explicit bijection `eRank : Fin Tot ≃ (Fin bP ⊕ Fin bQ) ⊕ Fin mStep`
  -- mapping `some false ↦ inl (inl _)`, `some true ↦ inl (inr _)`, `none ↦ inr _`!
  let eP : {rk : Fin Tot // rankRole rk = some false} ≃ Fin bP :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact hP)
  let eQ : {rk : Fin Tot // rankRole rk = some true} ≃ Fin bQ :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact hQ)
  let eN : {rk : Fin Tot // rankRole rk = none} ≃ Fin mStep :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact hN)
  let fwd : Fin Tot → (Fin bP ⊕ Fin bQ) ⊕ Fin mStep := fun rk =>
    match h : rankRole rk with
    | some false => Sum.inl (Sum.inl (eP ⟨rk, h⟩))
    | some true => Sum.inl (Sum.inr (eQ ⟨rk, h⟩))
    | none => Sum.inr (eN ⟨rk, h⟩)
  have hfwdP : ∀ rk (h : rankRole rk = some false), fwd rk = Sum.inl (Sum.inl (eP ⟨rk, h⟩)) := by
    intro rk h; dsimp only [fwd]; split
    · rfl
    · next heq => rw [h] at heq; cases heq
    · next heq => rw [h] at heq; cases heq
  have hfwdQ : ∀ rk (h : rankRole rk = some true), fwd rk = Sum.inl (Sum.inr (eQ ⟨rk, h⟩)) := by
    intro rk h; dsimp only [fwd]; split
    · next heq => rw [h] at heq; cases heq
    · rfl
    · next heq => rw [h] at heq; cases heq
  have hfwdN : ∀ rk (h : rankRole rk = none), fwd rk = Sum.inr (eN ⟨rk, h⟩) := by
    intro rk h; dsimp only [fwd]; split
    · next heq => rw [h] at heq; cases heq
    · next heq => rw [h] at heq; cases heq
    · rfl
  let eRank : Fin Tot ≃ (Fin bP ⊕ Fin bQ) ⊕ Fin mStep :=
    { toFun := fwd
      invFun := fun
        | Sum.inl (Sum.inl p) => (eP.symm p).1
        | Sum.inl (Sum.inr q) => (eQ.symm q).1
        | Sum.inr s => (eN.symm s).1
      left_inv := fun rk => by
        cases h : rankRole rk with
        | none => rw [hfwdN rk h]; simp
        | some b =>
          cases b with
          | false => rw [hfwdP rk h]; simp
          | true => rw [hfwdQ rk h]; simp
      right_inv := fun x => by
        rcases x with (p | q) | s
        · rw [hfwdP _ (eP.symm p).2]; simp
        · rw [hfwdQ _ (eQ.symm q).2]; simp
        · rw [hfwdN _ (eN.symm s).2]; simp }
  have heRank_right : ∀ rk : Fin Tot, (eRank rk).isRight ↔ rankRole rk = none := by
    intro rk
    cases h : rankRole rk with
    | none => rw [show eRank rk = fwd rk from rfl, hfwdN rk h]; simp
    | some b =>
      cases b with
      | false => rw [show eRank rk = fwd rk from rfl, hfwdP rk h]; simp
      | true => rw [show eRank rk = fwd rk from rfl, hfwdQ rk h]; simp
  have heRank_P : ∀ rk : Fin Tot, isInlInl (eRank rk) = true ↔ rankRole rk = some false := by
    intro rk
    cases h : rankRole rk with
    | none => rw [show eRank rk = fwd rk from rfl, hfwdN rk h]; simp [isInlInl]
    | some b =>
      cases b with
      | false => rw [show eRank rk = fwd rk from rfl, hfwdP rk h]; simp [isInlInl]
      | true => rw [show eRank rk = fwd rk from rfl, hfwdQ rk h]; simp [isInlInl]
  -- Transport along `π ↦ π.trans eRank` to apply `card_matching_perms`!
  let Target :=
    {π' : ((Σ g : Option Typ, Fin (mult * sys.grpSize k g)) ⊕ Fin mStep) ≃
          ((Fin bP ⊕ Fin bQ) ⊕ Fin mStep) //
      (∀ s : Fin mStep, (π' (Sum.inr s)).isRight) ∧
      (∀ g : Option Typ, (Finset.univ.filter fun x : Fin (mult * sys.grpSize k g) =>
        isInlInl (π' (Sum.inl ⟨g, x⟩)) = true).card = mult * sys.grpP k g)}
  have hcard_eq : Fintype.card {π : sys.StepPerm mult mStep k // sys.stepPermMatches mult mStep k rankRole π} =
      Fintype.card Target := by
    refine Fintype.card_of_bijective (f := fun ⟨π, hπ⟩ =>
      ⟨π.trans eRank,
       fun s => (heRank_right (π (Sum.inr s))).mpr (hπ.1 s),
       fun g => by
         have hfilt : (Finset.univ.filter fun x : Fin (mult * sys.grpSize k g) =>
             isInlInl ((π.trans eRank) (Sum.inl ⟨g, x⟩)) = true) =
             (Finset.univ.filter fun x : Fin (mult * sys.grpSize k g) =>
               rankRole (π (Sum.inl ⟨g, x⟩)) = some false) := by
           ext x; simp [heRank_P]
         rw [hfilt]; exact hπ.2 g⟩) ?_
    constructor
    · rintro ⟨π₁, _⟩ ⟨π₂, _⟩ hEq
      apply Subtype.ext; apply Equiv.ext; intro x
      exact eRank.injective (Equiv.congr_fun (congrArg Subtype.val hEq) x)
    · rintro ⟨π', hsp, hgp⟩
      refine ⟨⟨π'.trans eRank.symm,
        fun s => (heRank_right _).mp (by simpa using hsp s),
        fun g => by
          have hfilt : (Finset.univ.filter fun x : Fin (mult * sys.grpSize k g) =>
              rankRole ((π'.trans eRank.symm) (Sum.inl ⟨g, x⟩)) = some false) =
              (Finset.univ.filter fun x : Fin (mult * sys.grpSize k g) =>
                isInlInl (π' (Sum.inl ⟨g, x⟩)) = true) := by
            ext x; simp [← heRank_P]
          rw [hfilt]; exact hgp g⟩, ?_⟩
      apply Subtype.ext; apply Equiv.ext; intro x; simp
  rw [hcard_eq]
  have hcmp := card_matching_perms (fun g : Option Typ => Fin (mult * sys.grpSize k g))
    (fun g => mult * sys.grpP k g) bP bQ mStep
    (fun g => by rw [Fintype.card_fin]; exact Nat.mul_le_mul_left mult (sys.grpP_le_grpSize k g))
    (by rw [← Finset.mul_sum, sys.sum_grpP_eq_B])
    (by
      have hsub : ∀ g : Option Typ, Fintype.card (Fin (mult * sys.grpSize k g)) - mult * sys.grpP k g =
          mult * sys.grpQ k g := fun g => by
        rw [Fintype.card_fin, sys.grpSize_eq_add, Nat.mul_add]; omega
      simp_rw [hsub]; rw [← Finset.mul_sum, sys.sum_grpQ_eq_B])
  simpa [Fintype.card_fin] using hcmp

lemma card_stepPerm (mult mStep : ℕ) (k : Pool) :
    Fintype.card (sys.StepPerm mult mStep k) = (mult * sys.B_pool k + mStep)! := by
  have h1 : Fintype.card (sys.PlaceIdx mult mStep k) = mult * sys.B_pool k + mStep := by
    dsimp [PlaceIdx]
    rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
    simp_rw [Fintype.card_fin]
    rw [← Finset.mul_sum, sys.sum_grpSize_eq_B_pool]
  let e := Fintype.equivFinOfCardEq h1
  rw [Fintype.card_congr (Equiv.equivCongr e (Equiv.refl _)), Fintype.card_perm, Fintype.card_fin]

open scoped Classical in
/-- Exact uniform matching probability in pool `k` (equals `matching_count.tex` eq. (hyper))! -/
theorem step_matching_prob (mult mStep : ℕ) (k : Pool)
    (rankRole : Fin (mult * sys.B_pool k + mStep) → Option Role)
    (hP : (Finset.univ.filter fun rk => rankRole rk = some false).card = mult * sys.B (k, false))
    (hQ : (Finset.univ.filter fun rk => rankRole rk = some true).card = mult * sys.B (k, true))
    (hN : (Finset.univ.filter fun rk => rankRole rk = none).card = mStep) :
    ((Fintype.card {π : sys.StepPerm mult mStep k // sys.stepPermMatches mult mStep k rankRole π} : ℝ) /
     (Fintype.card (sys.StepPerm mult mStep k) : ℝ)) =
    (∏ g : Option Typ, (Nat.choose (mult * sys.grpSize k g) (mult * sys.grpP k g) : ℝ)) /
    ((Nat.choose (mult * sys.B_pool k + mStep) mStep : ℝ) *
     (Nat.choose (mult * sys.B_pool k) (mult * sys.B (k, false)) : ℝ)) := by
  rw [sys.card_stepPermMatches mult mStep k rankRole hP hQ hN, sys.card_stepPerm]
  set bP := mult * sys.B (k, false)
  set bQ := mult * sys.B (k, true)
  have hbp_eq : mult * sys.B_pool k = bP + bQ := by
    unfold B_pool; rw [Nat.mul_add]
  have hch1 : Nat.choose (bP + bQ + mStep) mStep * mStep ! * (bP + bQ)! = (bP + bQ + mStep)! := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : mStep ≤ bP + bQ + mStep)
    rwa [Nat.add_sub_cancel] at h
  have hch2 : Nat.choose (bP + bQ) bP * bP ! * bQ ! = (bP + bQ)! := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : bP ≤ bP + bQ)
    rwa [Nat.add_sub_cancel_left] at h
  have hpos_tot : (0 : ℝ) < ((bP + bQ + mStep)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpos_ch1 : (0 : ℝ) < (Nat.choose (bP + bQ + mStep) mStep : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hpos_ch2 : (0 : ℝ) < (Nat.choose (bP + bQ) bP : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [hbp_eq]
  rw [div_eq_div_iff hpos_tot.ne' (mul_pos hpos_ch1 hpos_ch2).ne']
  push_cast
  have hch1R : (Nat.choose (bP + bQ + mStep) mStep : ℝ) * (mStep ! : ℝ) * ((bP + bQ)! : ℝ) =
      ((bP + bQ + mStep)! : ℝ) := by exact_mod_cast hch1
  have hch2R : (Nat.choose (bP + bQ) bP : ℝ) * (bP ! : ℝ) * (bQ ! : ℝ) =
      ((bP + bQ)! : ℝ) := by exact_mod_cast hch2
  have hfac_prod : (Nat.choose (bP + bQ + mStep) mStep : ℝ) * (Nat.choose (bP + bQ) bP : ℝ) *
      ((bP ! : ℝ) * (bQ ! : ℝ) * (mStep ! : ℝ)) = ((bP + bQ + mStep)! : ℝ) := by
    calc (Nat.choose (bP + bQ + mStep) mStep : ℝ) * (Nat.choose (bP + bQ) bP : ℝ) *
          ((bP ! : ℝ) * (bQ ! : ℝ) * (mStep ! : ℝ))
        = (Nat.choose (bP + bQ + mStep) mStep : ℝ) * (mStep ! : ℝ) *
          ((Nat.choose (bP + bQ) bP : ℝ) * (bP ! : ℝ) * (bQ ! : ℝ)) := by ring
      _ = (Nat.choose (bP + bQ + mStep) mStep : ℝ) * (mStep ! : ℝ) * ((bP + bQ)! : ℝ) := by rw [hch2R]
      _ = ((bP + bQ + mStep)! : ℝ) := hch1R
  calc (∏ g : Option Typ, (Nat.choose (mult * sys.grpSize k g) (mult * sys.grpP k g) : ℝ)) *
        ((bP ! : ℝ) * (bQ ! : ℝ) * (mStep ! : ℝ)) *
        ((Nat.choose (bP + bQ + mStep) mStep : ℝ) * (Nat.choose (bP + bQ) bP : ℝ))
      = (∏ g : Option Typ, (Nat.choose (mult * sys.grpSize k g) (mult * sys.grpP k g) : ℝ)) *
        ((Nat.choose (bP + bQ + mStep) mStep : ℝ) * (Nat.choose (bP + bQ) bP : ℝ) *
          ((bP ! : ℝ) * (bQ ! : ℝ) * (mStep ! : ℝ))) := by ring
    _ = (∏ g : Option Typ, (Nat.choose (mult * sys.grpSize k g) (mult * sys.grpP k g) : ℝ)) *
        ((bP + bQ + mStep)! : ℝ) := by rw [hfac_prod]

/-! ## 4. Collapsed Batch Weight Lower Bound (`batch_step_weight_bound`) -/

/-- Trivial upper bound on multinomial coefficient: `Nat.multinomial s f ≤ s.card ^ (∑ i ∈ s, f i)`. -/
lemma multinomial_le_card_pow {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
    (hsupp : ∀ i, f i ≠ 0 → i ∈ s) :
    Nat.multinomial s f ≤ s.card ^ (∑ i ∈ s, f i) := by
  have hexp := Finset.sum_pow_eq_sum_piAntidiag s (fun _ => (1 : ℕ)) (∑ i ∈ s, f i)
  simp only [Finset.sum_const, smul_eq_mul, mul_one, one_pow, Finset.prod_const_one] at hexp
  rw [hexp]
  exact Finset.single_le_sum (f := fun g => Nat.multinomial s g)
    (fun _ _ => Nat.zero_le _) (Finset.mem_piAntidiag.mpr ⟨rfl, hsupp⟩)

/-- Per-copy combinatorial matching factor `B_per_copy`:
    `∏ σ ∈ activeSigs, (Z / (C_sig σ * V_σ)) ^ (Nsig σ) * ∏ s, (B s / B_pool s.1) ^ (B s)`
    (written as an integer power for `W = mult * Z` copies, with NO fractional exponents!). -/
noncomputable def batchB_pow (mult : ℕ) : ℝ :=
  (∏ σ ∈ sys.activeSigs, ((sys.Z : ℝ) / (sys.Nsig σ : ℝ)) ^ (mult * sys.Nsig σ)) *
  (∏ s : Typ, ((sys.B s : ℝ) / (sys.B_pool s.1 : ℝ)) ^ (mult * sys.B s))

/-- **Master Collapsed Batch Lower Bound (`matching_count.tex` §3.2)**:
    For any `mult > 0`, `mStep > 0`, `W = mult * sys.Z`:
    1. (`l > 0`, full batch with both `p0` and `ps` proposals):
       `multinomial p0 * (∏ s, multinomial (ps s)) * ∏ k, step_prob k ≥`
       `((W + 1) ^ |activeSigs|)⁻¹ * batchB_pow mult * (∏ k, (e * (1 + A_k / mStep))^mStep)⁻¹`
    2. (`l = 0`, initial batch with fixed substitute second pools):
       same bound with an extra factor `(19 : ℝ) ^ (-W)` (`1 / 19 ^ W`)! -/
theorem batch_step_weight_bound {mult mStep : ℕ} (hmult : 0 < mult) (hmStep : 0 < mStep) :
    let W := mult * sys.Z
    let stepRatio : ℝ :=
      ∏ k : Pool,
        (∏ g : Option Typ, (Nat.choose (mult * sys.grpSize k g) (mult * sys.grpP k g) : ℝ)) /
        ((Nat.choose (mult * sys.B_pool k + mStep) mStep : ℝ) *
         (Nat.choose (mult * sys.B_pool k) (mult * sys.B (k, false)) : ℝ))
    let spareCost : ℝ :=
      ∏ k : Pool, (Real.exp 1 * (1 + (mult * sys.B_pool k : ℝ) / mStep)) ^ mStep
    ((W + 1 : ℝ) ^ sys.activeSigs.card) * spareCost *
      ((Nat.multinomial Finset.univ (fun ok => mult * sys.p0Pool ok) : ℝ) *
       (∏ s : Typ, (Nat.multinomial Finset.univ (fun ok => mult * sys.psPool s ok) : ℝ)) *
       stepRatio) ≥ sys.batchB_pow mult ∧
    ((W + 1 : ℝ) ^ sys.activeSigs.card) * spareCost * ((37 : ℝ) ^ W) *
      ((Nat.multinomial Finset.univ (fun ok => mult * sys.p0Pool ok) : ℝ) *
       stepRatio) ≥ sys.batchB_pow mult := by
  intro W stepRatio spareCost
  have hW_pos : 0 < W := Nat.mul_pos hmult sys.hZ_pos
  -- Step 1+2: Collapse numerator product directly to `Nat.multinomial sys.activeSigs (mult * Nsig)`!
  have hcoll_active :
      Nat.multinomial Finset.univ (fun ok => mult * sys.p0Pool ok) *
      (∏ s : Typ, Nat.multinomial Finset.univ (fun ok => mult * sys.psPool s ok)) *
      (∏ k : Pool, ∏ g : Option Typ, Nat.choose (mult * sys.grpSize k g) (mult * sys.grpP k g)) =
      Nat.multinomial sys.activeSigs (fun σ : Sig18 => mult * sys.Nsig σ) :=
    hcoll_active_poly sys.activeSigs (fun σ => mult * sys.Nsig σ)
      (fun σ hni => by unfold Nsig; rw [sys.hC_zero σ hni, zero_mul, mul_zero])
      (fun s => mult * sys.aTyp s)
      (fun ok => mult * sys.p0Pool ok) (fun s ok => mult * sys.psPool s ok)
      (fun k g => mult * sys.grpSize k g) (fun k g => mult * sys.grpP k g)
      (fun s => by dsimp [aTyp]; rw [← Finset.mul_sum, ← Nat.mul_add])
      ⟨rfl, fun k => by simp [p0Pool, Nat.mul_add]⟩
      (fun s => ⟨rfl, fun k => by simp [psPool, Nat.mul_add]⟩)
      (fun k => ⟨rfl, fun _ => rfl⟩)
      (fun k => ⟨rfl, fun _ => rfl⟩)
  -- Step 3: Lower bound `multinomial activeSigs (mult * Nsig)` via `multinomial_bounds`!
  have hsum_act : ∑ σ ∈ sys.activeSigs, mult * sys.Nsig σ = W := by
    rw [← Finset.mul_sum]
    have : ∑ σ ∈ sys.activeSigs, sys.Nsig σ = sys.Z := by
      rw [← sys.sum_Nsig_eq_Z]
      exact Finset.sum_subset (Finset.subset_univ _) fun σ _ hni => by
        unfold Nsig; rw [sys.hC_zero σ hni, zero_mul]
    rw [this]
  have hmb_num := (multinomial_bounds sys.activeSigs hW_pos (fun σ => mult * sys.Nsig σ)
    hsum_act (fun σ hne => by
      by_contra hni; apply hne; unfold Nsig; rw [sys.hC_zero σ hni, zero_mul, mul_zero])).2
  have hnum_ge : (∏ σ ∈ sys.activeSigs, ((sys.Z : ℝ) / (sys.Nsig σ : ℝ)) ^ (mult * sys.Nsig σ)) ≤
      ((W + 1 : ℝ) ^ sys.activeSigs.card) *
        (Nat.multinomial sys.activeSigs (fun σ => mult * sys.Nsig σ) : ℝ) := by
    have hN_pos : ∀ σ ∈ sys.activeSigs, (0 : ℝ) < (sys.Nsig σ : ℝ) := fun σ hσ =>
      Nat.cast_pos.mpr (Nat.mul_pos (sys.hC_pos σ hσ) (sys.hV_pos σ hσ))
    have hZ_pos : (0 : ℝ) < (sys.Z : ℝ) := Nat.cast_pos.mpr sys.hZ_pos
    have hmult_ne : (mult : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmult.ne'
    have hinv_prod : (∏ σ ∈ sys.activeSigs, (((mult * sys.Nsig σ : ℕ) : ℝ) / (W : ℝ)) ^ (mult * sys.Nsig σ)) *
        (∏ σ ∈ sys.activeSigs, ((sys.Z : ℝ) / (sys.Nsig σ : ℝ)) ^ (mult * sys.Nsig σ)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro σ hσ
      rw [← mul_pow]
      have h1 : (((mult * sys.Nsig σ : ℕ) : ℝ) / (W : ℝ)) * ((sys.Z : ℝ) / (sys.Nsig σ : ℝ)) = 1 := by
        have hNp := (hN_pos σ hσ).ne'
        have hZp := hZ_pos.ne'
        dsimp [W]; push_cast; field_simp
      rw [h1, one_pow]
    have hpos_rhs : 0 ≤ ∏ σ ∈ sys.activeSigs, ((sys.Z : ℝ) / (sys.Nsig σ : ℝ)) ^ (mult * sys.Nsig σ) :=
      Finset.prod_nonneg fun σ hσ => pow_nonneg (div_nonneg hZ_pos.le (hN_pos σ hσ).le) _
    calc (∏ σ ∈ sys.activeSigs, ((sys.Z : ℝ) / (sys.Nsig σ : ℝ)) ^ (mult * sys.Nsig σ))
        = 1 * (∏ σ ∈ sys.activeSigs, ((sys.Z : ℝ) / (sys.Nsig σ : ℝ)) ^ (mult * sys.Nsig σ)) := (one_mul _).symm
      _ ≤ (((W + 1 : ℝ) ^ sys.activeSigs.card) *
            ((Nat.multinomial sys.activeSigs (fun σ => mult * sys.Nsig σ) : ℝ) *
             ∏ σ ∈ sys.activeSigs, (((mult * sys.Nsig σ : ℕ) : ℝ) / (W : ℝ)) ^ (mult * sys.Nsig σ))) *
          (∏ σ ∈ sys.activeSigs, ((sys.Z : ℝ) / (sys.Nsig σ : ℝ)) ^ (mult * sys.Nsig σ)) :=
            mul_le_mul_of_nonneg_right hmb_num hpos_rhs
      _ = ((W + 1 : ℝ) ^ sys.activeSigs.card) *
          (Nat.multinomial sys.activeSigs (fun σ => mult * sys.Nsig σ) : ℝ) *
          ((∏ σ ∈ sys.activeSigs, (((mult * sys.Nsig σ : ℕ) : ℝ) / (W : ℝ)) ^ (mult * sys.Nsig σ)) *
           (∏ σ ∈ sys.activeSigs, ((sys.Z : ℝ) / (sys.Nsig σ : ℝ)) ^ (mult * sys.Nsig σ))) := by ring
      _ = ((W + 1 : ℝ) ^ sys.activeSigs.card) *
          (Nat.multinomial sys.activeSigs (fun σ => mult * sys.Nsig σ) : ℝ) := by rw [hinv_prod, mul_one]
  -- Step 4: Upper bound each denominator binomial `choose (mult * B_pool k) (mult * B (k, false))`
  --         and `choose (mult * B_pool k + mStep) mStep`!
  have hden_role : ∀ k : Pool,
      (Nat.choose (mult * sys.B_pool k) (mult * sys.B (k, false)) : ℝ) *
      (((sys.B (k, false) : ℝ) / (sys.B_pool k : ℝ)) ^ (mult * sys.B (k, false)) *
       ((sys.B (k, true) : ℝ) / (sys.B_pool k : ℝ)) ^ (mult * sys.B (k, true))) ≤ 1 := by
    intro k
    have hAk_pos : 0 < mult * sys.B_pool k := Nat.mul_pos hmult (sys.B_pool_pos k)
    have hmb2 := (multinomial_bounds (Finset.univ : Finset Bool) hAk_pos
      (fun a => mult * sys.B (k, a))
      (by simp [B_pool, Nat.mul_add, add_comm])
      (fun _ _ => Finset.mem_univ _)).1
    have hmult_ch : Nat.multinomial (Finset.univ : Finset Bool) (fun a => mult * sys.B (k, a)) =
        Nat.choose (mult * sys.B_pool k) (mult * sys.B (k, false)) := by
      have hs := Nat.multinomial_spec (Finset.univ : Finset Bool) (fun a => mult * sys.B (k, a))
      have hch := Nat.choose_mul_factorial_mul_factorial
        (by unfold B_pool; rw [Nat.mul_add]; omega : mult * sys.B (k, false) ≤ mult * sys.B_pool k)
      have hsub : mult * sys.B_pool k - mult * sys.B (k, false) = mult * sys.B (k, true) := by
        unfold B_pool; rw [Nat.mul_add]; omega
      rw [hsub] at hch
      have hsum_b : ∑ a : Bool, mult * sys.B (k, a) = mult * sys.B_pool k := by
        simp [B_pool, Nat.mul_add, add_comm]
      have hprod_b : ∏ a : Bool, (mult * sys.B (k, a))! =
          (mult * sys.B (k, false))! * (mult * sys.B (k, true))! := by
        rw [Fintype.prod_bool, mul_comm]
      rw [hsum_b, hprod_b] at hs
      have hpos : 0 < (mult * sys.B (k, false))! * (mult * sys.B (k, true))! :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      exact Nat.eq_of_mul_eq_mul_left hpos (hs.trans (by linarith))
    rw [hmult_ch, Fintype.prod_bool] at hmb2
    have hrat : ∀ a : Role,
        (((mult * sys.B (k, a) : ℕ) : ℝ) / ((mult * sys.B_pool k : ℕ) : ℝ)) =
        (sys.B (k, a) : ℝ) / (sys.B_pool k : ℝ) := fun a => by
      have hm_ne : (mult : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmult.ne'
      push_cast; field_simp
    rw [hrat true, hrat false, mul_comm (((sys.B (k, true) : ℝ) / _) ^ _)] at hmb2
    exact hmb2
  have hden_spare : ∀ k : Pool,
      (Nat.choose (mult * sys.B_pool k + mStep) mStep : ℝ) ≤
      (Real.exp 1 * (1 + (mult * sys.B_pool k : ℝ) / mStep)) ^ mStep := fun k =>
    by simpa [Nat.cast_mul] using choose_add_le_exp_pow (A := mult * sys.B_pool k) hmStep
  -- Combine Step 1..4 to prove Claim 1!
  have hclaim1 :
      ((W + 1 : ℝ) ^ sys.activeSigs.card) * spareCost *
        ((Nat.multinomial Finset.univ (fun ok => mult * sys.p0Pool ok) : ℝ) *
         (∏ s : Typ, (Nat.multinomial Finset.univ (fun ok => mult * sys.psPool s ok) : ℝ)) *
         stepRatio) ≥ sys.batchB_pow mult := by
    have hstep_split : stepRatio =
        (∏ k : Pool, ∏ g : Option Typ, (Nat.choose (mult * sys.grpSize k g) (mult * sys.grpP k g) : ℝ)) /
        ((∏ k : Pool, (Nat.choose (mult * sys.B_pool k + mStep) mStep : ℝ)) *
         (∏ k : Pool, (Nat.choose (mult * sys.B_pool k) (mult * sys.B (k, false)) : ℝ))) := by
      dsimp [stepRatio]
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
    have hnum_collR :
        (Nat.multinomial Finset.univ (fun ok => mult * sys.p0Pool ok) : ℝ) *
        (∏ s : Typ, (Nat.multinomial Finset.univ (fun ok => mult * sys.psPool s ok) : ℝ)) *
        (∏ k : Pool, ∏ g : Option Typ, (Nat.choose (mult * sys.grpSize k g) (mult * sys.grpP k g) : ℝ)) =
        (Nat.multinomial sys.activeSigs (fun σ => mult * sys.Nsig σ) : ℝ) := by
      have h1 : (Nat.multinomial Finset.univ (fun ok => mult * sys.p0Pool ok) *
          (∏ s : Typ, Nat.multinomial Finset.univ (fun ok => mult * sys.psPool s ok)) *
          (∏ k : Pool, ∏ g : Option Typ, Nat.choose (mult * sys.grpSize k g) (mult * sys.grpP k g)) : ℕ) =
          Nat.multinomial sys.activeSigs (fun σ => mult * sys.Nsig σ) := hcoll_active
      exact_mod_cast h1
    have hpos_d1 : 0 < ∏ k : Pool, (Nat.choose (mult * sys.B_pool k + mStep) mStep : ℝ) :=
      Finset.prod_pos fun k _ => Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hpos_d2 : 0 < ∏ k : Pool, (Nat.choose (mult * sys.B_pool k) (mult * sys.B (k, false)) : ℝ) :=
      Finset.prod_pos fun k _ => Nat.cast_pos.mpr (Nat.choose_pos (by unfold B_pool; rw [Nat.mul_add]; omega))
    have hspare_ge : (∏ k : Pool, (Nat.choose (mult * sys.B_pool k + mStep) mStep : ℝ)) ≤ spareCost := by
      dsimp [spareCost]
      exact prod_le_prod_nn Finset.univ _ _ (fun k _ => Nat.cast_nonneg _) (fun k _ => hden_spare k)
    have hrole_le :
        (∏ k : Pool, (Nat.choose (mult * sys.B_pool k) (mult * sys.B (k, false)) : ℝ)) *
        (∏ s : Typ, ((sys.B s : ℝ) / (sys.B_pool s.1 : ℝ)) ^ (mult * sys.B s)) ≤ 1 := by
      have hsplit_s : (∏ s : Typ, ((sys.B s : ℝ) / (sys.B_pool s.1 : ℝ)) ^ (mult * sys.B s)) =
          ∏ k : Pool, (((sys.B (k, false) : ℝ) / (sys.B_pool k : ℝ)) ^ (mult * sys.B (k, false)) *
                       ((sys.B (k, true) : ℝ) / (sys.B_pool k : ℝ)) ^ (mult * sys.B (k, true))) := by
        rw [Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun k _ => by rw [Fintype.prod_bool, mul_comm]
      rw [hsplit_s, ← Finset.prod_mul_distrib]
      calc (∏ k : Pool, (Nat.choose (mult * sys.B_pool k) (mult * sys.B (k, false)) : ℝ) *
              (((sys.B (k, false) : ℝ) / (sys.B_pool k : ℝ)) ^ (mult * sys.B (k, false)) *
               ((sys.B (k, true) : ℝ) / (sys.B_pool k : ℝ)) ^ (mult * sys.B (k, true))))
          ≤ ∏ _k : Pool, (1 : ℝ) :=
            prod_le_prod_nn Finset.univ _ _
              (fun k _ => mul_nonneg (Nat.cast_nonneg _)
                (mul_nonneg (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)
                  (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)))
              (fun k _ => hden_role k)
        _ = 1 := Finset.prod_const_one
    have hrole_inv :
        (∏ s : Typ, ((sys.B s : ℝ) / (sys.B_pool s.1 : ℝ)) ^ (mult * sys.B s)) ≤
        (∏ k : Pool, (Nat.choose (mult * sys.B_pool k) (mult * sys.B (k, false)) : ℝ))⁻¹ := by
      rw [← one_div, le_div_iff₀ hpos_d2]
      linarith
    have hspare_ratio : 1 ≤ spareCost / (∏ k : Pool, (Nat.choose (mult * sys.B_pool k + mStep) mStep : ℝ)) := by
      rw [one_le_div hpos_d1]; exact hspare_ge
    rw [hstep_split]
    have hrew : ((W + 1 : ℝ) ^ sys.activeSigs.card) * spareCost *
        ((Nat.multinomial Finset.univ (fun ok => mult * sys.p0Pool ok) : ℝ) *
         (∏ s : Typ, (Nat.multinomial Finset.univ (fun ok => mult * sys.psPool s ok) : ℝ)) *
         ((∏ k : Pool, ∏ g : Option Typ, (Nat.choose (mult * sys.grpSize k g) (mult * sys.grpP k g) : ℝ)) /
          ((∏ k : Pool, (Nat.choose (mult * sys.B_pool k + mStep) mStep : ℝ)) *
           (∏ k : Pool, (Nat.choose (mult * sys.B_pool k) (mult * sys.B (k, false)) : ℝ))))) =
        (spareCost / (∏ k : Pool, (Nat.choose (mult * sys.B_pool k + mStep) mStep : ℝ))) *
        (((W + 1 : ℝ) ^ sys.activeSigs.card) *
          (Nat.multinomial sys.activeSigs (fun σ => mult * sys.Nsig σ) : ℝ)) *
        (∏ k : Pool, (Nat.choose (mult * sys.B_pool k) (mult * sys.B (k, false)) : ℝ))⁻¹ := by
      set P0R : ℝ := (Nat.multinomial Finset.univ (fun ok => mult * sys.p0Pool ok) : ℝ)
      set PSR : ℝ := ∏ s : Typ, (Nat.multinomial Finset.univ (fun ok => mult * sys.psPool s ok) : ℝ)
      set GR : ℝ := ∏ k : Pool, ∏ g : Option Typ, (Nat.choose (mult * sys.grpSize k g) (mult * sys.grpP k g) : ℝ)
      set D1 : ℝ := ∏ k : Pool, (Nat.choose (mult * sys.B_pool k + mStep) mStep : ℝ)
      set D2 : ℝ := ∏ k : Pool, (Nat.choose (mult * sys.B_pool k) (mult * sys.B (k, false)) : ℝ)
      set Wp : ℝ := (W + 1 : ℝ) ^ sys.activeSigs.card
      have hcollR : P0R * PSR * GR = (Nat.multinomial sys.activeSigs (fun σ => mult * sys.Nsig σ) : ℝ) := hnum_collR
      rw [← hcollR]
      have hd1 : D1 ≠ 0 := hpos_d1.ne'
      have hd2 : D2 ≠ 0 := hpos_d2.ne'
      field_simp [hd1, hd2]
    rw [ge_iff_le, hrew]
    unfold batchB_pow
    have h1_nn : 0 ≤ ∏ σ ∈ sys.activeSigs, ((sys.Z : ℝ) / (sys.Nsig σ : ℝ)) ^ (mult * sys.Nsig σ) :=
      Finset.prod_nonneg fun σ _ => pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
    have h2_nn : 0 ≤ ∏ s : Typ, ((sys.B s : ℝ) / (sys.B_pool s.1 : ℝ)) ^ (mult * sys.B s) :=
      Finset.prod_nonneg fun s _ => pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
    calc (∏ σ ∈ sys.activeSigs, ((sys.Z : ℝ) / (sys.Nsig σ : ℝ)) ^ (mult * sys.Nsig σ)) *
          (∏ s : Typ, ((sys.B s : ℝ) / (sys.B_pool s.1 : ℝ)) ^ (mult * sys.B s))
        = 1 * (∏ σ ∈ sys.activeSigs, ((sys.Z : ℝ) / (sys.Nsig σ : ℝ)) ^ (mult * sys.Nsig σ)) *
          (∏ s : Typ, ((sys.B s : ℝ) / (sys.B_pool s.1 : ℝ)) ^ (mult * sys.B s)) := by rw [one_mul]
      _ ≤ (spareCost / (∏ k : Pool, (Nat.choose (mult * sys.B_pool k + mStep) mStep : ℝ))) *
          (((W + 1 : ℝ) ^ sys.activeSigs.card) *
            (Nat.multinomial sys.activeSigs (fun σ => mult * sys.Nsig σ) : ℝ)) *
          (∏ k : Pool, (Nat.choose (mult * sys.B_pool k) (mult * sys.B (k, false)) : ℝ))⁻¹ := by
        have hstepA : 1 * (∏ σ ∈ sys.activeSigs, ((sys.Z : ℝ) / (sys.Nsig σ : ℝ)) ^ (mult * sys.Nsig σ)) ≤
            (spareCost / (∏ k : Pool, (Nat.choose (mult * sys.B_pool k + mStep) mStep : ℝ))) *
            (((W + 1 : ℝ) ^ sys.activeSigs.card) *
              (Nat.multinomial sys.activeSigs (fun σ => mult * sys.Nsig σ) : ℝ)) :=
          mul_le_mul hspare_ratio hnum_ge h1_nn (le_trans zero_le_one hspare_ratio)
        exact mul_le_mul hstepA hrole_inv h2_nn (le_trans (mul_nonneg zero_le_one h1_nn) hstepA)
  -- Step 5: Deduce Claim 2 from Claim 1 using `∏ s, multinomial (ps s) ≤ 37^W`!
  refine ⟨hclaim1, ?_⟩
  have h19 : (∏ s : Typ, (Nat.multinomial Finset.univ (fun ok => mult * sys.psPool s ok) : ℝ)) ≤ (37 : ℝ) ^ W := by
    have hnat : (∏ s : Typ, Nat.multinomial Finset.univ (fun ok => mult * sys.psPool s ok)) ≤ 37 ^ W := by
      have hcard_opt : (Finset.univ : Finset (Option Pool)).card = 37 := by decide
      calc (∏ s : Typ, Nat.multinomial Finset.univ (fun ok => mult * sys.psPool s ok))
          ≤ ∏ s : Typ, (Finset.univ : Finset (Option Pool)).card ^ (∑ ok : Option Pool, mult * sys.psPool s ok) :=
            Finset.prod_le_prod fun s _ => multinomial_le_card_pow Finset.univ _ (fun _ _ => Finset.mem_univ _)
        _ = 37 ^ (∑ s : Typ, mult * sys.aTyp s) := by
            simp_rw [hcard_opt, ← Finset.mul_sum, sys.sum_psPool_eq_aTyp, Finset.prod_pow_eq_pow_sum]
            rw [Finset.mul_sum]
        _ ≤ 37 ^ W := by
            rw [← Finset.mul_sum]
            exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left mult sys.sum_aTyp_le_Z)
    exact_mod_cast hnat
  have hnonneg_rest : 0 ≤ ((W + 1 : ℝ) ^ sys.activeSigs.card) * spareCost *
      ((Nat.multinomial Finset.univ (fun ok => mult * sys.p0Pool ok) : ℝ) * stepRatio) := by
    apply mul_nonneg (mul_nonneg (by positivity) _) (mul_nonneg (Nat.cast_nonneg _) _)
    · exact Finset.prod_nonneg fun k _ => pow_nonneg (by positivity) _
    · exact Finset.prod_nonneg fun k _ => div_nonneg
        (Finset.prod_nonneg fun g _ => Nat.cast_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  calc sys.batchB_pow mult
      ≤ ((W + 1 : ℝ) ^ sys.activeSigs.card) * spareCost *
          ((Nat.multinomial Finset.univ (fun ok => mult * sys.p0Pool ok) : ℝ) *
           (∏ s : Typ, (Nat.multinomial Finset.univ (fun ok => mult * sys.psPool s ok) : ℝ)) *
           stepRatio) := hclaim1
    _ = ((W + 1 : ℝ) ^ sys.activeSigs.card) * spareCost *
        ((Nat.multinomial Finset.univ (fun ok => mult * sys.p0Pool ok) : ℝ) * stepRatio) *
        (∏ s : Typ, (Nat.multinomial Finset.univ (fun ok => mult * sys.psPool s ok) : ℝ)) := by ring
    _ ≤ ((W + 1 : ℝ) ^ sys.activeSigs.card) * spareCost *
        ((Nat.multinomial Finset.univ (fun ok => mult * sys.p0Pool ok) : ℝ) * stepRatio) *
        ((37 : ℝ) ^ W) := mul_le_mul_of_nonneg_left h19 hnonneg_rest
    _ = ((W + 1 : ℝ) ^ sys.activeSigs.card) * spareCost * ((37 : ℝ) ^ W) *
        ((Nat.multinomial Finset.univ (fun ok => mult * sys.p0Pool ok) : ℝ) * stepRatio) := by ring

end BilateralSystem

/-! ## 5. Combined Per-Copy Gain Identity (`A_pow * B_pow ≥ ρ^W`) & Leaf Bound -/

/-- Exact product of `A_pow` (from `node_local_completion_bound`) and `batchB_pow`
    (from `batch_step_weight_bound`) is at least `sys.ρ ^ (mult * sys.Z)`! -/
theorem node_AB_ge_rho_pow (sys : CertifiedBilateralSystem) (mult : ℕ) :
    let B := sys.toBilateralSystem
    ((∏ σ ∈ sys.activeSigs, ((B.sigV σ : ℝ) / sys.G6) ^ (mult * sys.C_sig σ * B.sigV σ)) /
     (∏ s : Typ, (sys.x s) ^ (mult * sys.B s))) *
    B.batchB_pow mult ≥ sys.ρ ^ (mult * sys.Z) := by
  intro B
  have hx_pos : ∀ s : Typ, 0 < sys.x s := sys.hx_pos
  have hx_prod_pos : 0 < ∏ s : Typ, (sys.x s) ^ (mult * sys.B s) :=
    Finset.prod_pos fun s _ => pow_pos (hx_pos s) _
  -- Rewrite `∏ s, (B s / (B_pool s.1 * x s)) ^ (mult * B s)` as `∏ σ ∈ activeSigs, (∏_{s ∈ σ} ...)^(mult * Nsig σ)`!
  have hB_factor : (∏ s : Typ, ((sys.B s : ℝ) / ((B.B_pool s.1 : ℝ) * sys.x s)) ^ (mult * sys.B s)) =
      ∏ σ ∈ sys.activeSigs,
        (((sigToList σ).map fun s => (sys.B s : ℝ) / ((B.B_pool s.1 : ℝ) * sys.x s)).prod) ^
          (mult * B.Nsig σ) := by
    have hsig_prod : ∀ σ : Sig18,
        ((sigToList σ).map fun s => (sys.B s : ℝ) / ((B.B_pool s.1 : ℝ) * sys.x s)).prod =
        ∏ s : Typ, ((sys.B s : ℝ) / ((B.B_pool s.1 : ℝ) * sys.x s)) ^ (sigMult σ s) := by
      intro σ
      cases σ with
      | none =>
        simp [sigToList, sigMult]
      | some p =>
        rcases p with ⟨s1, opt2⟩
        cases opt2 with
        | none =>
          simp only [sigToList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
          symm
          rw [Finset.prod_eq_single s1]
          · simp [sigMult, sigToList]
          · intro s _ hs; simp [sigMult, sigToList, hs.symm]
          · intro hni; exact absurd (Finset.mem_univ _) hni
        | some s2 =>
          simp only [sigToList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
          by_cases h12 : s1 = s2
          · subst h12
            symm
            rw [Finset.prod_eq_single s1]
            · simp [sigMult, sigToList, sq]
            · intro s _ hs; simp [sigMult, sigToList, hs.symm]
            · intro hni; exact absurd (Finset.mem_univ _) hni
          · symm
            rw [← Finset.prod_subset (Finset.subset_univ ({s1, s2} : Finset Typ))]
            · rw [Finset.prod_pair h12]
              have hc1 : sigMult (some (s1, some s2)) s1 = 1 := by
                unfold sigMult sigToList; rw [List.count_cons, List.count_cons, List.count_nil]
                have hne : (s2 == s1) = false := beq_false_of_ne (Ne.symm h12)
                rw [hne, beq_self_eq_true]; rfl
              have hc2 : sigMult (some (s1, some s2)) s2 = 1 := by
                unfold sigMult sigToList; rw [List.count_cons, List.count_cons, List.count_nil]
                have hne : (s1 == s2) = false := beq_false_of_ne h12
                rw [hne, beq_self_eq_true]; rfl
              rw [hc1, hc2, pow_one, pow_one]
            · intro s _ hs
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
              have hc0 : sigMult (some (s1, some s2)) s = 0 := by
                unfold sigMult sigToList
                rw [List.count_cons, List.count_cons, List.count_nil]
                have hne1 : (s1 == s) = false := beq_false_of_ne (Ne.symm hs.1)
                have hne2 : (s2 == s) = false := beq_false_of_ne (Ne.symm hs.2)
                rw [hne1, hne2]
                rfl
              rw [hc0, pow_zero]
    simp_rw [hsig_prod, ← Finset.prod_pow, ← pow_mul]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [sys.hB_eq s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => by unfold BilateralSystem.Nsig BilateralSystem.sigV; ring
  have hcombine :
      ((∏ σ ∈ sys.activeSigs, ((B.sigV σ : ℝ) / sys.G6) ^ (mult * sys.C_sig σ * B.sigV σ)) /
       (∏ s : Typ, (sys.x s) ^ (mult * sys.B s))) *
      B.batchB_pow mult =
      ∏ σ ∈ sys.activeSigs,
        (((sys.Z : ℝ) / (sys.G6 * (sys.C_sig σ : ℝ))) *
          ((sigToList σ).map fun s => (sys.B s : ℝ) / ((B.B_pool s.1 : ℝ) * sys.x s)).prod) ^
          (mult * B.Nsig σ) := by
    unfold BilateralSystem.batchB_pow
    have hsplit_div : (∏ s : Typ, ((sys.B s : ℝ) / (B.B_pool s.1 : ℝ)) ^ (mult * sys.B s)) /
        (∏ s : Typ, (sys.x s) ^ (mult * sys.B s)) =
        ∏ s : Typ, ((sys.B s : ℝ) / ((B.B_pool s.1 : ℝ) * sys.x s)) ^ (mult * sys.B s) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun s _ => ?_
      rw [← div_pow, div_div]
    calc ((∏ σ ∈ sys.activeSigs, ((B.sigV σ : ℝ) / sys.G6) ^ (mult * sys.C_sig σ * B.sigV σ)) /
            (∏ s : Typ, (sys.x s) ^ (mult * sys.B s))) *
          ((∏ σ ∈ sys.activeSigs, ((sys.Z : ℝ) / (B.Nsig σ : ℝ)) ^ (mult * B.Nsig σ)) *
           (∏ s : Typ, ((sys.B s : ℝ) / (B.B_pool s.1 : ℝ)) ^ (mult * sys.B s)))
        = (∏ σ ∈ sys.activeSigs, ((B.sigV σ : ℝ) / sys.G6) ^ (mult * B.Nsig σ)) *
          (∏ σ ∈ sys.activeSigs, ((sys.Z : ℝ) / (B.Nsig σ : ℝ)) ^ (mult * B.Nsig σ)) *
          ((∏ s : Typ, ((sys.B s : ℝ) / (B.B_pool s.1 : ℝ)) ^ (mult * sys.B s)) /
           (∏ s : Typ, (sys.x s) ^ (mult * sys.B s))) := by
            have hmul_exp : ∀ σ, mult * sys.C_sig σ * B.sigV σ = mult * B.Nsig σ := fun σ => by
              unfold BilateralSystem.Nsig; ring
            simp_rw [hmul_exp]; ring
      _ = (∏ σ ∈ sys.activeSigs,
            (((B.sigV σ : ℝ) / sys.G6) * ((sys.Z : ℝ) / (B.Nsig σ : ℝ))) ^ (mult * B.Nsig σ)) *
          (∏ σ ∈ sys.activeSigs,
            (((sigToList σ).map fun s => (sys.B s : ℝ) / ((B.B_pool s.1 : ℝ) * sys.x s)).prod) ^
              (mult * B.Nsig σ)) := by
            rw [hsplit_div, hB_factor, ← Finset.prod_mul_distrib]
            congr 1; exact Finset.prod_congr rfl fun σ _ => (mul_pow _ _ _).symm
      _ = ∏ σ ∈ sys.activeSigs,
            (((sys.Z : ℝ) / (sys.G6 * (sys.C_sig σ : ℝ))) *
              ((sigToList σ).map fun s => (sys.B s : ℝ) / ((B.B_pool s.1 : ℝ) * sys.x s)).prod) ^
              (mult * B.Nsig σ) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun σ hσ => ?_
            rw [← mul_pow]
            congr 1; congr 1
            have hV_ne : (B.sigV σ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (sys.hV_pos σ hσ).ne'
            have hC_ne : (sys.C_sig σ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (sys.hC_pos σ hσ).ne'
            have hG6_ne : sys.G6 ≠ 0 := sys.hG6_pos.ne'
            unfold BilateralSystem.Nsig; dsimp only [B] at hV_ne hC_ne ⊢; push_cast; field_simp
  rw [ge_iff_le, hcombine]
  have hsum_exp : ∑ σ ∈ sys.activeSigs, mult * B.Nsig σ = mult * sys.Z := by
    rw [← Finset.mul_sum]
    congr 1
    rw [sys.hZ_eq]
    rfl
  rw [← hsum_exp, ← Finset.prod_pow_eq_pow_sum]
  exact prod_le_prod_nn sys.activeSigs _ _
    (fun _ _ => pow_nonneg (le_trans zero_le_one sys.hρ_gt.le) _)
    (fun σ hσ => pow_le_pow_left₀ (le_trans zero_le_one sys.hρ_gt.le) (sys.hGain σ hσ) _)

/-- Upper bound `batchB_pow mult ≤ |activeSigs| ^ (mult * sys.Z)` via `entropy_prod_le_card`! -/
theorem batchB_pow_le_card_pow (sys : CertifiedBilateralSystem) {mult : ℕ} (hmult : 0 < mult) :
    let B := sys.toBilateralSystem
    B.batchB_pow mult ≤ (sys.activeSigs.card : ℝ) ^ (mult * sys.Z) := by
  intro B
  unfold BilateralSystem.batchB_pow
  -- Second product `∏ s, (B s / B_pool s.1) ^ ... ≤ 1` since `B s ≤ B_pool s.1`!
  have h2 : ∏ s : Typ, ((sys.B s : ℝ) / (B.B_pool s.1 : ℝ)) ^ (mult * sys.B s) ≤ 1 := by
    calc (∏ s : Typ, ((sys.B s : ℝ) / (B.B_pool s.1 : ℝ)) ^ (mult * sys.B s))
        ≤ ∏ _s : Typ, (1 : ℝ) :=
          prod_le_prod_nn Finset.univ _ _
            (fun s _ => pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)
            (fun s _ => pow_le_one₀ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              (div_le_one_of_le₀ (by
                have hle : sys.B s ≤ B.B_pool s.1 := by
                  dsimp only [B]; rcases s with ⟨k, a⟩; cases a <;> unfold BilateralSystem.B_pool <;> dsimp only <;> omega
                exact_mod_cast hle) (Nat.cast_nonneg _)))
      _ = 1 := Finset.prod_const_one
  -- First product `∏ σ, (Z / Nsig σ) ^ (mult * Nsig σ) ≤ |activeSigs| ^ (mult * Z)` via `entropy_prod_le_card`!
  have h1 : (∏ σ ∈ sys.activeSigs, ((sys.Z : ℝ) / (B.Nsig σ : ℝ)) ^ (mult * B.Nsig σ)) ≤
      (sys.activeSigs.card : ℝ) ^ (mult * sys.Z) := by
    let lam : Sig18 → ℝ := fun σ => (B.Nsig σ : ℝ) / (sys.Z : ℝ)
    have hZ_pos : (0 : ℝ) < (sys.Z : ℝ) := Nat.cast_pos.mpr sys.hZ_pos
    have hlam_pos : ∀ σ ∈ sys.activeSigs, 0 < lam σ := fun σ hσ =>
      div_pos (Nat.cast_pos.mpr (Nat.mul_pos (sys.hC_pos σ hσ) (sys.hV_pos σ hσ))) hZ_pos
    have hlam_sum : ∑ σ ∈ sys.activeSigs, lam σ = 1 := by
      dsimp [lam]
      rw [← Finset.sum_div, ← Nat.cast_sum]
      have hs : ∑ σ ∈ sys.activeSigs, B.Nsig σ = sys.Z := by rw [sys.hZ_eq]; rfl
      rw [hs, div_self hZ_pos.ne']
    have hent := entropy_prod_le_card sys.activeSigs lam hlam_pos hlam_sum
    -- Multiply by `mult * Z > 0` and apply `Real.exp`!
    have hW_pos : (0 : ℝ) < (mult * sys.Z : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hmult sys.hZ_pos)
    have hlog_le : Real.log (∏ σ ∈ sys.activeSigs, ((sys.Z : ℝ) / (B.Nsig σ : ℝ)) ^ (mult * B.Nsig σ)) ≤
        Real.log ((sys.activeSigs.card : ℝ) ^ (mult * sys.Z)) := by
      have hlhs : Real.log (∏ σ ∈ sys.activeSigs, ((sys.Z : ℝ) / (B.Nsig σ : ℝ)) ^ (mult * B.Nsig σ)) =
          ((mult * sys.Z : ℕ) : ℝ) * ∑ σ ∈ sys.activeSigs, lam σ * (-Real.log (lam σ)) := by
        have hne_term : ∀ σ ∈ sys.activeSigs,
            (((sys.Z : ℝ) / (B.Nsig σ : ℝ)) ^ (mult * B.Nsig σ)) ≠ 0 := fun σ hσ =>
          (pow_pos (div_pos hZ_pos
            (Nat.cast_pos.mpr (Nat.mul_pos (sys.hC_pos σ hσ) (sys.hV_pos σ hσ)))) _).ne'
        rw [Real.log_prod hne_term, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ hσ => ?_
        rw [Real.log_pow]
        have hinv : (sys.Z : ℝ) / (B.Nsig σ : ℝ) = (lam σ)⁻¹ := by
          dsimp [lam]; rw [inv_div]
        rw [hinv, Real.log_inv]
        dsimp [lam]
        push_cast
        field_simp [hZ_pos.ne']
      have hrhs : Real.log ((sys.activeSigs.card : ℝ) ^ (mult * sys.Z)) =
          ((mult * sys.Z : ℕ) : ℝ) * Real.log (sys.activeSigs.card : ℝ) := by
        rw [Real.log_pow]
      rw [hlhs, hrhs]
      exact mul_le_mul_of_nonneg_left hent hW_pos.le
    have hlhs_pos : 0 < ∏ σ ∈ sys.activeSigs, ((sys.Z : ℝ) / (B.Nsig σ : ℝ)) ^ (mult * B.Nsig σ) :=
      Finset.prod_pos fun σ hσ => pow_pos (div_pos hZ_pos
        (Nat.cast_pos.mpr (Nat.mul_pos (sys.hC_pos σ hσ) (sys.hV_pos σ hσ)))) _
    have hrhs_pos : 0 < (sys.activeSigs.card : ℝ) ^ (mult * sys.Z) :=
      pow_pos (Nat.cast_pos.mpr sys.hactive_nonempty.card_pos) _
    exact (Real.log_le_log_iff hlhs_pos hrhs_pos).mp hlog_le
  have h1_nn : 0 ≤ ∏ σ ∈ sys.activeSigs, ((sys.Z : ℝ) / (B.Nsig σ : ℝ)) ^ (mult * B.Nsig σ) :=
    Finset.prod_nonneg fun σ _ => pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
  calc (∏ σ ∈ sys.activeSigs, ((sys.Z : ℝ) / (B.Nsig σ : ℝ)) ^ (mult * B.Nsig σ)) *
        (∏ s : Typ, ((sys.B s : ℝ) / (B.B_pool s.1 : ℝ)) ^ (mult * sys.B s))
      ≤ (∏ σ ∈ sys.activeSigs, ((sys.Z : ℝ) / (B.Nsig σ : ℝ)) ^ (mult * B.Nsig σ)) * 1 :=
        mul_le_mul_of_nonneg_left h2 h1_nn
    _ = ∏ σ ∈ sys.activeSigs, ((sys.Z : ℝ) / (B.Nsig σ : ℝ)) ^ (mult * B.Nsig σ) := mul_one _
    _ ≤ (sys.activeSigs.card : ℝ) ^ (mult * sys.Z) := h1

/-- Leaf per-copy local weight lower bound:
    `A_pow ≥ (ρ / |activeSigs|) ^ (mult * Z)`! -/
theorem leaf_A_ge_rho_div_card_pow (sys : CertifiedBilateralSystem) {mult : ℕ} (hmult : 0 < mult) :
    let B := sys.toBilateralSystem
    (∏ σ ∈ sys.activeSigs, ((B.sigV σ : ℝ) / sys.G6) ^ (mult * sys.C_sig σ * B.sigV σ)) /
    (∏ s : Typ, (sys.x s) ^ (mult * sys.B s)) ≥
    (sys.ρ / (sys.activeSigs.card : ℝ)) ^ (mult * sys.Z) := by
  intro B
  have hAB := node_AB_ge_rho_pow sys mult
  have hB_le := batchB_pow_le_card_pow sys hmult
  have hB_pos : 0 < B.batchB_pow mult := by
    unfold BilateralSystem.batchB_pow
    apply mul_pos
    · exact Finset.prod_pos fun σ hσ => pow_pos (div_pos (Nat.cast_pos.mpr sys.hZ_pos)
        (Nat.cast_pos.mpr (Nat.mul_pos (sys.hC_pos σ hσ) (sys.hV_pos σ hσ)))) _
    · exact Finset.prod_pos fun s _ => pow_pos (div_pos (Nat.cast_pos.mpr (sys.hB_pos s))
        (Nat.cast_pos.mpr (B.B_pool_pos s.1))) _
  have hcard_pos : (0 : ℝ) < (sys.activeSigs.card : ℝ) ^ (mult * sys.Z) :=
    pow_pos (Nat.cast_pos.mpr sys.hactive_nonempty.card_pos) _
  have hA_nn : 0 ≤ (∏ σ ∈ sys.activeSigs, ((B.sigV σ : ℝ) / sys.G6) ^ (mult * sys.C_sig σ * B.sigV σ)) /
      (∏ s : Typ, (sys.x s) ^ (mult * sys.B s)) :=
    div_nonneg (Finset.prod_nonneg fun _ _ => pow_nonneg (div_nonneg (Nat.cast_nonneg _) sys.hG6_pos.le) _)
      (Finset.prod_nonneg fun s _ => pow_nonneg (sys.hx_pos s).le _)
  rw [ge_iff_le, div_pow, div_le_iff₀ hcard_pos]
  calc sys.ρ ^ (mult * sys.Z)
      ≤ ((∏ σ ∈ sys.activeSigs, ((B.sigV σ : ℝ) / sys.G6) ^ (mult * sys.C_sig σ * B.sigV σ)) /
          (∏ s : Typ, (sys.x s) ^ (mult * sys.B s))) * B.batchB_pow mult := hAB
    _ ≤ ((∏ σ ∈ sys.activeSigs, ((B.sigV σ : ℝ) / sys.G6) ^ (mult * sys.C_sig σ * B.sigV σ)) /
          (∏ s : Typ, (sys.x s) ^ (mult * sys.B s))) *
        (sys.activeSigs.card : ℝ) ^ (mult * sys.Z) := mul_le_mul_of_nonneg_left hB_le hA_nn

end C9aShannon
