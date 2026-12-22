module

public import C9a.BilateralSpec

@[expose] public section

namespace C9aShannon

/-!
# Single-Copy & Local-Node Completion (`C9a/BilateralCopy.lean`)

Proves:
1. Exact probability factorization `sum_pi_prob_eq_prod_subset` for independent scheduled
   instructions (unused instructions sum to `1`).
2. Unified `CopyChoice` and the three copy-level alignment lemmas:
   - `copy_first_sup_agree` (first supply location, policy, and scheduled pool agree before children),
   - `copy_second_sup_agree` (second supply location, policy, and scheduled pool agree after first role),
   - `copy_eq_of_sup_eq` (equality of all rows, alternatives, joint words, and remaining words once
     supply tags and words agree).
3. Exact single-copy expected weight identity (`singleCopy_expected_weight`) and the exact
   multi-copy local completion lower bound (`node_local_completion_bound`).
-/

/-- Reserved parent rank address per child copy in each pool (`|ParSlot| = 2 × 3 × 192 × 3 = 3456`). -/
abbrev ParSlot := Bool × Slot × Pol × Fin 3

lemma card_parSlot : Fintype.card ParSlot = 3456 := by
  simp [ParSlot]

/-- Generic probability factorization on a finite product space `∀ i : I, V i`:
    summing `∏ i, p i (f i)` over all `f` matching `target` on `U ⊆ I` equals
    `∏ i ∈ U.attach, p i.1 (target i.1 i.2)` when every marginal sums to `1`. -/
theorem sum_pi_prob_eq_prod_subset {I : Type*} [Fintype I] [DecidableEq I]
    (V : I → Type*) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (p : ∀ i, V i → ℝ) (hsum : ∀ i, ∑ v : V i, p i v = 1)
    (U : Finset I) (target : ∀ i ∈ U, V i) :
    (∑ f : (∀ i, V i),
      if ∀ i (hi : i ∈ U), f i = target i hi then ∏ i : I, p i (f i) else 0) =
    ∏ i ∈ U.attach, p i.1 (target i.1 i.2) := by
  classical
  -- Split `∀ i : I, V i` via `Equiv.piEquivPiSubtypeProd` into `(∀ i : U, V i) × (∀ i : Uᶜ, V i)`.
  let e : (∀ i : I, V i) ≃ (∀ i : {i // i ∈ U}, V i.1) × (∀ i : {i // i ∉ U}, V i.1) :=
    Equiv.piEquivPiSubtypeProd (fun i => i ∈ U) V
  rw [← Equiv.sum_comp e.symm]
  rw [Fintype.sum_prod_type]
  let t0 : ∀ i : {i // i ∈ U}, V i.1 := fun i => target i.1 i.2
  have hcond : ∀ (f1 : ∀ i : {i // i ∈ U}, V i.1) (f2 : ∀ i : {i // i ∉ U}, V i.1),
      (∀ i (hi : i ∈ U), e.symm (f1, f2) i = target i hi) ↔ f1 = t0 := by
    intro f1 f2
    constructor
    · intro h
      funext ⟨i, hi⟩
      have hi' := h i hi
      simp only [e, Equiv.piEquivPiSubtypeProd_symm_apply] at hi'
      split at hi'
      · exact hi'
      · next hno => exact absurd hi hno
    · rintro rfl i hi
      simp only [e, t0, Equiv.piEquivPiSubtypeProd_symm_apply]
      split
      · rfl
      · next hno => exact absurd hi hno
  have hprod : ∀ (f1 : ∀ i : {i // i ∈ U}, V i.1) (f2 : ∀ i : {i // i ∉ U}, V i.1),
      (∏ i : I, p i (e.symm (f1, f2) i)) =
        (∏ i : {i // i ∈ U}, p i.1 (f1 i)) * (∏ i : {i // i ∉ U}, p i.1 (f2 i)) := by
    intro f1 f2
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ U) (fun i => p i (e.symm (f1, f2) i))]
    congr 1
    · refine Finset.prod_congr (by ext x; simp) fun i _ => ?_
      simp [e, i.2]
    · refine Finset.prod_congr (by ext x; simp) fun i _ => ?_
      simp [e, i.2]
  simp_rw [hcond, hprod]
  trans (∑ f1 : (∀ i : {i // i ∈ U}, V i.1),
    if f1 = t0 then
      (∏ i : {i // i ∈ U}, p i.1 (f1 i)) *
      (∑ f2 : (∀ i : {i // i ∉ U}, V i.1), ∏ i : {i // i ∉ U}, p i.1 (f2 i))
    else 0)
  · refine Finset.sum_congr rfl fun f1 _ => ?_
    by_cases h1 : f1 = t0
    · simp only [h1, ite_true, ← Finset.mul_sum]
    · simp [h1]
  · rw [Finset.sum_ite_eq' Finset.univ t0]
    simp only [Finset.mem_univ, ite_true]
    have hrest : (∑ f2 : (∀ i : {i // i ∉ U}, V i.1), ∏ i : {i // i ∉ U}, p i.1 (f2 i)) = 1 := by
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun ⟨i, _⟩ _ => hsum i
    rw [hrest, mul_one]
    exact Finset.prod_congr (by ext x; simp) fun _ _ => rfl

namespace BilateralSystem

variable (sys : BilateralSystem)

/-- Supply policy subtype (`isSupPol g = true`). -/
abbrev SupPol := {g : Pol // sys.isSupPol g = true}

/-- Request policy subtype (`isSupPol g = false`). -/
abbrev ReqPol := {g : Pol // sys.isSupPol g = false}

/-- Independent instruction schedule for a single main copy (including correlated mode draws). -/
structure SingleCopySched where
  sup : Slot → sys.SupPol → Pool
  mode : sys.ModeClass → Option Pool
  req : Bool → Slot → (g : sys.ReqPol) → sys.ReqInstr g.1

def singleCopySchedEquiv :
    sys.SingleCopySched ≃
      ((Slot × sys.SupPol → Pool) ×
       (sys.ModeClass → Option Pool) ×
       (∀ a : Bool × Slot × sys.ReqPol, sys.ReqInstr a.2.2.1)) where
  toFun sc := (fun p => sc.sup p.1 p.2, sc.mode, fun a => sc.req a.1 a.2.1 a.2.2)
  invFun p := ⟨fun s g => p.1 (s, g), p.2.1, fun b s g => p.2.2 (b, s, g)⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype sys.SingleCopySched :=
  Fintype.ofEquiv _ sys.singleCopySchedEquiv.symm

instance : DecidableEq sys.SingleCopySched :=
  sys.singleCopySchedEquiv.decidableEq

/-- Conditional probability `P(mode c = ol | partner drew k)` (zero-division safe when `supProb = 0`). -/
noncomputable def modeCondProb (c : sys.ModeClass) (k : Pool) (ol : Option Pool) : ℝ :=
  if sys.supProb (sys.modePartner c) k = 0 then
    match ol with
    | none => 1
    | some _ => 0
  else
    match ol with
    | none => (sys.supProb (sys.modePartner c) k - ∑ l : Pool, sys.modeProb c k l) /
                sys.supProb (sys.modePartner c) k
    | some l => sys.modeProb c k l / sys.supProb (sys.modePartner c) k

lemma modeCondProb_nonneg (c : sys.ModeClass) (k : Pool) (ol : Option Pool) :
    0 ≤ sys.modeCondProb c k ol := by
  unfold modeCondProb
  split
  · cases ol <;> norm_num
  · next hne =>
    have hpos : 0 < sys.supProb (sys.modePartner c) k :=
      lt_of_le_of_ne (sys.supProb_nonneg _ _) (Ne.symm hne)
    cases ol with
    | none => exact div_nonneg (sub_nonneg.mpr (sys.modeProb_le c k)) hpos.le
    | some l => exact div_nonneg (sys.modeProb_nonneg c k l) hpos.le

lemma sum_modeCondProb (c : sys.ModeClass) (k : Pool) :
    ∑ ol : Option Pool, sys.modeCondProb c k ol = 1 := by
  rw [Fintype.sum_option]
  unfold modeCondProb
  split
  · simp
  · next hne =>
    rw [← Finset.sum_div, ← add_div]
    have hadd : (sys.supProb (sys.modePartner c) k - ∑ l : Pool, sys.modeProb c k l) +
        ∑ l : Pool, sys.modeProb c k l = sys.supProb (sys.modePartner c) k := by ring
    rw [hadd, div_self hne]

lemma supProb_mul_modeCondProb_some (c : sys.ModeClass) (k l : Pool) :
    sys.supProb (sys.modePartner c) k * sys.modeCondProb c k (some l) = sys.modeProb c k l := by
  unfold modeCondProb
  split
  · next h0 =>
    rw [h0, zero_mul]
    have hle1 : sys.modeProb c k l ≤ ∑ l' : Pool, sys.modeProb c k l' :=
      Finset.single_le_sum (fun l' _ => sys.modeProb_nonneg c k l') (Finset.mem_univ l)
    have hle2 : ∑ l' : Pool, sys.modeProb c k l' ≤ 0 := h0 ▸ sys.modeProb_le c k
    exact (le_antisymm (le_trans hle1 hle2) (sys.modeProb_nonneg c k l)).symm
  · next hne =>
    exact mul_div_cancel₀ _ hne

lemma supProb_mul_modeCondProb_none (c : sys.ModeClass) (k : Pool) :
    sys.supProb (sys.modePartner c) k * sys.modeCondProb c k none =
    sys.supProb (sys.modePartner c) k - ∑ l : Pool, sys.modeProb c k l := by
  unfold modeCondProb
  split
  · next h0 =>
    rw [h0, zero_mul]
    have hle : ∑ l : Pool, sys.modeProb c k l ≤ 0 := h0 ▸ sys.modeProb_le c k
    have hnn : 0 ≤ ∑ l : Pool, sys.modeProb c k l :=
      Finset.sum_nonneg fun l _ => sys.modeProb_nonneg c k l
    linarith
  · next hne =>
    exact mul_div_cancel₀ _ hne

lemma supProb_mul_sum_modeCondProb_some (c : sys.ModeClass) (k : Pool) :
    sys.supProb (sys.modePartner c) k * (∑ l : Pool, sys.modeCondProb c k (some l)) =
    ∑ l : Pool, sys.modeProb c k l := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => sys.supProb_mul_modeCondProb_some c k l

lemma sum_supProb_mul_modeCondProb_none (c : sys.ModeClass) :
    (∑ k : Pool, sys.supProb (sys.modePartner c) k * sys.modeCondProb c k none) =
    1 - ∑ k : Pool, ∑ l : Pool, sys.modeProb c k l := by
  simp_rw [sys.supProb_mul_modeCondProb_none c]
  rw [Finset.sum_sub_distrib, sys.supProb_sum _ (sys.modePartner_isSup c)]

/-- Exact probability of a single-copy schedule `sc`. -/
noncomputable def singleCopyProb (sc : sys.SingleCopySched) : ℝ :=
  (∏ a : Slot × sys.SupPol, sys.supProb a.2.1 (sc.sup a.1 a.2)) *
  (∏ c : sys.ModeClass,
    sys.modeCondProb c (sc.sup (sys.modeSlot c) ⟨sys.modePartner c, sys.modePartner_isSup c⟩) (sc.mode c)) *
  (∏ a : Bool × Slot × sys.ReqPol, sys.reqProb a.2.2.1 (sc.req a.1 a.2.1 a.2.2))

lemma singleCopyProb_nonneg (sc : sys.SingleCopySched) : 0 ≤ sys.singleCopyProb sc := by
  unfold singleCopyProb
  exact mul_nonneg
    (mul_nonneg
      (Finset.prod_nonneg fun a _ => sys.supProb_nonneg _ _)
      (Finset.prod_nonneg fun c _ => sys.modeCondProb_nonneg _ _ _))
    (Finset.prod_nonneg fun a _ => sys.reqProb_nonneg _ _)

lemma sum_singleCopyProb : ∑ sc : sys.SingleCopySched, sys.singleCopyProb sc = 1 := by
  rw [← Equiv.sum_comp sys.singleCopySchedEquiv.symm, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have h1 : ∀ f : Slot × sys.SupPol → Pool,
      (∑ m : sys.ModeClass → Option Pool,
       ∑ g : (∀ a : Bool × Slot × sys.ReqPol, sys.ReqInstr a.2.2.1),
        sys.singleCopyProb (sys.singleCopySchedEquiv.symm (f, m, g))) =
      ∏ a : Slot × sys.SupPol, sys.supProb a.2.1 (f a) := by
    intro f
    have hreq : ∀ m : sys.ModeClass → Option Pool,
        (∑ g : (∀ a : Bool × Slot × sys.ReqPol, sys.ReqInstr a.2.2.1),
          sys.singleCopyProb (sys.singleCopySchedEquiv.symm (f, m, g))) =
        (∏ a : Slot × sys.SupPol, sys.supProb a.2.1 (f a)) *
        (∏ c : sys.ModeClass,
          sys.modeCondProb c (f (sys.modeSlot c, ⟨sys.modePartner c, sys.modePartner_isSup c⟩)) (m c)) := by
      intro m
      change (∑ g : (∀ a : Bool × Slot × sys.ReqPol, sys.ReqInstr a.2.2.1),
        ((∏ a : Slot × sys.SupPol, sys.supProb a.2.1 (f a)) *
         (∏ c : sys.ModeClass,
           sys.modeCondProb c (f (sys.modeSlot c, ⟨sys.modePartner c, sys.modePartner_isSup c⟩)) (m c))) *
        (∏ a : Bool × Slot × sys.ReqPol, sys.reqProb a.2.2.1 (g a))) = _
      rw [← Finset.mul_sum, ← Fintype.prod_sum]
      have hone : (∏ a : Bool × Slot × sys.ReqPol, ∑ inst : sys.ReqInstr a.2.2.1, sys.reqProb a.2.2.1 inst) = 1 :=
        Finset.prod_eq_one fun a _ => sys.reqProb_sum a.2.2.1 a.2.2.2
      rw [hone, mul_one]
    simp_rw [hreq]
    rw [← Finset.mul_sum, ← Fintype.prod_sum]
    have hmone : (∏ c : sys.ModeClass,
        ∑ ol : Option Pool, sys.modeCondProb c (f (sys.modeSlot c, ⟨sys.modePartner c, sys.modePartner_isSup c⟩)) ol) = 1 :=
      Finset.prod_eq_one fun c _ => sys.sum_modeCondProb c _
    rw [hmone, mul_one]
  simp_rw [h1]
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun a _ => sys.supProb_sum a.2.1 a.2.2

/-- Whether a schedule's mode draws satisfy a row's `ModeCond`. -/
def modeMatches {M : Type} (mode : M → Option Pool) : ModeCond M → Prop
  | .always => True
  | .off c => mode c = none
  | .on c => (mode c).isSome = true

lemma modeCompatible_of_modeMatches {M : Type} {mode : M → Option Pool}
    {mc₁ mc₂ : ModeCond M} (h₁ : modeMatches mode mc₁) (h₂ : modeMatches mode mc₂) :
    modeCompatible mc₁ mc₂ := by
  rintro ⟨c, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · simp [modeMatches] at h₁ h₂; rw [h₁] at h₂; simp at h₂
  · simp [modeMatches] at h₁ h₂; rw [h₂] at h₁; simp at h₁

/-- Scheduled pool for any supply source `(s, src)` under `sc`. -/
def supSrcPool (sc : sys.SingleCopySched) (s : Slot) : SupSrc sys.ModeClass → Pool
  | .inl g => if h : sys.isSupPol g = true then sc.sup s ⟨g, h⟩ else ⟨0, by omega⟩
  | .inr c => (sc.mode c).getD ⟨0, by omega⟩

/-- Legal supply words for a signature `σ : Sig18`. -/
abbrev SupWords (σ : Sig18) :=
  ∀ idx : Fin (sigToList σ).length,
    {w : Word5 (poolWidth ((sigToList σ).get idx).1) //
      sys.HasRole ((sigToList σ).get idx).1 ((sigToList σ).get idx).2 w}

/-- Complete choice for one main copy given signature `σ` and its supply words `supW`. -/
structure CopyChoice (σ : Sig18) (supW : sys.SupWords σ) where
  z : sys.Alt σ
  rL : sys.LeftRow (leftBlock (sys.altBp z))
  hrL : rL ∈ sys.leftTable (sys.altBp z) (sys.altMC z) (sys.altS z) (sys.altT z)
  rR : sys.RightRow (rightBlock (sys.altBp z))
  hrR : rR ∈ sys.rightTable (sys.altBp z) (sys.altT' z)
  remL : PartialWord CopyCoord
  hremL : remL ∈ sys.leftRemCode rL
  remR : PartialWord CopyCoord
  hremR : remR ∈ sys.rightRemCode rR
  hsupW : ∀ idx : Fin (sigToList σ).length,
    poolWidth ((sigToList σ).get idx).1 =
      sys.supSrcWidth ((sys.leftSupMarks rL).get
        (idx.cast (by
          have hc := sys.altCompat z
          unfold sigCompat at hc
          have h1 := congrArg List.length hc
          simp only [List.length_map] at h1
          have h2 := congrArg List.length (Finset.mem_filter.mp hrL).2.2.1
          simp only [List.length_map] at h2
          omega))).2.1
  jwL : ∀ idx : Fin (sys.altT z).length,
    JointWord (sys.reqParPools ((sys.altT z).get idx).1 (sys.altReqL z idx).1)
  hjwL : ∀ idx : Fin (sys.altT z).length,
    let slot := ((sys.leftReqCalls rL).get
      (idx.cast (by
        have h2 := congrArg List.length (Finset.mem_filter.mp hrL).2.2.2
        simp only [List.length_map] at h2; omega))).1
    let g := ((sys.altT z).get idx).1
    let c := ((sys.altT z).get idx).2
    let req := sys.altReqL z idx
    jwL idx ∈ sys.jointWords false slot g req.1 ∧
    sys.jointKind false slot (jwL idx) = c ∧
    sys.jointParRoles false slot (jwL idx) = req.2
  jwR : ∀ idx : Fin (sys.altT' z).length,
    JointWord (sys.reqParPools ((sys.altT' z).get idx).1 (sys.altReqR z idx).1)
  hjwR : ∀ idx : Fin (sys.altT' z).length,
    let slot := ((sys.rightReqCalls rR).get
      (idx.cast (by
        have h2 := congrArg List.length (Finset.mem_filter.mp hrR).2
        simp only [List.length_map] at h2; omega))).1
    let g := ((sys.altT' z).get idx).1
    let c := ((sys.altT' z).get idx).2
    let req := sys.altReqR z idx
    jwR idx ∈ sys.jointWords true slot g req.1 ∧
    sys.jointKind true slot (jwR idx) = c ∧
    sys.jointParRoles true slot (jwR idx) = req.2

variable {sys}

/-- Length equalities deduced from `hrL`, `hrR`, and `altCompat`. -/
lemma CopyChoice.len_sup {σ supW} (cc : sys.CopyChoice σ supW) :
    (sys.leftSupMarks cc.rL).length = (sigToList σ).length := by
  have hc := congrArg List.length (sys.altCompat cc.z)
  have h2 := congrArg List.length (Finset.mem_filter.mp cc.hrL).2.2.1
  simp only [List.length_map] at hc h2
  omega

lemma CopyChoice.len_reqL {σ supW} (cc : sys.CopyChoice σ supW) :
    (sys.leftReqCalls cc.rL).length = (sys.altT cc.z).length := by
  have h2 := congrArg List.length (Finset.mem_filter.mp cc.hrL).2.2.2
  simp only [List.length_map] at h2
  exact h2

lemma CopyChoice.len_reqR {σ supW} (cc : sys.CopyChoice σ supW) :
    (sys.rightReqCalls cc.rR).length = (sys.altT' cc.z).length := by
  have h2 := congrArg List.length (Finset.mem_filter.mp cc.hrR).2
  simp only [List.length_map] at h2
  exact h2

lemma CopyChoice.sup_role_eq {σ supW} (cc : sys.CopyChoice σ supW)
    (idx : Fin (sys.leftSupMarks cc.rL).length) :
    ((sys.leftSupMarks cc.rL).get idx).2.2 = ((sigToList σ).get (idx.cast cc.len_sup)).2 := by
  have hc := sys.altCompat cc.z
  unfold sigCompat at hc
  have hS := (Finset.mem_filter.mp cc.hrL).2.2.1
  have h1 : ((sigToList σ).map Prod.snd)[idx.val]? = ((sys.altS cc.z).map Prod.snd)[idx.val]? := by
    rw [hc]
  have h2 : (((sys.leftSupMarks cc.rL).map Prod.snd).map Prod.snd)[idx.val]? =
      ((sys.altS cc.z).map Prod.snd)[idx.val]? := by rw [hS]
  rw [← h2] at h1
  have hlen := cc.len_sup
  have hlt1 : idx.val < (sigToList σ).length := hlen ▸ idx.isLt
  have hlt2 : idx.val < (sys.leftSupMarks cc.rL).length := idx.isLt
  simp [hlt1, hlt2] at h1
  exact h1.symm

lemma CopyChoice.reqL_snd_eq {σ supW} (cc : sys.CopyChoice σ supW)
    (idx : Fin (sys.leftReqCalls cc.rL).length) :
    ((sys.leftReqCalls cc.rL).get idx).2 = (sys.altT cc.z).get (idx.cast cc.len_reqL) := by
  have hT := (Finset.mem_filter.mp cc.hrL).2.2.2
  have h1 : ((sys.leftReqCalls cc.rL).map Prod.snd)[idx.val]? = (sys.altT cc.z)[idx.val]? := by
    rw [hT]
  have hlen := cc.len_reqL
  have hlt1 : idx.val < (sys.leftReqCalls cc.rL).length := idx.isLt
  have hlt2 : idx.val < (sys.altT cc.z).length := hlen ▸ idx.isLt
  simp [hlt1, hlt2] at h1
  exact h1

lemma CopyChoice.reqR_snd_eq {σ supW} (cc : sys.CopyChoice σ supW)
    (idx : Fin (sys.rightReqCalls cc.rR).length) :
    ((sys.rightReqCalls cc.rR).get idx).2 = (sys.altT' cc.z).get (idx.cast cc.len_reqR) := by
  have hT := (Finset.mem_filter.mp cc.hrR).2
  have h1 : ((sys.rightReqCalls cc.rR).map Prod.snd)[idx.val]? = (sys.altT' cc.z)[idx.val]? := by
    rw [hT]
  have hlen := cc.len_reqR
  have hlt1 : idx.val < (sys.rightReqCalls cc.rR).length := idx.isLt
  have hlt2 : idx.val < (sys.altT' cc.z).length := hlen ▸ idx.isLt
  simp [hlt1, hlt2] at h1
  exact h1

/-- Left-side assembled partial word on `CopyCoord` for `cc`. -/
def CopyChoice.leftWord {σ supW} (cc : sys.CopyChoice σ supW) : PartialWord CopyCoord :=
  let supList : List (PartialWord CopyCoord) :=
    List.ofFn fun idx : Fin (sys.leftSupMarks cc.rL).length =>
      embedSlotPrefix false ((sys.leftSupMarks cc.rL).get idx).1
        (by
          have hw := cc.hsupW (idx.cast cc.len_sup)
          have hpol := sys.leftSupMarks_width_le cc.rL idx
          have hcast : ((idx.cast cc.len_sup).cast cc.len_sup.symm) = idx := by ext; rfl
          rw [hw]; simpa [hcast] using hpol)
        (supW (idx.cast cc.len_sup)).1
  let reqList : List (PartialWord CopyCoord) :=
    List.ofFn fun idx : Fin (sys.altT cc.z).length => (cc.jwL idx).loc
  mergePWList (cc.remL :: (supList ++ reqList))

/-- Right-side assembled partial word on `CopyCoord` for `cc`. -/
def CopyChoice.rightWord {σ supW} (cc : sys.CopyChoice σ supW) : PartialWord CopyCoord :=
  let reqList : List (PartialWord CopyCoord) :=
    List.ofFn fun idx : Fin (sys.altT' cc.z).length => (cc.jwR idx).loc
  mergePWList (cc.remR :: reqList)

/-- Full main-copy partial word on `CopyCoord`. -/
def CopyChoice.word {σ supW} (cc : sys.CopyChoice σ supW) : PartialWord CopyCoord :=
  mergePW cc.leftWord cc.rightWord

/-- Whether `cc` matches the single-copy instruction schedule `sc` at every mode, supply, and request mark. -/
def CopyChoice.matchesSched {σ supW} (cc : sys.CopyChoice σ supW) (sc : sys.SingleCopySched) : Prop :=
  modeMatches sc.mode (sys.leftModeCond cc.rL) ∧
  (∀ idx : Fin (sys.leftSupMarks cc.rL).length,
    let tag := (sys.leftSupMarks cc.rL).get idx
    let k := ((sigToList σ).get (idx.cast cc.len_sup)).1
    match hsrc : tag.2.1 with
    | .inl g =>
      sc.sup tag.1 ⟨g, by
        have hp := sys.leftSupMarks_pol cc.rL tag (List.get_mem _ idx)
        rw [hsrc] at hp; exact hp.1⟩ = k
    | .inr c => sc.mode c = some k) ∧
  (∀ idx : Fin (sys.altT cc.z).length,
    let rc := (sys.leftReqCalls cc.rL).get (idx.cast cc.len_reqL.symm)
    let hpol : sys.isSupPol rc.2.1 = false := sys.leftReqCalls_pol cc.rL rc (List.get_mem _ _)
    HEq (sc.req false rc.1 ⟨rc.2.1, hpol⟩) (sys.altReqL cc.z idx).1) ∧
  (∀ idx : Fin (sys.altT' cc.z).length,
    let rc := (sys.rightReqCalls cc.rR).get (idx.cast cc.len_reqR.symm)
    let hpol : sys.isSupPol rc.2.1 = false := sys.rightReqCalls_pol cc.rR rc (List.get_mem _ _)
    HEq (sc.req true rc.1 ⟨rc.2.1, hpol⟩) (sys.altReqR cc.z idx).1)

lemma CopyChoice.matchesSched_supSrcPool {σ supW} {sc : sys.SingleCopySched}
    (cc : sys.CopyChoice σ supW) (hm : cc.matchesSched sc)
    (idx : Fin (sys.leftSupMarks cc.rL).length) :
    sys.supSrcPool sc ((sys.leftSupMarks cc.rL).get idx).1 ((sys.leftSupMarks cc.rL).get idx).2.1 =
    ((sigToList σ).get (idx.cast cc.len_sup)).1 := by
  have hmi := hm.2.1 idx
  dsimp only at hmi
  split at hmi
  · rename_i g hsrc
    have hp := sys.leftSupMarks_pol cc.rL _ (List.get_mem _ idx)
    rw [hsrc] at hp ⊢
    dsimp only [supSrcPool] at hp ⊢
    rw [dite_eq_left_of_eq_true (eq_true hp.1)]
    exact hmi
  · rename_i c hsrc
    rw [hsrc]
    dsimp only [supSrcPool]
    rw [hmi]
    rfl

/-- Transport a `Word5 (poolWidth k₁)` across a pool equality `k₁ = k₂`. -/
def castWord5 {k₁ k₂ : Pool} (h : k₁ = k₂) (w : Word5 (poolWidth k₁)) : Word5 (poolWidth k₂) := by
  subst h; exact w

lemma castWord5_emptyPW {k₁ k₂ : Pool} (h : k₁ = k₂) :
    castWord5 h (emptyPW (Fin (poolWidth k₁) × Fin 5)) = emptyPW (Fin (poolWidth k₂) × Fin 5) := by
  subst h; rfl

/-- Parent entry written by copy `cc` into pool `k` at reserved slot `(side, slot, g, eIdx)`, if any. -/
noncomputable def CopyChoice.parEntry {σ supW} (cc : sys.CopyChoice σ supW)
    (k : Pool) (ps : ParSlot) : Option (Role × Word5 (poolWidth k)) := by
  classical
  rcases ps with ⟨side, slot, g, eIdx⟩
  cases side with
  | false =>
    exact if h : ∃ idx : Fin (sys.altT cc.z).length,
        ((sys.leftReqCalls cc.rL).get (idx.cast cc.len_reqL.symm)).1 = slot ∧
        ((sys.altT cc.z).get idx).1 = g then
      let idx := Classical.choose h
      let req := sys.altReqL cc.z idx
      let pools := sys.reqParPools ((sys.altT cc.z).get idx).1 req.1
      if hlt : eIdx.val < pools.length then
        if hk : pools.get ⟨eIdx.val, hlt⟩ = k then
          (req.2 ⟨eIdx.val, hlt⟩).map fun a => (a, castWord5 hk ((cc.jwL idx).par ⟨eIdx.val, hlt⟩))
        else none
      else none
    else none
  | true =>
    exact if h : ∃ idx : Fin (sys.altT' cc.z).length,
        ((sys.rightReqCalls cc.rR).get (idx.cast cc.len_reqR.symm)).1 = slot ∧
        ((sys.altT' cc.z).get idx).1 = g then
      let idx := Classical.choose h
      let req := sys.altReqR cc.z idx
      let pools := sys.reqParPools ((sys.altT' cc.z).get idx).1 req.1
      if hlt : eIdx.val < pools.length then
        if hk : pools.get ⟨eIdx.val, hlt⟩ = k then
          (req.2 ⟨eIdx.val, hlt⟩).map fun a => (a, castWord5 hk ((cc.jwR idx).par ⟨eIdx.val, hlt⟩))
        else none
      else none
    else none

/-- Two copies separate in their parent entries if some `(k, ps)` receives separated words in both. -/
def CopyParSeparated {σ₁ supW₁ σ₂ supW₂}
    (cc₁ : sys.CopyChoice σ₁ supW₁) (cc₂ : sys.CopyChoice σ₂ supW₂) : Prop :=
  ∃ (k : Pool) (ps : ParSlot) (a₁ a₂ : Role) (w₁ w₂ : Word5 (poolWidth k)),
    cc₁.parEntry k ps = some (a₁, w₁) ∧
    cc₂.parEntry k ps = some (a₂, w₂) ∧
    PWSeparated w₁ w₂

/-- Own + parent specified letter count of copy `cc` (everything charged to this copy). -/
def CopyChoice.ownAndParSpec {σ supW} (cc : sys.CopyChoice σ supW) : ℕ :=
  specCount cc.remL + specCount cc.remR +
  (∑ idx : Fin (sys.altT cc.z).length, jointSpecCount (cc.jwL idx)) +
  (∑ idx : Fin (sys.altT' cc.z).length, jointSpecCount (cc.jwR idx))

/-- Support-disjointness of `cc.leftWord` and `cc.rightWord`. -/
lemma CopyChoice.left_right_disjoint {σ supW} (cc : sys.CopyChoice σ supW) :
    SupportDisjoint cc.leftWord cc.rightWord := by
  have hsideL : ∀ c : CopyCoord, (cc.leftWord c).isSome → c.side = false := by
    intro c hc
    -- Every piece in leftWord lives on side = false
    have hmem : ∀ (ws : List (PartialWord CopyCoord)),
        (∀ w ∈ ws, ∀ x, (w x).isSome → x.side = false) →
        ∀ x, (mergePWList ws x).isSome → x.side = false := by
      intro ws hws
      induction ws with
      | nil => intro x hx; simp [mergePWList, emptyPW] at hx
      | cons w ws ih =>
        intro x hx
        simp only [mergePWList, mergePW_isSome_iff] at hx
        rcases hx with h1 | h2
        · exact hws w (List.Mem.head _) x h1
        · exact ih (fun u hu => hws u (List.Mem.tail _ hu)) x h2
    apply hmem _ _ c hc
    intro w hw x hx
    cases hw with
    | head => exact sys.leftRemCode_side cc.rL cc.remL cc.hremL x hx
    | tail _ htail =>
      rcases List.mem_append.mp htail with hsup | hreq
      · rcases List.mem_ofFn.mp hsup with ⟨idx, rfl⟩
        cases x with
        | slot b s g j =>
          simp only [embedSlotPrefix] at hx
          split at hx
          · next h => exact h.1
          · simp at hx
        | reqPriv _ _ _ _ _ => simp [embedSlotPrefix] at hx
        | closedPriv _ _ _ _ => simp [embedSlotPrefix] at hx
      · rcases List.mem_ofFn.mp hreq with ⟨idx, rfl⟩
        exact sys.jointWords_side false _ _ _ (cc.jwL idx) (cc.hjwL idx).1 x hx
  have hsideR : ∀ c : CopyCoord, (cc.rightWord c).isSome → c.side = true := by
    intro c hc
    have hmem : ∀ (ws : List (PartialWord CopyCoord)),
        (∀ w ∈ ws, ∀ x, (w x).isSome → x.side = true) →
        ∀ x, (mergePWList ws x).isSome → x.side = true := by
      intro ws hws
      induction ws with
      | nil => intro x hx; simp [mergePWList, emptyPW] at hx
      | cons w ws ih =>
        intro x hx
        simp only [mergePWList, mergePW_isSome_iff] at hx
        rcases hx with h1 | h2
        · exact hws w (List.Mem.head _) x h1
        · exact ih (fun u hu => hws u (List.Mem.tail _ hu)) x h2
    apply hmem _ _ c hc
    intro w hw x hx
    cases hw with
    | head => exact sys.rightRemCode_side cc.rR cc.remR cc.hremR x hx
    | tail _ htail =>
      rcases List.mem_ofFn.mp htail with ⟨idx, rfl⟩
      exact sys.jointWords_side true _ _ _ (cc.jwR idx) (cc.hjwR idx).1 x hx
  exact supportDisjoint_of_side hsideL hsideR

/-- Helper to transport a `JointWord` across a policy equality without dependent `cases`. -/
def castJointWord {g₁ g₂ : Pol} (h : g₁ = g₂) (inst : sys.ReqInstr g₂)
    (w : JointWord (sys.reqParPools g₂ inst)) :
    JointWord (sys.reqParPools g₁ (h ▸ inst)) := by
  subst h; exact w

lemma castJointWord_loc {g₁ g₂ : Pol} (h : g₁ = g₂) (inst : sys.ReqInstr g₂)
    (w : JointWord (sys.reqParPools g₂ inst)) :
    (sys.castJointWord h inst w).loc = w.loc := by
  subst h; rfl

lemma castJointWord_mem {side slot g₁ g₂} (h : g₁ = g₂) (inst : sys.ReqInstr g₂)
    {w : JointWord (sys.reqParPools g₂ inst)} (hw : w ∈ sys.jointWords side slot g₂ inst) :
    sys.castJointWord h inst w ∈ sys.jointWords side slot g₁ (h ▸ inst) := by
  subst h; exact hw

lemma castJointWord_kind {side slot g₁ g₂} (h : g₁ = g₂) (inst : sys.ReqInstr g₂)
    (w : JointWord (sys.reqParPools g₂ inst)) :
    sys.jointKind side slot (sys.castJointWord h inst w) = sys.jointKind side slot w := by
  subst h; rfl

/-- Exact `leftWord` pairwise support-disjointness from `sys.left_pieces_disjoint`. -/
lemma CopyChoice.left_pieces_pw {σ supW} (cc : sys.CopyChoice σ supW) :
    (cc.remL ::
      ((List.ofFn fun idx : Fin (sys.leftSupMarks cc.rL).length =>
          embedSlotPrefix false ((sys.leftSupMarks cc.rL).get idx).1
            (by
              have hw := cc.hsupW (idx.cast cc.len_sup)
              have hpol := sys.leftSupMarks_width_le cc.rL idx
              have hcast : ((idx.cast cc.len_sup).cast cc.len_sup.symm) = idx := by ext; rfl
              rw [hw]; simpa [hcast] using hpol)
            (supW (idx.cast cc.len_sup)).1) ++
       (List.ofFn fun idx : Fin (sys.altT cc.z).length => (cc.jwL idx).loc))).Pairwise
      SupportDisjoint := by
  let sp : Fin (sys.leftSupMarks cc.rL).length → Pool :=
    fun idx => ((sigToList σ).get (idx.cast cc.len_sup)).1
  have hspW : ∀ idx, poolWidth (sp idx) = sys.supSrcWidth ((sys.leftSupMarks cc.rL).get idx).2.1 := by
    intro idx
    have hw := cc.hsupW (idx.cast cc.len_sup)
    have hcast : ((idx.cast cc.len_sup).cast cc.len_sup.symm) = idx := by ext; rfl
    simpa [sp, hcast] using hw
  let sw : ∀ idx, Word5 (poolWidth (sp idx)) := fun idx => (supW (idx.cast cc.len_sup)).1
  let ri : ∀ idx : Fin (sys.leftReqCalls cc.rL).length,
      sys.ReqInstr ((sys.leftReqCalls cc.rL).get idx).2.1 := fun idx =>
    (congrArg Prod.fst (cc.reqL_snd_eq idx)).symm ▸ (sys.altReqL cc.z (idx.cast cc.len_reqL)).1
  let rwL : ∀ idx : Fin (sys.leftReqCalls cc.rL).length,
      JointWord (sys.reqParPools ((sys.leftReqCalls cc.rL).get idx).2.1 (ri idx)) := fun idx =>
    sys.castJointWord (congrArg Prod.fst (cc.reqL_snd_eq idx))
      (sys.altReqL cc.z (idx.cast cc.len_reqL)).1 (cc.jwL (idx.cast cc.len_reqL))
  have hrw_mem : ∀ idx : Fin (sys.leftReqCalls cc.rL).length,
      rwL idx ∈ sys.jointWords false ((sys.leftReqCalls cc.rL).get idx).1
        ((sys.leftReqCalls cc.rL).get idx).2.1 (ri idx) := by
    intro idx
    have hcast : ((idx.cast cc.len_reqL).cast cc.len_reqL.symm) = idx := by ext; rfl
    have hj := (cc.hjwL (idx.cast cc.len_reqL)).1
    rw [hcast] at hj
    exact sys.castJointWord_mem (congrArg Prod.fst (cc.reqL_snd_eq idx)) _ hj
  have hdisj := sys.left_pieces_disjoint cc.rL cc.remL cc.hremL sp hspW sw ri rwL hrw_mem
  have hreq_eq : (List.ofFn fun idx : Fin (sys.leftReqCalls cc.rL).length => (rwL idx).loc) =
      (List.ofFn fun idx : Fin (sys.altT cc.z).length => (cc.jwL idx).loc) := by
    apply List.ext_getElem
    · simp [cc.len_reqL]
    · intro n h1 h2
      simp only [List.getElem_ofFn, rwL, castJointWord_loc]
      rfl
  rw [hreq_eq] at hdisj
  exact hdisj

/-- Exact `rightWord` pairwise support-disjointness from `sys.right_pieces_disjoint`. -/
lemma CopyChoice.right_pieces_pw {σ supW} (cc : sys.CopyChoice σ supW) :
    (cc.remR :: List.ofFn fun idx : Fin (sys.altT' cc.z).length => (cc.jwR idx).loc).Pairwise
      SupportDisjoint := by
  let ri : ∀ idx : Fin (sys.rightReqCalls cc.rR).length,
      sys.ReqInstr ((sys.rightReqCalls cc.rR).get idx).2.1 := fun idx =>
    (congrArg Prod.fst (cc.reqR_snd_eq idx)).symm ▸ (sys.altReqR cc.z (idx.cast cc.len_reqR)).1
  let rwR : ∀ idx : Fin (sys.rightReqCalls cc.rR).length,
      JointWord (sys.reqParPools ((sys.rightReqCalls cc.rR).get idx).2.1 (ri idx)) := fun idx =>
    sys.castJointWord (congrArg Prod.fst (cc.reqR_snd_eq idx))
      (sys.altReqR cc.z (idx.cast cc.len_reqR)).1 (cc.jwR (idx.cast cc.len_reqR))
  have hrw_mem : ∀ idx : Fin (sys.rightReqCalls cc.rR).length,
      rwR idx ∈ sys.jointWords true ((sys.rightReqCalls cc.rR).get idx).1
        ((sys.rightReqCalls cc.rR).get idx).2.1 (ri idx) := by
    intro idx
    have hcast : ((idx.cast cc.len_reqR).cast cc.len_reqR.symm) = idx := by ext; rfl
    have hj := (cc.hjwR (idx.cast cc.len_reqR)).1
    rw [hcast] at hj
    exact sys.castJointWord_mem (congrArg Prod.fst (cc.reqR_snd_eq idx)) _ hj
  have hdisj := sys.right_pieces_disjoint cc.rR cc.remR cc.hremR ri rwR hrw_mem
  have hreq_eq : (List.ofFn fun idx : Fin (sys.rightReqCalls cc.rR).length => (rwR idx).loc) =
      (List.ofFn fun idx : Fin (sys.altT' cc.z).length => (cc.jwR idx).loc) := by
    apply List.ext_getElem
    · simp [cc.len_reqR]
    · intro n h1 h2
      simp only [List.getElem_ofFn, rwR, castJointWord_loc]
      rfl
  rw [hreq_eq] at hdisj
  exact hdisj

/-- Exact total parent specCount for `cc`. -/
noncomputable def CopyChoice.parSpec {σ supW} (cc : sys.CopyChoice σ supW) : ℕ :=
  ∑ k : Pool, ∑ ps : ParSlot,
    match cc.parEntry k ps with
    | some (_, w) => specCount w
    | none => 0

/-- Key `parEntry` lookup lemma on the left side (`side = false`). -/
lemma CopyChoice.parEntry_left_eq {σ supW} (cc : sys.CopyChoice σ supW)
    (idx : Fin (sys.altT cc.z).length)
    (e : Fin (sys.reqParPools ((sys.altT cc.z).get idx).1 (sys.altReqL cc.z idx).1).length) :
    let slot := ((sys.leftReqCalls cc.rL).get (idx.cast cc.len_reqL.symm)).1
    let g := ((sys.altT cc.z).get idx).1
    let pools := sys.reqParPools g (sys.altReqL cc.z idx).1
    let k := pools.get e
    let eFin3 : Fin 3 := ⟨e.val, lt_of_lt_of_le e.isLt (sys.reqParPools_len g _)⟩
    cc.parEntry k (false, slot, g, eFin3) =
      ((sys.altReqL cc.z idx).2 e).map fun a => (a, (cc.jwL idx).par e) := by
  classical
  intro slot g pools k eFin3
  have hex : ∃ i : Fin (sys.altT cc.z).length,
      ((sys.leftReqCalls cc.rL).get (i.cast cc.len_reqL.symm)).1 = slot ∧
      ((sys.altT cc.z).get i).1 = g := ⟨idx, rfl, rfl⟩
  have huniq : ∀ i : Fin (sys.altT cc.z).length,
      ((sys.leftReqCalls cc.rL).get (i.cast cc.len_reqL.symm)).1 = slot → i = idx := by
    intro i hi
    have hnodup := sys.leftReqCalls_nodup_slot cc.rL
    have hget := List.nodup_iff_injective_get.mp hnodup
    have hslotEq : ((sys.leftReqCalls cc.rL).map Prod.fst).get (i.cast (by simp [cc.len_reqL])) =
        ((sys.leftReqCalls cc.rL).map Prod.fst).get (idx.cast (by simp [cc.len_reqL])) := by
      simpa [slot] using hi
    have hfin := hget hslotEq
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  unfold parEntry
  dsimp only
  split
  · next hex' =>
    have hch : Classical.choose hex' = idx := huniq _ (Classical.choose_spec hex').1
    have aux : ∀ (i : Fin (sys.altT cc.z).length), i = idx →
        (if hlt : eFin3.val < (sys.reqParPools ((sys.altT cc.z).get i).1 (sys.altReqL cc.z i).1).length then
          if hk : (sys.reqParPools ((sys.altT cc.z).get i).1 (sys.altReqL cc.z i).1).get ⟨eFin3.val, hlt⟩ = k then
            ((sys.altReqL cc.z i).2 ⟨eFin3.val, hlt⟩).map fun a => (a, castWord5 hk ((cc.jwL i).par ⟨eFin3.val, hlt⟩))
          else none
        else none) = ((sys.altReqL cc.z idx).2 e).map fun a => (a, (cc.jwL idx).par e) := by
      rintro i rfl
      split
      · split
        · rfl
        · next hno => exact absurd rfl hno
      · next hno => exact absurd e.isLt hno
    exact aux _ hch
  · next hno => exact absurd hex hno

/-- Key `parEntry` lookup lemma on the right side (`side = true`). -/
lemma CopyChoice.parEntry_right_eq {σ supW} (cc : sys.CopyChoice σ supW)
    (idx : Fin (sys.altT' cc.z).length)
    (e : Fin (sys.reqParPools ((sys.altT' cc.z).get idx).1 (sys.altReqR cc.z idx).1).length) :
    let slot := ((sys.rightReqCalls cc.rR).get (idx.cast cc.len_reqR.symm)).1
    let g := ((sys.altT' cc.z).get idx).1
    let pools := sys.reqParPools g (sys.altReqR cc.z idx).1
    let k := pools.get e
    let eFin3 : Fin 3 := ⟨e.val, lt_of_lt_of_le e.isLt (sys.reqParPools_len g _)⟩
    cc.parEntry k (true, slot, g, eFin3) =
      ((sys.altReqR cc.z idx).2 e).map fun a => (a, (cc.jwR idx).par e) := by
  classical
  intro slot g pools k eFin3
  have hex : ∃ i : Fin (sys.altT' cc.z).length,
      ((sys.rightReqCalls cc.rR).get (i.cast cc.len_reqR.symm)).1 = slot ∧
      ((sys.altT' cc.z).get i).1 = g := ⟨idx, rfl, rfl⟩
  have huniq : ∀ i : Fin (sys.altT' cc.z).length,
      ((sys.rightReqCalls cc.rR).get (i.cast cc.len_reqR.symm)).1 = slot → i = idx := by
    intro i hi
    have hnodup := sys.rightReqCalls_nodup_slot cc.rR
    have hget := List.nodup_iff_injective_get.mp hnodup
    have hslotEq : ((sys.rightReqCalls cc.rR).map Prod.fst).get (i.cast (by simp [cc.len_reqR])) =
        ((sys.rightReqCalls cc.rR).map Prod.fst).get (idx.cast (by simp [cc.len_reqR])) := by
      simpa [slot] using hi
    have hfin := hget hslotEq
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  unfold parEntry
  dsimp only
  split
  · next hex' =>
    have hch : Classical.choose hex' = idx := huniq _ (Classical.choose_spec hex').1
    have aux : ∀ (i : Fin (sys.altT' cc.z).length), i = idx →
        (if hlt : eFin3.val < (sys.reqParPools ((sys.altT' cc.z).get i).1 (sys.altReqR cc.z i).1).length then
          if hk : (sys.reqParPools ((sys.altT' cc.z).get i).1 (sys.altReqR cc.z i).1).get ⟨eFin3.val, hlt⟩ = k then
            ((sys.altReqR cc.z i).2 ⟨eFin3.val, hlt⟩).map fun a => (a, castWord5 hk ((cc.jwR i).par ⟨eFin3.val, hlt⟩))
          else none
        else none) = ((sys.altReqR cc.z idx).2 e).map fun a => (a, (cc.jwR idx).par e) := by
      rintro i rfl
      split
      · split
        · rfl
        · next hno => exact absurd rfl hno
      · next hno => exact absurd e.isLt hno
    exact aux _ hch
  · next hno => exact absurd hex hno

/-- Helper: if two copies share a request call `(side, slot, g)` on the same schedule `sc`
    and their joint words are distinct, then either `cc₁.word` and `cc₂.word` separate
    OR `CopyParSeparated cc₁ cc₂` holds! -/
lemma CopyChoice.sep_of_joint_ne_left {σ₁ supW₁ σ₂ supW₂} {sc : sys.SingleCopySched}
    (cc₁ : sys.CopyChoice σ₁ supW₁) (cc₂ : sys.CopyChoice σ₂ supW₂)
    (hm₁ : cc₁.matchesSched sc) (hm₂ : cc₂.matchesSched sc)
    (i₁ : Fin (sys.altT cc₁.z).length) (i₂ : Fin (sys.altT cc₂.z).length)
    (hslot : ((sys.leftReqCalls cc₁.rL).get (i₁.cast cc₁.len_reqL.symm)).1 =
             ((sys.leftReqCalls cc₂.rL).get (i₂.cast cc₂.len_reqL.symm)).1)
    (hpol : ((sys.altT cc₁.z).get i₁).1 = ((sys.altT cc₂.z).get i₂).1)
    (hne : ¬ HEq (cc₁.jwL i₁) (cc₂.jwL i₂)) :
    PWSeparated cc₁.word cc₂.word ∨ CopyParSeparated cc₁ cc₂ := by
  have hinst₁ := hm₁.2.2.1 i₁
  have hinst₂ := hm₂.2.2.1 i₂
  have hpol1 := sys.leftReqCalls_pol cc₁.rL _ (List.get_mem _ (i₁.cast cc₁.len_reqL.symm))
  have hpol2 := sys.leftReqCalls_pol cc₂.rL _ (List.get_mem _ (i₂.cast cc₂.len_reqL.symm))
  have hg1 : ((sys.leftReqCalls cc₁.rL).get (i₁.cast cc₁.len_reqL.symm)).2.1 = ((sys.altT cc₁.z).get i₁).1 :=
    congrArg Prod.fst (cc₁.reqL_snd_eq _)
  have hg2 : ((sys.leftReqCalls cc₂.rL).get (i₂.cast cc₂.len_reqL.symm)).2.1 = ((sys.altT cc₂.z).get i₂).1 :=
    congrArg Prod.fst (cc₂.reqL_snd_eq _)
  have hreq_heq : HEq (sys.altReqL cc₁.z i₁).1 (sys.altReqL cc₂.z i₂).1 := by
    have hsc_eq : HEq
        (sc.req false ((sys.leftReqCalls cc₁.rL).get (i₁.cast cc₁.len_reqL.symm)).1
          ⟨((sys.leftReqCalls cc₁.rL).get (i₁.cast cc₁.len_reqL.symm)).2.1, hpol1⟩)
        (sc.req false ((sys.leftReqCalls cc₂.rL).get (i₂.cast cc₂.len_reqL.symm)).1
          ⟨((sys.leftReqCalls cc₂.rL).get (i₂.cast cc₂.len_reqL.symm)).2.1, hpol2⟩) := by
      have hg12 : ((sys.leftReqCalls cc₁.rL).get (i₁.cast cc₁.len_reqL.symm)).2.1 =
                  ((sys.leftReqCalls cc₂.rL).get (i₂.cast cc₂.len_reqL.symm)).2.1 := by
        rw [hg1, hpol, ← hg2]
      have hsub : (⟨((sys.leftReqCalls cc₁.rL).get (i₁.cast cc₁.len_reqL.symm)).2.1, hpol1⟩ : sys.ReqPol) =
                  ⟨((sys.leftReqCalls cc₂.rL).get (i₂.cast cc₂.len_reqL.symm)).2.1, hpol2⟩ :=
        Subtype.ext hg12
      rw [hslot, hsub]
    exact hinst₁.symm.trans (hsc_eq.trans hinst₂)
  have hmem1 := (cc₁.hjwL i₁).1
  have hmem2 := (cc₂.hjwL i₂).1
  have hsep : PWSeparated (cc₁.jwL i₁).loc (cc₂.jwL i₂).loc ∨
      ∃ e₁ : Fin (sys.reqParPools ((sys.altT cc₁.z).get i₁).1 (sys.altReqL cc₁.z i₁).1).length,
      ∃ e₂ : Fin (sys.reqParPools ((sys.altT cc₂.z).get i₂).1 (sys.altReqL cc₂.z i₂).1).length,
        e₁.val = e₂.val ∧
        (sys.reqParPools ((sys.altT cc₁.z).get i₁).1 (sys.altReqL cc₁.z i₁).1).get e₁ =
        (sys.reqParPools ((sys.altT cc₂.z).get i₂).1 (sys.altReqL cc₂.z i₂).1).get e₂ ∧
        ∀ (hk : (sys.reqParPools ((sys.altT cc₁.z).get i₁).1 (sys.altReqL cc₁.z i₁).1).get e₁ =
                (sys.reqParPools ((sys.altT cc₂.z).get i₂).1 (sys.altReqL cc₂.z i₂).1).get e₂),
          PWSeparated (castWord5 hk ((cc₁.jwL i₁).par e₁)) ((cc₂.jwL i₂).par e₂) := by
    have aux : ∀ (s₁ s₂ : Slot) (gA gB : Pol) (instA : sys.ReqInstr gA) (instB : sys.ReqInstr gB)
        (wA : JointWord (sys.reqParPools gA instA)) (wB : JointWord (sys.reqParPools gB instB)),
        s₁ = s₂ → gA = gB → HEq instA instB →
        wA ∈ sys.jointWords false s₁ gA instA →
        wB ∈ sys.jointWords false s₂ gB instB →
        ¬ HEq wA wB →
        PWSeparated wA.loc wB.loc ∨
        ∃ eA : Fin (sys.reqParPools gA instA).length,
        ∃ eB : Fin (sys.reqParPools gB instB).length,
          eA.val = eB.val ∧
          (sys.reqParPools gA instA).get eA = (sys.reqParPools gB instB).get eB ∧
          ∀ (hk : (sys.reqParPools gA instA).get eA = (sys.reqParPools gB instB).get eB),
            PWSeparated (castWord5 hk (wA.par eA)) (wB.par eB) := by
      rintro s₁ _ gA _ instA instB wA wB rfl rfl hI hmA hmB hneAB
      cases eq_of_heq hI
      have hne' : wA ≠ wB := fun h => hneAB (heq_of_eq h)
      rcases sys.jointWords_sep false s₁ gA instA wA hmA wB hmB hne' with hl | ⟨e, hp⟩
      · exact Or.inl hl
      · exact Or.inr ⟨e, e, rfl, rfl, fun _ => hp⟩
    exact aux _ _ _ _ _ _ (cc₁.jwL i₁) (cc₂.jwL i₂) hslot hpol hreq_heq hmem1 hmem2 hne
  rcases hsep with hloc | ⟨e₁, e₂, heval, hk, hpar⟩
  · left
    apply pwSeparated_mergePW_left
    rcases hloc with ⟨c, a, b, ha, hb, hna⟩
    have hm1 : (cc₁.jwL i₁).loc ∈ cc₁.remL ::
        ((List.ofFn fun idx : Fin (sys.leftSupMarks cc₁.rL).length =>
            embedSlotPrefix false ((sys.leftSupMarks cc₁.rL).get idx).1
              (by
                have hw := cc₁.hsupW (idx.cast cc₁.len_sup)
                have hpol := sys.leftSupMarks_width_le cc₁.rL idx
                have hcast : ((idx.cast cc₁.len_sup).cast cc₁.len_sup.symm) = idx := by ext; rfl
                rw [hw]; simpa [hcast] using hpol)
              (supW₁ (idx.cast cc₁.len_sup)).1) ++
         (List.ofFn fun idx : Fin (sys.altT cc₁.z).length => (cc₁.jwL idx).loc)) :=
      List.Mem.tail _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i₁, rfl⟩))
    have hm2 : (cc₂.jwL i₂).loc ∈ cc₂.remL ::
        ((List.ofFn fun idx : Fin (sys.leftSupMarks cc₂.rL).length =>
            embedSlotPrefix false ((sys.leftSupMarks cc₂.rL).get idx).1
              (by
                have hw := cc₂.hsupW (idx.cast cc₂.len_sup)
                have hpol := sys.leftSupMarks_width_le cc₂.rL idx
                have hcast : ((idx.cast cc₂.len_sup).cast cc₂.len_sup.symm) = idx := by ext; rfl
                rw [hw]; simpa [hcast] using hpol)
              (supW₂ (idx.cast cc₂.len_sup)).1) ++
         (List.ofFn fun idx : Fin (sys.altT cc₂.z).length => (cc₂.jwL idx).loc)) :=
      List.Mem.tail _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i₂, rfl⟩))
    exact ⟨c, a, b, mergePWList_eq_of_mem cc₁.left_pieces_pw hm1 ha,
           mergePWList_eq_of_mem cc₂.left_pieces_pw hm2 hb, hna⟩
  · right
    have hsp := hpar hk
    cases hr1 : (sys.altReqL cc₁.z i₁).2 e₁ with
    | none =>
      exfalso
      have hemp := sys.jointWords_parNone false _ _ _ _ (cc₁.hjwL i₁).1 e₁
        ((congrFun (cc₁.hjwL i₁).2.2 e₁).trans hr1)
      rw [hemp, castWord5_emptyPW] at hsp
      exact not_pwSeparated_emptyPW_left _ hsp
    | some a₁ =>
      cases hr2 : (sys.altReqL cc₂.z i₂).2 e₂ with
      | none =>
        exfalso
        have hemp := sys.jointWords_parNone false _ _ _ _ (cc₂.hjwL i₂).1 e₂
          ((congrFun (cc₂.hjwL i₂).2.2 e₂).trans hr2)
        rw [hemp] at hsp
        exact not_pwSeparated_emptyPW_right _ hsp
      | some a₂ =>
        let k := (sys.reqParPools ((sys.altT cc₂.z).get i₂).1 (sys.altReqL cc₂.z i₂).1).get e₂
        let eFin3 : Fin 3 := ⟨e₂.val, lt_of_lt_of_le e₂.isLt (sys.reqParPools_len _ _)⟩
        let ps : ParSlot := (false, ((sys.leftReqCalls cc₂.rL).get (i₂.cast cc₂.len_reqL.symm)).1,
          ((sys.altT cc₂.z).get i₂).1, eFin3)
        have hp1 := cc₁.parEntry_left_eq i₁ e₁
        have hp2 := cc₂.parEntry_left_eq i₂ e₂
        rw [hr1] at hp1; rw [hr2] at hp2
        simp only [Option.map_some] at hp1 hp2
        have heFin : (⟨e₁.val, lt_of_lt_of_le e₁.isLt (sys.reqParPools_len _ _)⟩ : Fin 3) = eFin3 :=
          Fin.ext heval
        have hps_eq : (false, ((sys.leftReqCalls cc₁.rL).get (i₁.cast cc₁.len_reqL.symm)).1,
            ((sys.altT cc₁.z).get i₁).1,
            (⟨e₁.val, lt_of_lt_of_le e₁.isLt (sys.reqParPools_len _ _)⟩ : Fin 3)) = ps :=
          Prod.ext rfl (Prod.ext hslot (Prod.ext hpol heFin))
        have hp1_tr : cc₁.parEntry k ps = some (a₁, castWord5 hk ((cc₁.jwL i₁).par e₁)) := by
          have aux_tr : ∀ (k₁ k₂ : Pool) (hk' : k₁ = k₂) (ps₁ ps₂ : ParSlot) (a : Role) (w : Word5 (poolWidth k₁)),
              ps₁ = ps₂ → cc₁.parEntry k₁ ps₁ = some (a, w) → cc₁.parEntry k₂ ps₂ = some (a, castWord5 hk' w) := by
            rintro k₁ _ rfl ps₁ _ a w rfl h; exact h
          exact aux_tr _ _ hk _ _ _ _ hps_eq hp1
        exact ⟨k, ps, a₁, a₂, castWord5 hk ((cc₁.jwL i₁).par e₁), (cc₂.jwL i₂).par e₂, hp1_tr, hp2, hsp⟩

/-- Symmetric helper on the right side (`side = true`). -/
lemma CopyChoice.sep_of_joint_ne_right {σ₁ supW₁ σ₂ supW₂} {sc : sys.SingleCopySched}
    (cc₁ : sys.CopyChoice σ₁ supW₁) (cc₂ : sys.CopyChoice σ₂ supW₂)
    (hm₁ : cc₁.matchesSched sc) (hm₂ : cc₂.matchesSched sc)
    (i₁ : Fin (sys.altT' cc₁.z).length) (i₂ : Fin (sys.altT' cc₂.z).length)
    (hslot : ((sys.rightReqCalls cc₁.rR).get (i₁.cast cc₁.len_reqR.symm)).1 =
             ((sys.rightReqCalls cc₂.rR).get (i₂.cast cc₂.len_reqR.symm)).1)
    (hpol : ((sys.altT' cc₁.z).get i₁).1 = ((sys.altT' cc₂.z).get i₂).1)
    (hne : ¬ HEq (cc₁.jwR i₁) (cc₂.jwR i₂)) :
    PWSeparated cc₁.word cc₂.word ∨ CopyParSeparated cc₁ cc₂ := by
  have hinst₁ := hm₁.2.2.2 i₁
  have hinst₂ := hm₂.2.2.2 i₂
  have hpol1 := sys.rightReqCalls_pol cc₁.rR _ (List.get_mem _ (i₁.cast cc₁.len_reqR.symm))
  have hpol2 := sys.rightReqCalls_pol cc₂.rR _ (List.get_mem _ (i₂.cast cc₂.len_reqR.symm))
  have hg1 : ((sys.rightReqCalls cc₁.rR).get (i₁.cast cc₁.len_reqR.symm)).2.1 = ((sys.altT' cc₁.z).get i₁).1 :=
    congrArg Prod.fst (cc₁.reqR_snd_eq _)
  have hg2 : ((sys.rightReqCalls cc₂.rR).get (i₂.cast cc₂.len_reqR.symm)).2.1 = ((sys.altT' cc₂.z).get i₂).1 :=
    congrArg Prod.fst (cc₂.reqR_snd_eq _)
  have hreq_heq : HEq (sys.altReqR cc₁.z i₁).1 (sys.altReqR cc₂.z i₂).1 := by
    have hsc_eq : HEq
        (sc.req true ((sys.rightReqCalls cc₁.rR).get (i₁.cast cc₁.len_reqR.symm)).1
          ⟨((sys.rightReqCalls cc₁.rR).get (i₁.cast cc₁.len_reqR.symm)).2.1, hpol1⟩)
        (sc.req true ((sys.rightReqCalls cc₂.rR).get (i₂.cast cc₂.len_reqR.symm)).1
          ⟨((sys.rightReqCalls cc₂.rR).get (i₂.cast cc₂.len_reqR.symm)).2.1, hpol2⟩) := by
      have hg12 : ((sys.rightReqCalls cc₁.rR).get (i₁.cast cc₁.len_reqR.symm)).2.1 =
                  ((sys.rightReqCalls cc₂.rR).get (i₂.cast cc₂.len_reqR.symm)).2.1 := by
        rw [hg1, hpol, ← hg2]
      have hsub : (⟨((sys.rightReqCalls cc₁.rR).get (i₁.cast cc₁.len_reqR.symm)).2.1, hpol1⟩ : sys.ReqPol) =
                  ⟨((sys.rightReqCalls cc₂.rR).get (i₂.cast cc₂.len_reqR.symm)).2.1, hpol2⟩ :=
        Subtype.ext hg12
      rw [hslot, hsub]
    exact hinst₁.symm.trans (hsc_eq.trans hinst₂)
  have hmem1 := (cc₁.hjwR i₁).1
  have hmem2 := (cc₂.hjwR i₂).1
  have aux : ∀ (s₁ s₂ : Slot) (gA gB : Pol) (instA : sys.ReqInstr gA) (instB : sys.ReqInstr gB)
      (wA : JointWord (sys.reqParPools gA instA)) (wB : JointWord (sys.reqParPools gB instB)),
      s₁ = s₂ → gA = gB → HEq instA instB →
      wA ∈ sys.jointWords true s₁ gA instA →
      wB ∈ sys.jointWords true s₂ gB instB →
      ¬ HEq wA wB →
      PWSeparated wA.loc wB.loc ∨
      ∃ eA : Fin (sys.reqParPools gA instA).length,
      ∃ eB : Fin (sys.reqParPools gB instB).length,
        eA.val = eB.val ∧
        (sys.reqParPools gA instA).get eA = (sys.reqParPools gB instB).get eB ∧
        ∀ (hk : (sys.reqParPools gA instA).get eA = (sys.reqParPools gB instB).get eB),
          PWSeparated (castWord5 hk (wA.par eA)) (wB.par eB) := by
    rintro s₁ _ gA _ instA instB wA wB rfl rfl hI hmA hmB hneAB
    cases eq_of_heq hI
    have hne' : wA ≠ wB := fun h => hneAB (heq_of_eq h)
    rcases sys.jointWords_sep true s₁ gA instA wA hmA wB hmB hne' with hl | ⟨e, hp⟩
    · exact Or.inl hl
    · exact Or.inr ⟨e, e, rfl, rfl, fun _ => hp⟩
  rcases aux _ _ _ _ _ _ (cc₁.jwR i₁) (cc₂.jwR i₂) hslot hpol hreq_heq hmem1 hmem2 hne with
    hloc | ⟨e₁, e₂, heval, hk, hpar⟩
  · left
    apply pwSeparated_mergePW_right cc₁.left_right_disjoint cc₂.left_right_disjoint
    rcases hloc with ⟨c, a, b, ha, hb, hna⟩
    have hm1 : (cc₁.jwR i₁).loc ∈ cc₁.remR :: List.ofFn fun idx => (cc₁.jwR idx).loc :=
      List.Mem.tail _ (List.mem_ofFn.mpr ⟨i₁, rfl⟩)
    have hm2 : (cc₂.jwR i₂).loc ∈ cc₂.remR :: List.ofFn fun idx => (cc₂.jwR idx).loc :=
      List.Mem.tail _ (List.mem_ofFn.mpr ⟨i₂, rfl⟩)
    exact ⟨c, a, b, mergePWList_eq_of_mem cc₁.right_pieces_pw hm1 ha,
           mergePWList_eq_of_mem cc₂.right_pieces_pw hm2 hb, hna⟩
  · right
    have hsp := hpar hk
    cases hr1 : (sys.altReqR cc₁.z i₁).2 e₁ with
    | none =>
      exfalso
      have hemp := sys.jointWords_parNone true _ _ _ _ (cc₁.hjwR i₁).1 e₁
        ((congrFun (cc₁.hjwR i₁).2.2 e₁).trans hr1)
      rw [hemp, castWord5_emptyPW] at hsp
      exact not_pwSeparated_emptyPW_left _ hsp
    | some a₁ =>
      cases hr2 : (sys.altReqR cc₂.z i₂).2 e₂ with
      | none =>
        exfalso
        have hemp := sys.jointWords_parNone true _ _ _ _ (cc₂.hjwR i₂).1 e₂
          ((congrFun (cc₂.hjwR i₂).2.2 e₂).trans hr2)
        rw [hemp] at hsp
        exact not_pwSeparated_emptyPW_right _ hsp
      | some a₂ =>
        let k := (sys.reqParPools ((sys.altT' cc₂.z).get i₂).1 (sys.altReqR cc₂.z i₂).1).get e₂
        let eFin3 : Fin 3 := ⟨e₂.val, lt_of_lt_of_le e₂.isLt (sys.reqParPools_len _ _)⟩
        let ps : ParSlot := (true, ((sys.rightReqCalls cc₂.rR).get (i₂.cast cc₂.len_reqR.symm)).1,
          ((sys.altT' cc₂.z).get i₂).1, eFin3)
        have hp1 := cc₁.parEntry_right_eq i₁ e₁
        have hp2 := cc₂.parEntry_right_eq i₂ e₂
        rw [hr1] at hp1; rw [hr2] at hp2
        simp only [Option.map_some] at hp1 hp2
        have heFin : (⟨e₁.val, lt_of_lt_of_le e₁.isLt (sys.reqParPools_len _ _)⟩ : Fin 3) = eFin3 :=
          Fin.ext heval
        have hps_eq : (true, ((sys.rightReqCalls cc₁.rR).get (i₁.cast cc₁.len_reqR.symm)).1,
            ((sys.altT' cc₁.z).get i₁).1,
            (⟨e₁.val, lt_of_lt_of_le e₁.isLt (sys.reqParPools_len _ _)⟩ : Fin 3)) = ps :=
          Prod.ext rfl (Prod.ext hslot (Prod.ext hpol heFin))
        have hp1_tr : cc₁.parEntry k ps = some (a₁, castWord5 hk ((cc₁.jwR i₁).par e₁)) := by
          have aux_tr : ∀ (k₁ k₂ : Pool) (hk' : k₁ = k₂) (ps₁ ps₂ : ParSlot) (a : Role) (w : Word5 (poolWidth k₁)),
              ps₁ = ps₂ → cc₁.parEntry k₁ ps₁ = some (a, w) → cc₁.parEntry k₂ ps₂ = some (a, castWord5 hk' w) := by
            rintro k₁ _ rfl ps₁ _ a w rfl h; exact h
          exact aux_tr _ _ hk _ _ _ _ hps_eq hp1
        exact ⟨k, ps, a₁, a₂, castWord5 hk ((cc₁.jwR i₁).par e₁), (cc₂.jwR i₂).par e₂, hp1_tr, hp2, hsp⟩

/-- Rule out any left or right request witness when `cc₁, cc₂` match the same schedule `sc`
    and do not separate locally or in parent entries. -/
lemma CopyChoice.no_reqWitness_left {σ₁ supW₁ σ₂ supW₂} {sc : sys.SingleCopySched}
    (cc₁ : sys.CopyChoice σ₁ supW₁) (cc₂ : sys.CopyChoice σ₂ supW₂)
    (hm₁ : cc₁.matchesSched sc) (hm₂ : cc₂.matchesSched sc)
    (hnl : ¬ PWSeparated cc₁.word cc₂.word) (hnp : ¬ CopyParSeparated cc₁ cc₂) :
    ¬ HasRequestWitness (sys.leftReqCalls cc₁.rL) (sys.leftReqCalls cc₂.rL) := by
  rintro ⟨s, g, c₁, c₂, h1, h2, hne⟩
  rcases List.mem_iff_get.mp h1 with ⟨j₁, hj₁⟩
  rcases List.mem_iff_get.mp h2 with ⟨j₂, hj₂⟩
  let i₁ : Fin (sys.altT cc₁.z).length := j₁.cast cc₁.len_reqL
  let i₂ : Fin (sys.altT cc₂.z).length := j₂.cast cc₂.len_reqL
  have hslot₁ : ((sys.leftReqCalls cc₁.rL).get (i₁.cast cc₁.len_reqL.symm)).1 = s := by
    have : i₁.cast cc₁.len_reqL.symm = j₁ := by ext; rfl
    rw [this, hj₁]
  have hslot₂ : ((sys.leftReqCalls cc₂.rL).get (i₂.cast cc₂.len_reqL.symm)).1 = s := by
    have : i₂.cast cc₂.len_reqL.symm = j₂ := by ext; rfl
    rw [this, hj₂]
  have hsnd₁ := cc₁.reqL_snd_eq j₁
  have hsnd₂ := cc₂.reqL_snd_eq j₂
  rw [hj₁] at hsnd₁; rw [hj₂] at hsnd₂
  have hpol₁ : ((sys.altT cc₁.z).get i₁).1 = g := (congrArg Prod.fst hsnd₁).symm
  have hpol₂ : ((sys.altT cc₂.z).get i₂).1 = g := (congrArg Prod.fst hsnd₂).symm
  have hc₁ : ((sys.altT cc₁.z).get i₁).2 = c₁ := (congrArg Prod.snd hsnd₁).symm
  have hc₂ : ((sys.altT cc₂.z).get i₂).2 = c₂ := (congrArg Prod.snd hsnd₂).symm
  have hne_jw : ¬ HEq (cc₁.jwL i₁) (cc₂.jwL i₂) := by
    intro hheq
    have hk1 := (cc₁.hjwL i₁).2.1
    have hk2 := (cc₂.hjwL i₂).2.1
    rw [hslot₁, hc₁] at hk1
    rw [hslot₂, hc₂] at hk2
    have hinst := hm₁.2.2.1 i₁
    have hinst2 := hm₂.2.2.1 i₂
    have heq_k : sys.jointKind false s (cc₁.jwL i₁) = sys.jointKind false s (cc₂.jwL i₂) := by
      have aux : ∀ (gA gB : Pol) (instA : sys.ReqInstr gA) (instB : sys.ReqInstr gB)
          (wA : JointWord (sys.reqParPools gA instA)) (wB : JointWord (sys.reqParPools gB instB)),
          gA = gB → HEq instA instB → HEq wA wB →
          sys.jointKind false s wA = sys.jointKind false s wB := by
        rintro gA _ instA instB wA wB rfl hI hW
        cases eq_of_heq hI
        cases eq_of_heq hW
        rfl
      have hsc_eq : HEq (sys.altReqL cc₁.z i₁).1 (sys.altReqL cc₂.z i₂).1 := by
        have hpol_c1 := sys.leftReqCalls_pol cc₁.rL _ (List.get_mem _ (i₁.cast cc₁.len_reqL.symm))
        have hpol_c2 := sys.leftReqCalls_pol cc₂.rL _ (List.get_mem _ (i₂.cast cc₂.len_reqL.symm))
        have hg12 : ((sys.leftReqCalls cc₁.rL).get (i₁.cast cc₁.len_reqL.symm)).2.1 =
                    ((sys.leftReqCalls cc₂.rL).get (i₂.cast cc₂.len_reqL.symm)).2.1 := by
          have hc1 : i₁.cast cc₁.len_reqL.symm = j₁ := by ext; rfl
          have hc2 : i₂.cast cc₂.len_reqL.symm = j₂ := by ext; rfl
          rw [hc1, hc2, hj₁, hj₂]
        have hsub : (⟨((sys.leftReqCalls cc₁.rL).get (i₁.cast cc₁.len_reqL.symm)).2.1, hpol_c1⟩ : sys.ReqPol) =
                    ⟨((sys.leftReqCalls cc₂.rL).get (i₂.cast cc₂.len_reqL.symm)).2.1, hpol_c2⟩ :=
          Subtype.ext hg12
        have : HEq
            (sc.req false ((sys.leftReqCalls cc₁.rL).get (i₁.cast cc₁.len_reqL.symm)).1
              ⟨((sys.leftReqCalls cc₁.rL).get (i₁.cast cc₁.len_reqL.symm)).2.1, hpol_c1⟩)
            (sc.req false ((sys.leftReqCalls cc₂.rL).get (i₂.cast cc₂.len_reqL.symm)).1
              ⟨((sys.leftReqCalls cc₂.rL).get (i₂.cast cc₂.len_reqL.symm)).2.1, hpol_c2⟩) := by
          rw [hslot₁, hslot₂, hsub]
        exact hinst.symm.trans (this.trans hinst2)
      exact aux _ _ _ _ _ _ (hpol₁.trans hpol₂.symm) hsc_eq hheq
    exact hne (hk1.symm.trans (heq_k.trans hk2))
  rcases cc₁.sep_of_joint_ne_left cc₂ hm₁ hm₂ i₁ i₂ (hslot₁.trans hslot₂.symm)
    (hpol₁.trans hpol₂.symm) hne_jw with hl | hp
  · exact hnl hl
  · exact hnp hp

lemma CopyChoice.no_reqWitness_right {σ₁ supW₁ σ₂ supW₂} {sc : sys.SingleCopySched}
    (cc₁ : sys.CopyChoice σ₁ supW₁) (cc₂ : sys.CopyChoice σ₂ supW₂)
    (hm₁ : cc₁.matchesSched sc) (hm₂ : cc₂.matchesSched sc)
    (hnl : ¬ PWSeparated cc₁.word cc₂.word) (hnp : ¬ CopyParSeparated cc₁ cc₂) :
    ¬ HasRequestWitness (sys.rightReqCalls cc₁.rR) (sys.rightReqCalls cc₂.rR) := by
  rintro ⟨s, g, c₁, c₂, h1, h2, hne⟩
  rcases List.mem_iff_get.mp h1 with ⟨j₁, hj₁⟩
  rcases List.mem_iff_get.mp h2 with ⟨j₂, hj₂⟩
  let i₁ : Fin (sys.altT' cc₁.z).length := j₁.cast cc₁.len_reqR
  let i₂ : Fin (sys.altT' cc₂.z).length := j₂.cast cc₂.len_reqR
  have hslot₁ : ((sys.rightReqCalls cc₁.rR).get (i₁.cast cc₁.len_reqR.symm)).1 = s := by
    have : i₁.cast cc₁.len_reqR.symm = j₁ := by ext; rfl
    rw [this, hj₁]
  have hslot₂ : ((sys.rightReqCalls cc₂.rR).get (i₂.cast cc₂.len_reqR.symm)).1 = s := by
    have : i₂.cast cc₂.len_reqR.symm = j₂ := by ext; rfl
    rw [this, hj₂]
  have hsnd₁ := cc₁.reqR_snd_eq j₁
  have hsnd₂ := cc₂.reqR_snd_eq j₂
  rw [hj₁] at hsnd₁; rw [hj₂] at hsnd₂
  have hpol₁ : ((sys.altT' cc₁.z).get i₁).1 = g := (congrArg Prod.fst hsnd₁).symm
  have hpol₂ : ((sys.altT' cc₂.z).get i₂).1 = g := (congrArg Prod.fst hsnd₂).symm
  have hc₁ : ((sys.altT' cc₁.z).get i₁).2 = c₁ := (congrArg Prod.snd hsnd₁).symm
  have hc₂ : ((sys.altT' cc₂.z).get i₂).2 = c₂ := (congrArg Prod.snd hsnd₂).symm
  have hne_jw : ¬ HEq (cc₁.jwR i₁) (cc₂.jwR i₂) := by
    intro hheq
    have hk1 := (cc₁.hjwR i₁).2.1
    have hk2 := (cc₂.hjwR i₂).2.1
    rw [hslot₁, hc₁] at hk1
    rw [hslot₂, hc₂] at hk2
    have hinst := hm₁.2.2.2 i₁
    have hinst2 := hm₂.2.2.2 i₂
    have heq_k : sys.jointKind true s (cc₁.jwR i₁) = sys.jointKind true s (cc₂.jwR i₂) := by
      have aux : ∀ (gA gB : Pol) (instA : sys.ReqInstr gA) (instB : sys.ReqInstr gB)
          (wA : JointWord (sys.reqParPools gA instA)) (wB : JointWord (sys.reqParPools gB instB)),
          gA = gB → HEq instA instB → HEq wA wB →
          sys.jointKind true s wA = sys.jointKind true s wB := by
        rintro gA _ instA instB wA wB rfl hI hW
        cases eq_of_heq hI
        cases eq_of_heq hW
        rfl
      have hsc_eq : HEq (sys.altReqR cc₁.z i₁).1 (sys.altReqR cc₂.z i₂).1 := by
        have hpol_c1 := sys.rightReqCalls_pol cc₁.rR _ (List.get_mem _ (i₁.cast cc₁.len_reqR.symm))
        have hpol_c2 := sys.rightReqCalls_pol cc₂.rR _ (List.get_mem _ (i₂.cast cc₂.len_reqR.symm))
        have hg12 : ((sys.rightReqCalls cc₁.rR).get (i₁.cast cc₁.len_reqR.symm)).2.1 =
                    ((sys.rightReqCalls cc₂.rR).get (i₂.cast cc₂.len_reqR.symm)).2.1 := by
          have hc1 : i₁.cast cc₁.len_reqR.symm = j₁ := by ext; rfl
          have hc2 : i₂.cast cc₂.len_reqR.symm = j₂ := by ext; rfl
          rw [hc1, hc2, hj₁, hj₂]
        have hsub : (⟨((sys.rightReqCalls cc₁.rR).get (i₁.cast cc₁.len_reqR.symm)).2.1, hpol_c1⟩ : sys.ReqPol) =
                    ⟨((sys.rightReqCalls cc₂.rR).get (i₂.cast cc₂.len_reqR.symm)).2.1, hpol_c2⟩ :=
          Subtype.ext hg12
        have : HEq
            (sc.req true ((sys.rightReqCalls cc₁.rR).get (i₁.cast cc₁.len_reqR.symm)).1
              ⟨((sys.rightReqCalls cc₁.rR).get (i₁.cast cc₁.len_reqR.symm)).2.1, hpol_c1⟩)
            (sc.req true ((sys.rightReqCalls cc₂.rR).get (i₂.cast cc₂.len_reqR.symm)).1
              ⟨((sys.rightReqCalls cc₂.rR).get (i₂.cast cc₂.len_reqR.symm)).2.1, hpol_c2⟩) := by
          rw [hslot₁, hslot₂, hsub]
        exact hinst.symm.trans (this.trans hinst2)
      exact aux _ _ _ _ _ _ (hpol₁.trans hpol₂.symm) hsc_eq hheq
    exact hne (hk1.symm.trans (heq_k.trans hk2))
  rcases cc₁.sep_of_joint_ne_right cc₂ hm₁ hm₂ i₁ i₂ (hslot₁.trans hslot₂.symm)
    (hpol₁.trans hpol₂.symm) hne_jw with hl | hp
  · exact hnl hl
  · exact hnp hp

/-- Core witness reduction: if `cc₁, cc₂` match `sc` and do not separate (locally or in parent),
    then EITHER `(altBp, rL, rR)` are identical OR `leftSupMarks` has a `HasSupplyWitness`! -/
lemma CopyChoice.eq_rows_or_supplyWitness {σ₁ supW₁ σ₂ supW₂} {sc : sys.SingleCopySched}
    (cc₁ : sys.CopyChoice σ₁ supW₁) (cc₂ : sys.CopyChoice σ₂ supW₂)
    (hm₁ : cc₁.matchesSched sc) (hm₂ : cc₂.matchesSched sc)
    (hnl : ¬ PWSeparated cc₁.word cc₂.word) (hnp : ¬ CopyParSeparated cc₁ cc₂) :
    (sys.altBp cc₁.z = sys.altBp cc₂.z ∧ HEq cc₁.rL cc₂.rL ∧ HEq cc₁.rR cc₂.rR) ∨
    HasSupplyWitness (sys.leftSupMarks cc₁.rL) (sys.leftSupMarks cc₂.rL) := by
  -- Helper: right fixed comparison is ruled out by `hnl`!
  have hno_right_diff : ¬ ((rightBlock (sys.altBp cc₁.z) = rightBlock (sys.altBp cc₂.z) ∧ HEq cc₁.rR cc₂.rR → False) ∧
      (rightBlock (sys.altBp cc₁.z) = rightBlock (sys.altBp cc₂.z) ∨
       blockEdge (rightBlock (sys.altBp cc₁.z)) (rightBlock (sys.altBp cc₂.z)) = true)) := by
    intro hcond
    rcases sys.right_comparison cc₁.rR cc₂.rR hcond with hreq | hfix
    · exact cc₁.no_reqWitness_right cc₂ hm₁ hm₂ hnl hnp hreq
    · apply hnl
      apply pwSeparated_mergePW_right cc₁.left_right_disjoint cc₂.left_right_disjoint
      -- Build exact right-row arguments matching `hfix`
      let ri₁ : ∀ idx : Fin (sys.rightReqCalls cc₁.rR).length,
          sys.ReqInstr ((sys.rightReqCalls cc₁.rR).get idx).2.1 := fun idx =>
        (congrArg Prod.fst (cc₁.reqR_snd_eq idx)).symm ▸ (sys.altReqR cc₁.z (idx.cast cc₁.len_reqR)).1
      let rw₁ : ∀ idx, JointWord (sys.reqParPools _ (ri₁ idx)) := fun idx =>
        sys.castJointWord (congrArg Prod.fst (cc₁.reqR_snd_eq idx))
          (sys.altReqR cc₁.z (idx.cast cc₁.len_reqR)).1 (cc₁.jwR (idx.cast cc₁.len_reqR))
      let ri₂ : ∀ idx : Fin (sys.rightReqCalls cc₂.rR).length,
          sys.ReqInstr ((sys.rightReqCalls cc₂.rR).get idx).2.1 := fun idx =>
        (congrArg Prod.fst (cc₂.reqR_snd_eq idx)).symm ▸ (sys.altReqR cc₂.z (idx.cast cc₂.len_reqR)).1
      let rw₂ : ∀ idx, JointWord (sys.reqParPools _ (ri₂ idx)) := fun idx =>
        sys.castJointWord (congrArg Prod.fst (cc₂.reqR_snd_eq idx))
          (sys.altReqR cc₂.z (idx.cast cc₂.len_reqR)).1 (cc₂.jwR (idx.cast cc₂.len_reqR))
      have hrw1 : ∀ idx, rw₁ idx ∈ sys.jointWords true ((sys.rightReqCalls cc₁.rR).get idx).1 _ (ri₁ idx) ∧
          sys.jointKind true ((sys.rightReqCalls cc₁.rR).get idx).1 (rw₁ idx) = ((sys.rightReqCalls cc₁.rR).get idx).2.2 := by
        intro idx
        have hEq2 := congrArg Prod.snd (cc₁.reqR_snd_eq idx)
        have hcast : ((idx.cast cc₁.len_reqR).cast cc₁.len_reqR.symm) = idx := by ext; rfl
        have hj := cc₁.hjwR (idx.cast cc₁.len_reqR)
        dsimp only at hj; rw [hcast] at hj
        exact ⟨sys.castJointWord_mem (congrArg Prod.fst (cc₁.reqR_snd_eq idx)) _ hj.1,
               (sys.castJointWord_kind (congrArg Prod.fst (cc₁.reqR_snd_eq idx)) _ _).trans (hj.2.1.trans hEq2.symm)⟩
      have hrw2 : ∀ idx, rw₂ idx ∈ sys.jointWords true ((sys.rightReqCalls cc₂.rR).get idx).1 _ (ri₂ idx) ∧
          sys.jointKind true ((sys.rightReqCalls cc₂.rR).get idx).1 (rw₂ idx) = ((sys.rightReqCalls cc₂.rR).get idx).2.2 := by
        intro idx
        have hEq2 := congrArg Prod.snd (cc₂.reqR_snd_eq idx)
        have hcast : ((idx.cast cc₂.len_reqR).cast cc₂.len_reqR.symm) = idx := by ext; rfl
        have hj := cc₂.hjwR (idx.cast cc₂.len_reqR)
        dsimp only at hj; rw [hcast] at hj
        exact ⟨sys.castJointWord_mem (congrArg Prod.fst (cc₂.reqR_snd_eq idx)) _ hj.1,
               (sys.castJointWord_kind (congrArg Prod.fst (cc₂.reqR_snd_eq idx)) _ _).trans (hj.2.1.trans hEq2.symm)⟩
      have hsep := hfix cc₁.remR cc₁.hremR cc₂.remR cc₂.hremR ri₁ rw₁ hrw1 ri₂ rw₂ hrw2
      have hlist1 : (List.ofFn fun idx => (rw₁ idx).loc) = List.ofFn fun idx => (cc₁.jwR idx).loc := by
        apply List.ext_getElem
        · simp [cc₁.len_reqR]
        · intro n h1 h2; simp only [List.getElem_ofFn, rw₁, castJointWord_loc]; rfl
      have hlist2 : (List.ofFn fun idx => (rw₂ idx).loc) = List.ofFn fun idx => (cc₂.jwR idx).loc := by
        apply List.ext_getElem
        · simp [cc₂.len_reqR]
        · intro n h1 h2; simp only [List.getElem_ofFn, rw₂, castJointWord_loc]; rfl
      rw [hlist1, hlist2] at hsep
      exact hsep
  -- Helper: left fixed/request comparison is ruled out, leaving ONLY HasSupplyWitness!
  have hleft_diff : ∀ (hcond : (leftBlock (sys.altBp cc₁.z) = leftBlock (sys.altBp cc₂.z) ∧ HEq cc₁.rL cc₂.rL → False) ∧
      (leftBlock (sys.altBp cc₁.z) = leftBlock (sys.altBp cc₂.z) ∨
       blockEdge (leftBlock (sys.altBp cc₁.z)) (leftBlock (sys.altBp cc₂.z)) = true)),
      HasSupplyWitness (sys.leftSupMarks cc₁.rL) (sys.leftSupMarks cc₂.rL) := by
    intro hcond
    have hmc : modeCompatible (sys.leftModeCond cc₁.rL) (sys.leftModeCond cc₂.rL) :=
      modeCompatible_of_modeMatches hm₁.1 hm₂.1
    rcases sys.left_comparison cc₁.rL cc₂.rL ⟨hcond.1, hcond.2, hmc⟩ with hreq | hsup | hfix
    · exact False.elim (cc₁.no_reqWitness_left cc₂ hm₁ hm₂ hnl hnp hreq)
    · exact hsup
    · exfalso
      apply hnl
      apply pwSeparated_mergePW_left
      let sp₁ : Fin (sys.leftSupMarks cc₁.rL).length → Pool :=
        fun idx => ((sigToList σ₁).get (idx.cast cc₁.len_sup)).1
      let sp₂ : Fin (sys.leftSupMarks cc₂.rL).length → Pool :=
        fun idx => ((sigToList σ₂).get (idx.cast cc₂.len_sup)).1
      have hsw₁ : ∀ idx, poolWidth (sp₁ idx) = sys.supSrcWidth ((sys.leftSupMarks cc₁.rL).get idx).2.1 := by
        intro idx; have hw := cc₁.hsupW (idx.cast cc₁.len_sup)
        have hcast : ((idx.cast cc₁.len_sup).cast cc₁.len_sup.symm) = idx := by ext; rfl
        simpa [sp₁, hcast] using hw
      have hsw₂ : ∀ idx, poolWidth (sp₂ idx) = sys.supSrcWidth ((sys.leftSupMarks cc₂.rL).get idx).2.1 := by
        intro idx; have hw := cc₂.hsupW (idx.cast cc₂.len_sup)
        have hcast : ((idx.cast cc₂.len_sup).cast cc₂.len_sup.symm) = idx := by ext; rfl
        simpa [sp₂, hcast] using hw
      let sw₁ : ∀ idx, Word5 (poolWidth (sp₁ idx)) := fun idx => (supW₁ (idx.cast cc₁.len_sup)).1
      let sw₂ : ∀ idx, Word5 (poolWidth (sp₂ idx)) := fun idx => (supW₂ (idx.cast cc₂.len_sup)).1
      have hrole₁ : ∀ idx, sys.HasRole (sp₁ idx) ((sys.leftSupMarks cc₁.rL).get idx).2.2 (sw₁ idx) := by
        intro idx; rw [cc₁.sup_role_eq idx]; exact (supW₁ (idx.cast cc₁.len_sup)).2
      have hrole₂ : ∀ idx, sys.HasRole (sp₂ idx) ((sys.leftSupMarks cc₂.rL).get idx).2.2 (sw₂ idx) := by
        intro idx; rw [cc₂.sup_role_eq idx]; exact (supW₂ (idx.cast cc₂.len_sup)).2
      let ri₁ : ∀ idx : Fin (sys.leftReqCalls cc₁.rL).length,
          sys.ReqInstr ((sys.leftReqCalls cc₁.rL).get idx).2.1 := fun idx =>
        (congrArg Prod.fst (cc₁.reqL_snd_eq idx)).symm ▸ (sys.altReqL cc₁.z (idx.cast cc₁.len_reqL)).1
      let rw₁ : ∀ idx, JointWord (sys.reqParPools _ (ri₁ idx)) := fun idx =>
        sys.castJointWord (congrArg Prod.fst (cc₁.reqL_snd_eq idx))
          (sys.altReqL cc₁.z (idx.cast cc₁.len_reqL)).1 (cc₁.jwL (idx.cast cc₁.len_reqL))
      let ri₂ : ∀ idx : Fin (sys.leftReqCalls cc₂.rL).length,
          sys.ReqInstr ((sys.leftReqCalls cc₂.rL).get idx).2.1 := fun idx =>
        (congrArg Prod.fst (cc₂.reqL_snd_eq idx)).symm ▸ (sys.altReqL cc₂.z (idx.cast cc₂.len_reqL)).1
      let rw₂ : ∀ idx, JointWord (sys.reqParPools _ (ri₂ idx)) := fun idx =>
        sys.castJointWord (congrArg Prod.fst (cc₂.reqL_snd_eq idx))
          (sys.altReqL cc₂.z (idx.cast cc₂.len_reqL)).1 (cc₂.jwL (idx.cast cc₂.len_reqL))
      have hrw1 : ∀ idx, rw₁ idx ∈ sys.jointWords false ((sys.leftReqCalls cc₁.rL).get idx).1 _ (ri₁ idx) ∧
          sys.jointKind false ((sys.leftReqCalls cc₁.rL).get idx).1 (rw₁ idx) = ((sys.leftReqCalls cc₁.rL).get idx).2.2 := by
        intro idx
        have hEq2 := congrArg Prod.snd (cc₁.reqL_snd_eq idx)
        have hcast : ((idx.cast cc₁.len_reqL).cast cc₁.len_reqL.symm) = idx := by ext; rfl
        have hj := cc₁.hjwL (idx.cast cc₁.len_reqL)
        dsimp only at hj; rw [hcast] at hj
        exact ⟨sys.castJointWord_mem (congrArg Prod.fst (cc₁.reqL_snd_eq idx)) _ hj.1,
               (sys.castJointWord_kind (congrArg Prod.fst (cc₁.reqL_snd_eq idx)) _ _).trans (hj.2.1.trans hEq2.symm)⟩
      have hrw2 : ∀ idx, rw₂ idx ∈ sys.jointWords false ((sys.leftReqCalls cc₂.rL).get idx).1 _ (ri₂ idx) ∧
          sys.jointKind false ((sys.leftReqCalls cc₂.rL).get idx).1 (rw₂ idx) = ((sys.leftReqCalls cc₂.rL).get idx).2.2 := by
        intro idx
        have hEq2' := congrArg Prod.snd (cc₂.reqL_snd_eq idx)
        have hcast : ((idx.cast cc₂.len_reqL).cast cc₂.len_reqL.symm) = idx := by ext; rfl
        have hj := cc₂.hjwL (idx.cast cc₂.len_reqL)
        dsimp only at hj; rw [hcast] at hj
        exact ⟨sys.castJointWord_mem (congrArg Prod.fst (cc₂.reqL_snd_eq idx)) _ hj.1,
               (sys.castJointWord_kind (congrArg Prod.fst (cc₂.reqL_snd_eq idx)) _ _).trans (hj.2.1.trans hEq2'.symm)⟩
      have hsep := hfix cc₁.remL cc₁.hremL cc₂.remL cc₂.hremL
        sp₁ hsw₁ sw₁ hrole₁ sp₂ hsw₂ sw₂ hrole₂ ri₁ rw₁ hrw1 ri₂ rw₂ hrw2
      have hlist1 : (List.ofFn fun idx => (rw₁ idx).loc) = List.ofFn fun idx => (cc₁.jwL idx).loc := by
        apply List.ext_getElem
        · simp [cc₁.len_reqL]
        · intro n h1 h2; simp only [List.getElem_ofFn, rw₁, castJointWord_loc]; rfl
      have hlist2 : (List.ofFn fun idx => (rw₂ idx).loc) = List.ofFn fun idx => (cc₂.jwL idx).loc := by
        apply List.ext_getElem
        · simp [cc₂.len_reqL]
        · intro n h1 h2; simp only [List.getElem_ofFn, rw₂, castJointWord_loc]; rfl
      rw [hlist1, hlist2] at hsep
      exact hsep
  -- Now dispatch on whether `altBp` agrees!
  by_cases hbp : sys.altBp cc₁.z = sys.altBp cc₂.z
  · -- Same block pair! First force `HEq cc₁.rR cc₂.rR`:
    have hrR : HEq cc₁.rR cc₂.rR := by
      by_contra hneR
      exact hno_right_diff ⟨fun h => hneR h.2, Or.inl (congrArg rightBlock hbp)⟩
    by_cases hrL : HEq cc₁.rL cc₂.rL
    · exact Or.inl ⟨hbp, hrL, hrR⟩
    · exact Or.inr (hleft_diff ⟨fun h => hrL h.2, Or.inl (congrArg leftBlock hbp)⟩)
  · -- Distinct block pairs! By `blockPair_edge`, left or right has an edge!
    rcases blockPair_edge (sys.altBp cc₁.z) (sys.altBp cc₂.z) hbp with hedL | hedR
    · refine Or.inr (hleft_diff ⟨fun h => hbp h.1, Or.inr hedL⟩)
    · exfalso
      apply hno_right_diff
      refine ⟨fun h => ?_, Or.inr hedR⟩
      have hrb : rightBlock (sys.altBp cc₁.z) ≠ rightBlock (sys.altBp cc₂.z) := by
        intro heq
        have hinj : Function.Injective rightBlock := by decide
        exact hbp (hinj heq)
      exact hrb h.1

/-- First supply pool of a signature `σ` (`none` if `σ = none`, `some k` if first type is `(k, _)`). -/
def firstSigPool : Sig18 → Option Pool
  | none => none
  | some ((k, _), _) => some k

/-- Second supply pool of a signature `σ`. -/
def secondSigPool : Sig18 → Option Pool
  | some (_, some (k, _)) => some k
  | _ => none

/-- First supply type of a signature `σ`. -/
def firstSigTyp : Sig18 → Option Typ
  | none => none
  | some (s, _) => some s

/-- **Copy Alignment Lemma 1**: BEFORE comparing any children, any two non-separated copy choices
    matching the same schedule `sc` agree on their FIRST supply `(slot, policy)` AND scheduled pool! -/
theorem CopyChoice.first_sup_agree {σ₁ supW₁ σ₂ supW₂} {sc : sys.SingleCopySched}
    (cc₁ : sys.CopyChoice σ₁ supW₁) (cc₂ : sys.CopyChoice σ₂ supW₂)
    (hm₁ : cc₁.matchesSched sc) (hm₂ : cc₂.matchesSched sc)
    (hnl : ¬ PWSeparated cc₁.word cc₂.word) (hnp : ¬ CopyParSeparated cc₁ cc₂) :
    ((sys.leftSupMarks cc₁.rL)[0]?.map fun t => (t.1, t.2.1)) =
      ((sys.leftSupMarks cc₂.rL)[0]?.map fun t => (t.1, t.2.1)) ∧
    firstSigPool σ₁ = firstSigPool σ₂ := by
  have hloc : ((sys.leftSupMarks cc₁.rL)[0]?.map fun t => (t.1, t.2.1)) =
      ((sys.leftSupMarks cc₂.rL)[0]?.map fun t => (t.1, t.2.1)) := by
    rcases cc₁.eq_rows_or_supplyWitness cc₂ hm₁ hm₂ hnl hnp with ⟨hbp, hrL, _⟩ | hwit
    · have : sys.leftSupMarks cc₁.rL = sys.leftSupMarks cc₂.rL := by
        have aux : ∀ (i₁ i₂ : Fin 5) (r₁ : sys.LeftRow i₁) (r₂ : sys.LeftRow i₂),
            i₁ = i₂ → HEq r₁ r₂ → sys.leftSupMarks r₁ = sys.leftSupMarks r₂ := by
          rintro i _ r₁ r₂ rfl h; cases eq_of_heq h; rfl
        exact aux _ _ _ _ (congrArg leftBlock hbp) hrL
      rw [this]
    · exact first_sup_agree_of_witness hwit
  refine ⟨hloc, ?_⟩
  -- Deduce `firstSigPool σ₁ = firstSigPool σ₂` from `hloc` and `matchesSched sc`!
  have hpool : ∀ {σ supW} (cc : sys.CopyChoice σ supW) (_hm : cc.matchesSched sc),
      firstSigPool σ =
        ((sys.leftSupMarks cc.rL)[0]?.map fun t => (t.1, t.2.1)).map fun p =>
          sys.supSrcPool sc p.1 p.2 := by
    intro σ supW cc hm
    have hlen := cc.len_sup
    cases σ with
    | none =>
      have h0 : (sys.leftSupMarks cc.rL).length = 0 := hlen
      simp [firstSigPool, List.getElem?_eq_none (by omega : 0 ≥ (sys.leftSupMarks cc.rL).length)]
    | some pair =>
      rcases pair with ⟨⟨k, a⟩, rest⟩
      have hpos : 0 < (sys.leftSupMarks cc.rL).length := by
        cases rest <;> simp [sigToList] at hlen <;> omega
      have hm0 := cc.matchesSched_supSrcPool hm ⟨0, hpos⟩
      have hget : (sys.leftSupMarks cc.rL)[0]? = some ((sys.leftSupMarks cc.rL).get ⟨0, hpos⟩) := by
        simp [hpos]
      have hk_eq : ((sigToList (some ((k, a), rest))).get ((⟨0, hpos⟩ : Fin _).cast hlen)).1 = k := by
        cases rest <;> rfl
      rw [hget]
      simp only [Option.map_some, firstSigPool, Option.some.injEq]
      exact (hm0.trans hk_eq).symm
  rw [hpool cc₁ hm₁, hpool cc₂ hm₂, hloc]

/-- **Copy Alignment Lemma 2**: Once first supply types agree (`firstSigTyp σ₁ = firstSigTyp σ₂`),
    any two non-separated copy choices agree on their SECOND supply `(slot, policy)` AND pool! -/
theorem CopyChoice.second_sup_agree {σ₁ supW₁ σ₂ supW₂} {sc : sys.SingleCopySched}
    (cc₁ : sys.CopyChoice σ₁ supW₁) (cc₂ : sys.CopyChoice σ₂ supW₂)
    (hm₁ : cc₁.matchesSched sc) (hm₂ : cc₂.matchesSched sc)
    (hnl : ¬ PWSeparated cc₁.word cc₂.word) (hnp : ¬ CopyParSeparated cc₁ cc₂)
    (hfirstTyp : firstSigTyp σ₁ = firstSigTyp σ₂) :
    ((sys.leftSupMarks cc₁.rL)[1]?.map fun t => (t.1, t.2.1)) =
      ((sys.leftSupMarks cc₂.rL)[1]?.map fun t => (t.1, t.2.1)) ∧
    secondSigPool σ₁ = secondSigPool σ₂ := by
  have hfirst_loc := (cc₁.first_sup_agree cc₂ hm₁ hm₂ hnl hnp).1
  have hfirst_tag : (sys.leftSupMarks cc₁.rL)[0]? = (sys.leftSupMarks cc₂.rL)[0]? := by
    have htag : ∀ {σ supW} (cc : sys.CopyChoice σ supW),
        (sys.leftSupMarks cc.rL)[0]? =
          match (sys.leftSupMarks cc.rL)[0]?.map (fun t => (t.1, t.2.1)), firstSigTyp σ with
          | some (s, g), some (_, a) => some (s, g, a)
          | _, _ => none := by
      intro σ supW cc
      have hlen := cc.len_sup
      cases σ with
      | none =>
        have h0 : (sys.leftSupMarks cc.rL).length = 0 := hlen
        simp [firstSigTyp, List.getElem?_eq_none (by omega : 0 ≥ (sys.leftSupMarks cc.rL).length)]
      | some pair =>
        rcases pair with ⟨⟨k, a⟩, rest⟩
        have hpos : 0 < (sys.leftSupMarks cc.rL).length := by
          cases rest <;> simp [sigToList] at hlen <;> omega
        have hrole := cc.sup_role_eq ⟨0, hpos⟩
        have ha : ((sigToList (some ((k, a), rest))).get ((⟨0, hpos⟩ : Fin _).cast hlen)).2 = a := by
          cases rest <;> rfl
        rw [ha] at hrole
        have hget : (sys.leftSupMarks cc.rL)[0]? = some ((sys.leftSupMarks cc.rL).get ⟨0, hpos⟩) := by
          simp [hpos]
        rw [hget]
        rcases hval : (sys.leftSupMarks cc.rL).get ⟨0, hpos⟩ with ⟨s, g, r⟩
        rw [hval] at hrole
        subst hrole
        simp [firstSigTyp]
    rw [htag cc₁, htag cc₂, hfirst_loc, hfirstTyp]
  have hloc : ((sys.leftSupMarks cc₁.rL)[1]?.map fun t => (t.1, t.2.1)) =
      ((sys.leftSupMarks cc₂.rL)[1]?.map fun t => (t.1, t.2.1)) := by
    rcases cc₁.eq_rows_or_supplyWitness cc₂ hm₁ hm₂ hnl hnp with ⟨hbp, hrL, _⟩ | hwit
    · have : sys.leftSupMarks cc₁.rL = sys.leftSupMarks cc₂.rL := by
        have aux : ∀ (i₁ i₂ : Fin 5) (r₁ : sys.LeftRow i₁) (r₂ : sys.LeftRow i₂),
            i₁ = i₂ → HEq r₁ r₂ → sys.leftSupMarks r₁ = sys.leftSupMarks r₂ := by
          rintro i _ r₁ r₂ rfl h; cases eq_of_heq h; rfl
        exact aux _ _ _ _ (congrArg leftBlock hbp) hrL
      rw [this]
    · exact second_sup_agree_of_witness hwit hfirst_tag
  refine ⟨hloc, ?_⟩
  have hpool : ∀ {σ supW} (cc : sys.CopyChoice σ supW) (_hm : cc.matchesSched sc),
      secondSigPool σ =
        ((sys.leftSupMarks cc.rL)[1]?.map fun t => (t.1, t.2.1)).map fun p =>
          sys.supSrcPool sc p.1 p.2 := by
    intro σ supW cc hm
    have hlen := cc.len_sup
    cases σ with
    | none =>
      have h0 : (sys.leftSupMarks cc.rL).length = 0 := hlen
      simp [secondSigPool, List.getElem?_eq_none (by omega : 1 ≥ (sys.leftSupMarks cc.rL).length)]
    | some pair =>
      rcases pair with ⟨s1, opt2⟩
      cases opt2 with
      | none =>
        have h1 : (sys.leftSupMarks cc.rL).length = 1 := hlen
        simp [secondSigPool, List.getElem?_eq_none (by omega : 1 ≥ (sys.leftSupMarks cc.rL).length)]
      | some s2 =>
        rcases s2 with ⟨k2, a2⟩
        have hpos : 1 < (sys.leftSupMarks cc.rL).length := by
          simp [sigToList] at hlen; omega
        have hm1 := cc.matchesSched_supSrcPool hm ⟨1, hpos⟩
        have hget : (sys.leftSupMarks cc.rL)[1]? = some ((sys.leftSupMarks cc.rL).get ⟨1, hpos⟩) := by
          simp [hpos]
        have hk_eq : ((sigToList (some (s1, some (k2, a2)))).get ((⟨1, hpos⟩ : Fin _).cast hlen)).1 = k2 := rfl
        rw [hget]
        simp only [Option.map_some, secondSigPool, Option.some.injEq]
        exact (hm1.trans hk_eq).symm
  rw [hpool cc₁ hm₁, hpool cc₂ hm₂, hloc]

private lemma supTag0_eq_of_loc_eq {σ : Sig18} {supW : sys.SupWords σ}
    (cc₁ cc₂ : sys.CopyChoice σ supW)
    (hfirst_loc : ((sys.leftSupMarks cc₁.rL)[0]?.map fun t => (t.1, t.2.1)) =
                  ((sys.leftSupMarks cc₂.rL)[0]?.map fun t => (t.1, t.2.1))) :
    (sys.leftSupMarks cc₁.rL)[0]? = (sys.leftSupMarks cc₂.rL)[0]? := by
  cases σ with
  | none =>
    have h1 : (sys.leftSupMarks cc₁.rL).length = 0 := cc₁.len_sup
    have h2 : (sys.leftSupMarks cc₂.rL).length = 0 := cc₂.len_sup
    rw [List.getElem?_eq_none (by omega : (sys.leftSupMarks cc₁.rL).length ≤ 0),
        List.getElem?_eq_none (by omega : (sys.leftSupMarks cc₂.rL).length ≤ 0)]
  | some pair =>
    rcases pair with ⟨⟨k, a⟩, rest⟩
    have hp1 : 0 < (sys.leftSupMarks cc₁.rL).length := by
      have h1 := cc₁.len_sup; cases rest <;> simp [sigToList] at h1 <;> omega
    have hp2 : 0 < (sys.leftSupMarks cc₂.rL).length := by
      have h2 := cc₂.len_sup; cases rest <;> simp [sigToList] at h2 <;> omega
    have hr1 := cc₁.sup_role_eq ⟨0, hp1⟩
    have hr2 := cc₂.sup_role_eq ⟨0, hp2⟩
    have hget1 : (sys.leftSupMarks cc₁.rL)[0]? = some ((sys.leftSupMarks cc₁.rL).get ⟨0, hp1⟩) := by simp [hp1]
    have hget2 : (sys.leftSupMarks cc₂.rL)[0]? = some ((sys.leftSupMarks cc₂.rL).get ⟨0, hp2⟩) := by simp [hp2]
    rw [hget1, hget2] at hfirst_loc ⊢
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfirst_loc
    congr 1
    rcases h1 : (sys.leftSupMarks cc₁.rL).get ⟨0, hp1⟩ with ⟨s1, g1, r1⟩
    rcases h2 : (sys.leftSupMarks cc₂.rL).get ⟨0, hp2⟩ with ⟨s2, g2, r2⟩
    rw [h1] at hfirst_loc hr1; rw [h2] at hfirst_loc hr2
    exact Prod.ext hfirst_loc.1 (Prod.ext hfirst_loc.2 (hr1.trans hr2.symm))

private lemma supTag1_eq_of_loc_eq {σ : Sig18} {supW : sys.SupWords σ}
    (cc₁ cc₂ : sys.CopyChoice σ supW)
    (hsec_loc : ((sys.leftSupMarks cc₁.rL)[1]?.map fun t => (t.1, t.2.1)) =
                ((sys.leftSupMarks cc₂.rL)[1]?.map fun t => (t.1, t.2.1))) :
    (sys.leftSupMarks cc₁.rL)[1]? = (sys.leftSupMarks cc₂.rL)[1]? := by
  cases σ with
  | none =>
    have l1 : (sys.leftSupMarks cc₁.rL).length = 0 := cc₁.len_sup
    have l2 : (sys.leftSupMarks cc₂.rL).length = 0 := cc₂.len_sup
    rw [List.getElem?_eq_none (by omega : (sys.leftSupMarks cc₁.rL).length ≤ 1),
        List.getElem?_eq_none (by omega : (sys.leftSupMarks cc₂.rL).length ≤ 1)]
  | some pair =>
    rcases pair with ⟨s1, opt2⟩
    cases opt2 with
    | none =>
      have l1 : (sys.leftSupMarks cc₁.rL).length = 1 := cc₁.len_sup
      have l2 : (sys.leftSupMarks cc₂.rL).length = 1 := cc₂.len_sup
      rw [List.getElem?_eq_none (by omega : (sys.leftSupMarks cc₁.rL).length ≤ 1),
          List.getElem?_eq_none (by omega : (sys.leftSupMarks cc₂.rL).length ≤ 1)]
    | some s2 =>
      have hp1 : 1 < (sys.leftSupMarks cc₁.rL).length := by
        have l1 := cc₁.len_sup; simp [sigToList] at l1; omega
      have hp2 : 1 < (sys.leftSupMarks cc₂.rL).length := by
        have l2 := cc₂.len_sup; simp [sigToList] at l2; omega
      have hr1 := cc₁.sup_role_eq ⟨1, hp1⟩
      have hr2 := cc₂.sup_role_eq ⟨1, hp2⟩
      have hget1 : (sys.leftSupMarks cc₁.rL)[1]? = some ((sys.leftSupMarks cc₁.rL).get ⟨1, hp1⟩) := by simp [hp1]
      have hget2 : (sys.leftSupMarks cc₂.rL)[1]? = some ((sys.leftSupMarks cc₂.rL).get ⟨1, hp2⟩) := by simp [hp2]
      rw [hget1, hget2] at hsec_loc ⊢
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsec_loc
      congr 1
      rcases h1v : (sys.leftSupMarks cc₁.rL).get ⟨1, hp1⟩ with ⟨sl1, g1, r1⟩
      rcases h2v : (sys.leftSupMarks cc₂.rL).get ⟨1, hp2⟩ with ⟨sl2, g2, r2⟩
      rw [h1v] at hsec_loc hr1; rw [h2v] at hsec_loc hr2
      exact Prod.ext hsec_loc.1 (Prod.ext hsec_loc.2 (hr1.trans hr2.symm))

/-- **Copy Alignment Lemma 3**: Once full signature `σ` and supply words `supW` agree,
    any two non-separated copy choices matching `sc` are IDENTICAL (`cc₁ = cc₂`)! -/
theorem CopyChoice.eq_of_sup_eq {σ : Sig18} {supW : sys.SupWords σ} {sc : sys.SingleCopySched}
    (cc₁ cc₂ : sys.CopyChoice σ supW)
    (hm₁ : cc₁.matchesSched sc) (hm₂ : cc₂.matchesSched sc)
    (hnl : ¬ PWSeparated cc₁.word cc₂.word) (hnp : ¬ CopyParSeparated cc₁ cc₂) :
    cc₁ = cc₂ := by
  have hfirst_loc := (cc₁.first_sup_agree cc₂ hm₁ hm₂ hnl hnp).1
  have hsec_loc := (cc₁.second_sup_agree cc₂ hm₁ hm₂ hnl hnp rfl).1
  have h0 := supTag0_eq_of_loc_eq cc₁ cc₂ hfirst_loc
  have h1 := supTag1_eq_of_loc_eq cc₁ cc₂ hsec_loc
  have hno_sup := not_supplyWitness_of_eq_prefix (sys.leftSupMarks_len cc₁.rL) (sys.leftSupMarks_len cc₂.rL) h0 h1
  rcases cc₁.eq_rows_or_supplyWitness cc₂ hm₁ hm₂ hnl hnp with ⟨hbp, hrL_h, hrR_h⟩ | hwit
  · -- Now rows `(bp, rL, rR)` agree! Deduce `MC, S, T, T'` agree, then `jwL, jwR` agree, then `z` agrees, then `remL, remR` agree!
    have hMC : sys.altMC cc₁.z = sys.altMC cc₂.z := by
      have h1 := (Finset.mem_filter.mp cc₁.hrL).2.1
      have h2 := (Finset.mem_filter.mp cc₂.hrL).2.1
      have aux : ∀ (i₁ i₂ : Fin 5) (r₁ : sys.LeftRow i₁) (r₂ : sys.LeftRow i₂),
          i₁ = i₂ → HEq r₁ r₂ → sys.leftModeCond r₁ = sys.leftModeCond r₂ := by
        rintro i _ r₁ r₂ rfl h; cases eq_of_heq h; rfl
      rw [← h1, ← h2, aux _ _ _ _ (congrArg leftBlock hbp) hrL_h]
    have hS : sys.altS cc₁.z = sys.altS cc₂.z := by
      have h1 := (Finset.mem_filter.mp cc₁.hrL).2.2.1
      have h2 := (Finset.mem_filter.mp cc₂.hrL).2.2.1
      have aux : ∀ (i₁ i₂ : Fin 5) (r₁ : sys.LeftRow i₁) (r₂ : sys.LeftRow i₂),
          i₁ = i₂ → HEq r₁ r₂ → sys.leftSupMarks r₁ = sys.leftSupMarks r₂ := by
        rintro i _ r₁ r₂ rfl h; cases eq_of_heq h; rfl
      rw [← h1, ← h2, aux _ _ _ _ (congrArg leftBlock hbp) hrL_h]
    have hT : sys.altT cc₁.z = sys.altT cc₂.z := by
      have h1 := (Finset.mem_filter.mp cc₁.hrL).2.2.2
      have h2 := (Finset.mem_filter.mp cc₂.hrL).2.2.2
      have aux : ∀ (i₁ i₂ : Fin 5) (r₁ : sys.LeftRow i₁) (r₂ : sys.LeftRow i₂),
          i₁ = i₂ → HEq r₁ r₂ → sys.leftReqCalls r₁ = sys.leftReqCalls r₂ := by
        rintro i _ r₁ r₂ rfl h; cases eq_of_heq h; rfl
      rw [← h1, ← h2, aux _ _ _ _ (congrArg leftBlock hbp) hrL_h]
    have hT' : sys.altT' cc₁.z = sys.altT' cc₂.z := by
      have h1 := (Finset.mem_filter.mp cc₁.hrR).2
      have h2 := (Finset.mem_filter.mp cc₂.hrR).2
      have aux : ∀ (j₁ j₂ : Fin 5) (r₁ : sys.RightRow j₁) (r₂ : sys.RightRow j₂),
          j₁ = j₂ → HEq r₁ r₂ → sys.rightReqCalls r₁ = sys.rightReqCalls r₂ := by
        rintro j _ r₁ r₂ rfl h; cases eq_of_heq h; rfl
      rw [← h1, ← h2, aux _ _ _ _ (congrArg rightBlock hbp) hrR_h]
    have hreqL_eq : ∀ (i₁ : Fin (sys.altT cc₁.z).length) (i₂ : Fin (sys.altT cc₂.z).length),
        i₁.val = i₂.val → HEq (cc₁.jwL i₁) (cc₂.jwL i₂) ∧ HEq (sys.altReqL cc₁.z i₁) (sys.altReqL cc₂.z i₂) := by
      intro i₁ i₂ hval
      have hslot : ((sys.leftReqCalls cc₁.rL).get (i₁.cast cc₁.len_reqL.symm)).1 =
                   ((sys.leftReqCalls cc₂.rL).get (i₂.cast cc₂.len_reqL.symm)).1 := by
        have aux : ∀ (iA iB : Fin 5) (rA : sys.LeftRow iA) (rB : sys.LeftRow iB)
            (kA : Fin (sys.leftReqCalls rA).length) (kB : Fin (sys.leftReqCalls rB).length),
            iA = iB → HEq rA rB → kA.val = kB.val →
            ((sys.leftReqCalls rA).get kA).1 = ((sys.leftReqCalls rB).get kB).1 := by
          rintro i _ rA rB kA kB rfl h hr
          cases eq_of_heq h; cases Fin.ext hr; rfl
        exact aux _ _ _ _ _ _ (congrArg leftBlock hbp) hrL_h hval
      have hpol : ((sys.altT cc₁.z).get i₁).1 = ((sys.altT cc₂.z).get i₂).1 := by
        have aux : ∀ (l₁ l₂ : List (Pol × Fin 3)) (k₁ : Fin l₁.length) (k₂ : Fin l₂.length),
            l₁ = l₂ → k₁.val = k₂.val → (l₁.get k₁).1 = (l₂.get k₂).1 := by
          rintro l _ k₁ k₂ rfl hv; cases Fin.ext hv; rfl
        exact aux _ _ i₁ i₂ hT hval
      have hjw : HEq (cc₁.jwL i₁) (cc₂.jwL i₂) := by
        by_contra hne
        rcases cc₁.sep_of_joint_ne_left cc₂ hm₁ hm₂ i₁ i₂ hslot hpol hne with hl | hp
        · exact hnl hl
        · exact hnp hp
      refine ⟨hjw, ?_⟩
      -- Both instruction (from sc) and parRoles (from jointParRoles of equal jw) agree!
      have hinst1 := hm₁.2.2.1 i₁
      have hinst2 := hm₂.2.2.1 i₂
      have hinst : HEq (sys.altReqL cc₁.z i₁).1 (sys.altReqL cc₂.z i₂).1 := by
        have hpol_c1 := sys.leftReqCalls_pol cc₁.rL _ (List.get_mem _ (i₁.cast cc₁.len_reqL.symm))
        have hpol_c2 := sys.leftReqCalls_pol cc₂.rL _ (List.get_mem _ (i₂.cast cc₂.len_reqL.symm))
        have hg1 := congrArg Prod.fst (cc₁.reqL_snd_eq (i₁.cast cc₁.len_reqL.symm))
        have hg2 := congrArg Prod.fst (cc₂.reqL_snd_eq (i₂.cast cc₂.len_reqL.symm))
        have hcast1 : ((i₁.cast cc₁.len_reqL.symm).cast cc₁.len_reqL) = i₁ := by ext; rfl
        have hcast2 : ((i₂.cast cc₂.len_reqL.symm).cast cc₂.len_reqL) = i₂ := by ext; rfl
        rw [hcast1] at hg1; rw [hcast2] at hg2
        have hsub : (⟨((sys.leftReqCalls cc₁.rL).get (i₁.cast cc₁.len_reqL.symm)).2.1, hpol_c1⟩ : sys.ReqPol) =
                    ⟨((sys.leftReqCalls cc₂.rL).get (i₂.cast cc₂.len_reqL.symm)).2.1, hpol_c2⟩ :=
          Subtype.ext (hg1.trans (hpol.trans hg2.symm))
        have hsc : HEq
            (sc.req false ((sys.leftReqCalls cc₁.rL).get (i₁.cast cc₁.len_reqL.symm)).1
              ⟨((sys.leftReqCalls cc₁.rL).get (i₁.cast cc₁.len_reqL.symm)).2.1, hpol_c1⟩)
            (sc.req false ((sys.leftReqCalls cc₂.rL).get (i₂.cast cc₂.len_reqL.symm)).1
              ⟨((sys.leftReqCalls cc₂.rL).get (i₂.cast cc₂.len_reqL.symm)).2.1, hpol_c2⟩) := by
          rw [hslot, hsub]
        exact hinst1.symm.trans (hsc.trans hinst2)
      have hpr1 := (cc₁.hjwL i₁).2.2
      have hpr2 := (cc₂.hjwL i₂).2.2
      have aux : ∀ (s₁ s₂ : Slot) (gA gB : Pol)
          (rA : Σ inst : sys.ReqInstr gA, Fin (sys.reqParPools gA inst).length → Option Role)
          (rB : Σ inst : sys.ReqInstr gB, Fin (sys.reqParPools gB inst).length → Option Role)
          (wA : JointWord (sys.reqParPools gA rA.1)) (wB : JointWord (sys.reqParPools gB rB.1)),
          s₁ = s₂ → gA = gB → HEq rA.1 rB.1 → HEq wA wB →
          sys.jointParRoles false s₁ wA = rA.2 → sys.jointParRoles false s₂ wB = rB.2 →
          HEq rA rB := by
        rintro s _ g _ ⟨iA, pA⟩ ⟨iB, pB⟩ wA wB rfl rfl hI hW h1 h2
        cases eq_of_heq hI
        cases eq_of_heq hW
        have : pA = pB := h1.symm.trans h2
        subst this; rfl
      exact aux _ _ _ _ _ _ _ _ hslot hpol hinst hjw hpr1 hpr2
    have hreqR_eq : ∀ (i₁ : Fin (sys.altT' cc₁.z).length) (i₂ : Fin (sys.altT' cc₂.z).length),
        i₁.val = i₂.val → HEq (cc₁.jwR i₁) (cc₂.jwR i₂) ∧ HEq (sys.altReqR cc₁.z i₁) (sys.altReqR cc₂.z i₂) := by
      intro i₁ i₂ hval
      have hslot : ((sys.rightReqCalls cc₁.rR).get (i₁.cast cc₁.len_reqR.symm)).1 =
                   ((sys.rightReqCalls cc₂.rR).get (i₂.cast cc₂.len_reqR.symm)).1 := by
        have aux : ∀ (jA jB : Fin 5) (rA : sys.RightRow jA) (rB : sys.RightRow jB)
            (kA : Fin (sys.rightReqCalls rA).length) (kB : Fin (sys.rightReqCalls rB).length),
            jA = jB → HEq rA rB → kA.val = kB.val →
            ((sys.rightReqCalls rA).get kA).1 = ((sys.rightReqCalls rB).get kB).1 := by
          rintro j _ rA rB kA kB rfl h hr
          cases eq_of_heq h; cases Fin.ext hr; rfl
        exact aux _ _ _ _ _ _ (congrArg rightBlock hbp) hrR_h hval
      have hpol : ((sys.altT' cc₁.z).get i₁).1 = ((sys.altT' cc₂.z).get i₂).1 := by
        have aux : ∀ (l₁ l₂ : List (Pol × Fin 3)) (k₁ : Fin l₁.length) (k₂ : Fin l₂.length),
            l₁ = l₂ → k₁.val = k₂.val → (l₁.get k₁).1 = (l₂.get k₂).1 := by
          rintro l _ k₁ k₂ rfl hv; cases Fin.ext hv; rfl
        exact aux _ _ i₁ i₂ hT' hval
      have hjw : HEq (cc₁.jwR i₁) (cc₂.jwR i₂) := by
        by_contra hne
        rcases cc₁.sep_of_joint_ne_right cc₂ hm₁ hm₂ i₁ i₂ hslot hpol hne with hl | hp
        · exact hnl hl
        · exact hnp hp
      refine ⟨hjw, ?_⟩
      have hinst1 := hm₁.2.2.2 i₁
      have hinst2 := hm₂.2.2.2 i₂
      have hinst : HEq (sys.altReqR cc₁.z i₁).1 (sys.altReqR cc₂.z i₂).1 := by
        have hpol_c1 := sys.rightReqCalls_pol cc₁.rR _ (List.get_mem _ (i₁.cast cc₁.len_reqR.symm))
        have hpol_c2 := sys.rightReqCalls_pol cc₂.rR _ (List.get_mem _ (i₂.cast cc₂.len_reqR.symm))
        have hg1 := congrArg Prod.fst (cc₁.reqR_snd_eq (i₁.cast cc₁.len_reqR.symm))
        have hg2 := congrArg Prod.fst (cc₂.reqR_snd_eq (i₂.cast cc₂.len_reqR.symm))
        have hcast1 : ((i₁.cast cc₁.len_reqR.symm).cast cc₁.len_reqR) = i₁ := by ext; rfl
        have hcast2 : ((i₂.cast cc₂.len_reqR.symm).cast cc₂.len_reqR) = i₂ := by ext; rfl
        rw [hcast1] at hg1; rw [hcast2] at hg2
        have hsub : (⟨((sys.rightReqCalls cc₁.rR).get (i₁.cast cc₁.len_reqR.symm)).2.1, hpol_c1⟩ : sys.ReqPol) =
                    ⟨((sys.rightReqCalls cc₂.rR).get (i₂.cast cc₂.len_reqR.symm)).2.1, hpol_c2⟩ :=
          Subtype.ext (hg1.trans (hpol.trans hg2.symm))
        have hsc : HEq
            (sc.req true ((sys.rightReqCalls cc₁.rR).get (i₁.cast cc₁.len_reqR.symm)).1
              ⟨((sys.rightReqCalls cc₁.rR).get (i₁.cast cc₁.len_reqR.symm)).2.1, hpol_c1⟩)
            (sc.req true ((sys.rightReqCalls cc₂.rR).get (i₂.cast cc₂.len_reqR.symm)).1
              ⟨((sys.rightReqCalls cc₂.rR).get (i₂.cast cc₂.len_reqR.symm)).2.1, hpol_c2⟩) := by
          rw [hslot, hsub]
        exact hinst1.symm.trans (hsc.trans hinst2)
      have hpr1 := (cc₁.hjwR i₁).2.2
      have hpr2 := (cc₂.hjwR i₂).2.2
      have aux : ∀ (s₁ s₂ : Slot) (gA gB : Pol)
          (rA : Σ inst : sys.ReqInstr gA, Fin (sys.reqParPools gA inst).length → Option Role)
          (rB : Σ inst : sys.ReqInstr gB, Fin (sys.reqParPools gB inst).length → Option Role)
          (wA : JointWord (sys.reqParPools gA rA.1)) (wB : JointWord (sys.reqParPools gB rB.1)),
          s₁ = s₂ → gA = gB → HEq rA.1 rB.1 → HEq wA wB →
          sys.jointParRoles true s₁ wA = rA.2 → sys.jointParRoles true s₂ wB = rB.2 →
          HEq rA rB := by
        rintro s _ g _ ⟨iA, pA⟩ ⟨iB, pB⟩ wA wB rfl rfl hI hW h1 h2
        cases eq_of_heq hI
        cases eq_of_heq hW
        have : pA = pB := h1.symm.trans h2
        subst this; rfl
      exact aux _ _ _ _ _ _ _ _ hslot hpol hinst hjw hpr1 hpr2
    have hz : cc₁.z = cc₂.z := by
      apply sys.alt_ext cc₁.z cc₂.z hbp hMC hS hT hT'
      · have aux : ∀ (l₁ l₂ : List (Pol × Fin 3))
            (f₁ : ∀ i : Fin l₁.length, Σ inst : sys.ReqInstr (l₁.get i).1, Fin (sys.reqParPools (l₁.get i).1 inst).length → Option Role)
            (f₂ : ∀ i : Fin l₂.length, Σ inst : sys.ReqInstr (l₂.get i).1, Fin (sys.reqParPools (l₂.get i).1 inst).length → Option Role),
            l₁ = l₂ → (∀ i₁ i₂, i₁.val = i₂.val → HEq (f₁ i₁) (f₂ i₂)) → HEq f₁ f₂ := by
          rintro l _ f₁ f₂ rfl hf
          apply heq_of_eq; funext i; exact eq_of_heq (hf i i rfl)
        exact aux _ _ _ _ hT (fun i₁ i₂ hv => (hreqL_eq i₁ i₂ hv).2)
      · have aux : ∀ (l₁ l₂ : List (Pol × Fin 3))
            (f₁ : ∀ i : Fin l₁.length, Σ inst : sys.ReqInstr (l₁.get i).1, Fin (sys.reqParPools (l₁.get i).1 inst).length → Option Role)
            (f₂ : ∀ i : Fin l₂.length, Σ inst : sys.ReqInstr (l₂.get i).1, Fin (sys.reqParPools (l₂.get i).1 inst).length → Option Role),
            l₁ = l₂ → (∀ i₁ i₂, i₁.val = i₂.val → HEq (f₁ i₁) (f₂ i₂)) → HEq f₁ f₂ := by
          rintro l _ f₁ f₂ rfl hf
          apply heq_of_eq; funext i; exact eq_of_heq (hf i i rfl)
        exact aux _ _ _ _ hT' (fun i₁ i₂ hv => (hreqR_eq i₁ i₂ hv).2)
    -- Now `z, rL, rR` are equal; destructure `cc₁` and `cc₂` to prove `remL, remR, jwL, jwR` equal!
    rcases cc₁ with ⟨z₁, rL₁, hrL₁, rR₁, hrR₁, remL₁, hremL₁, remR₁, hremR₁, hsupW₁, jwL₁, hjwL₁, jwR₁, hjwR₁⟩
    rcases cc₂ with ⟨z₂, rL₂, hrL₂, rR₂, hrR₂, remL₂, hremL₂, remR₂, hremR₂, hsupW₂, jwL₂, hjwL₂, jwR₂, hjwR₂⟩
    dsimp only at hz hrL_h hrR_h hreqL_eq hreqR_eq
    subst hz
    cases eq_of_heq hrL_h
    cases eq_of_heq hrR_h
    have hremL_eq : remL₁ = remL₂ := by
      by_contra hne
      apply hnl
      apply pwSeparated_mergePW_left
      rcases sys.leftRemCode_valid rL₁ remL₁ hremL₁ remL₂ hremL₂ hne with ⟨c, a, b, ha, hb, hna⟩
      exact ⟨c, a, b, mergePW_eq_left ha, mergePW_eq_left hb, hna⟩
    have hremR_eq : remR₁ = remR₂ := by
      by_contra hne
      apply hnl
      apply pwSeparated_mergePW_right
        (CopyChoice.left_right_disjoint ⟨z₁, rL₁, hrL₁, rR₁, hrR₁, remL₁, hremL₁, remR₁, hremR₁, hsupW₁, jwL₁, hjwL₁, jwR₁, hjwR₁⟩)
        (CopyChoice.left_right_disjoint ⟨z₁, rL₁, hrL₂, rR₁, hrR₂, remL₂, hremL₂, remR₂, hremR₂, hsupW₂, jwL₂, hjwL₂, jwR₂, hjwR₂⟩)
      rcases sys.rightRemCode_valid rR₁ remR₁ hremR₁ remR₂ hremR₂ hne with ⟨c, a, b, ha, hb, hna⟩
      exact ⟨c, a, b, mergePW_eq_left ha, mergePW_eq_left hb, hna⟩
    have hjwL_eq : jwL₁ = jwL₂ := by
      funext i
      exact eq_of_heq (hreqL_eq i i rfl).1
    have hjwR_eq : jwR₁ = jwR₂ := by
      funext i
      exact eq_of_heq (hreqR_eq i i rfl).1
    subst hremL_eq; subst hremR_eq; subst hjwL_eq; subst hjwR_eq
    rfl
  · exact False.elim (hno_sup hwit)

end BilateralSystem

end C9aShannon
