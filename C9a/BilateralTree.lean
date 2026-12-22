module

public import C9a.BilateralStep

@[expose] public section

namespace C9aShannon

open scoped Nat

/-!
# Recursive Bilateral Matching Tree & Main Theorem (`C9a/BilateralTree.lean`)

Completes the full unconditional abstract Bilateral Matching Theorem:
1. Non-dependent recursive coordinate spaces `SubtreeCoord`, `RootCoord` and schedule spaces
   `SubtreeSched`, `RootSched` with exact probability sums `= 1`.
2. Inductive valid assignment spaces `ValidSubtree` and `ValidRoot` using non-dependent
   exact-count pool proposals `p1`, `p2` and sequential rank reservation `runSeqState`.
3. Complete Alignment Theorem (`alignment_subtree`, `alignment_root`): for any fixed schedule,
   all distinct valid assignments separate (`IsPartialCode`).
4. Exact Expected Weight Recursion (`expected_weight_subtree`, `expected_weight_root`)
   combining `node_local_completion_bound`, `step_matching_prob`, `batch_step_weight_bound`,
   `node_AB_ge_rho_pow`, and `leaf_A_ge_rho_div_card_pow`.
5. Asymptotic parameter choice `(L, R, h, kN)` yielding `E_root > 1`, hence a fixed schedule
   with a partial code of weight `> 1`, hence `certifiedBilateral_exists_indepSet` and
   `certifiedBilateral_lt_shannonCapacity` (`sys.t < shannonCapacityC7`).
-/

namespace BilateralTree

open BilateralSystem (castWord5 firstSigPool firstSigTyp secondSigPool)

/-! ## 1. Canonical Exact-Count & Order-Embedding Helpers -/

/-- Canonical map `Fin (∑ i, c i) → ι` achieving exact fiber counts `c i`. -/
noncomputable def canonicalOfCounts {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℕ) :
    Fin (∑ i : ι, c i) → ι :=
  let e : (Σ i : ι, Fin (c i)) ≃ Fin (∑ i : ι, c i) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_sigma]; simp_rw [Fintype.card_fin])
  fun k => (e.symm k).1

lemma canonicalOfCounts_card {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℕ) (i : ι) :
    (Finset.univ.filter fun k : Fin (∑ j : ι, c j) => canonicalOfCounts c k = i).card = c i := by
  let e : (Σ j : ι, Fin (c j)) ≃ Fin (∑ j : ι, c j) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_sigma]; simp_rw [Fintype.card_fin])
  rw [← Fintype.card_fin (c i), ← Fintype.card_coe]
  symm
  refine Fintype.card_of_bijective (f := fun x : Fin (c i) =>
    ⟨e ⟨i, x⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [canonicalOfCounts, e]⟩⟩) ?_
  constructor
  · intro x y hEq
    have h1 := e.injective (congrArg Subtype.val hEq)
    exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2
  · rintro ⟨k, hk⟩
    have h1 : (e.symm k).1 = i := (Finset.mem_filter.mp hk).2
    refine ⟨h1 ▸ (e.symm k).2, ?_⟩
    apply Subtype.ext
    dsimp only
    have hsig : (⟨i, h1 ▸ (e.symm k).2⟩ : Σ j : ι, Fin (c j)) = e.symm k := by
      refine Sigma.ext h1.symm ?_
      have aux : ∀ (a b : ι) (hab : a = b) (v : Fin (c a)), HEq (hab ▸ v : Fin (c b)) v := by
        rintro a _ rfl _; rfl
      exact aux _ _ h1 _
    rw [hsig, Equiv.apply_symm_apply]

/-- Polymorphic cast version of `canonicalOfCounts` (avoids `whnf` on large `Fintype`s like `Sig18`). -/
noncomputable def canonicalOfCountsCast {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℕ) (n : ℕ) (hsum : ∑ j : ι, c j = n) : Fin n → ι :=
  fun k => canonicalOfCounts c (k.cast hsum.symm)

lemma canonicalOfCountsCast_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℕ) (n : ℕ) (hsum : ∑ j : ι, c j = n) (i : ι) :
    (Finset.univ.filter fun k : Fin n => canonicalOfCountsCast c n hsum k = i).card = c i := by
  have heq : (Finset.univ.filter fun k : Fin n => canonicalOfCountsCast c n hsum k = i).card =
      (Finset.univ.filter fun k : Fin (∑ j : ι, c j) => canonicalOfCounts c k = i).card := by
    refine Finset.card_bij (fun k _ => k.cast hsum.symm) ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_filter] at hk ⊢; exact ⟨Finset.mem_univ _, hk.2⟩
    · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro k hk
      refine ⟨k.cast hsum, ?_, by ext; rfl⟩
      rw [Finset.mem_filter] at hk ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      unfold canonicalOfCountsCast
      have hc : (k.cast hsum).cast hsum.symm = k := by ext; rfl
      rw [hc]; exact hk.2
  rw [heq, canonicalOfCounts_card]

/-- Canonical deterministic bijection `Fin m ≃ {x : Fin W // P x}` via `Finset.orderEmbOfFin`. -/
noncomputable def filterEquiv {W m : ℕ} (P : Fin W → Prop) [DecidablePred P]
    (hcard : (Finset.univ.filter P).card = m) :
    Fin m ≃ {x : Fin W // P x} :=
  let emb := (Finset.univ.filter P).orderEmbOfFin hcard
  have hinj : Function.Injective (fun i : Fin m =>
      (⟨emb i, (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ hcard i)).2⟩ : {x : Fin W // P x})) := by
    intro i j hEq
    exact emb.injective (Subtype.mk.inj hEq)
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj, by rw [Fintype.card_fin, Fintype.card_subtype, hcard]⟩)

lemma filterEquiv_congr {W m : ℕ} {P₁ P₂ : Fin W → Prop} [d₁ : DecidablePred P₁] [d₂ : DecidablePred P₂]
    (h₁ : (Finset.univ.filter P₁).card = m) (h₂ : (Finset.univ.filter P₂).card = m)
    (hP : P₁ = P₂) (i : Fin m) :
    (filterEquiv P₁ h₁ i).1 = (filterEquiv P₂ h₂ i).1 := by
  subst hP
  cases Subsingleton.elim d₁ d₂
  rfl

/-- Supply-word separation hook: if two `CopyChoice`s do not separate on `CopyCoord` and agree
    on pool and physical slot at supply mark index `(idx₁, idx₂)`, then their supply words
    do not separate on `Word5`! -/
lemma not_sep_supWord_of_slot_eq {sys : BilateralSystem}
    {σ₁ : Sig18} {supW₁ : sys.SupWords σ₁} {σ₂ : Sig18} {supW₂ : sys.SupWords σ₂}
    (cc₁ : sys.CopyChoice σ₁ supW₁) (cc₂ : sys.CopyChoice σ₂ supW₂)
    (hnl : ¬ PWSeparated cc₁.word cc₂.word)
    (idx₁ : Fin (sigToList σ₁).length) (idx₂ : Fin (sigToList σ₂).length)
    (hpool : ((sigToList σ₁).get idx₁).1 = ((sigToList σ₂).get idx₂).1)
    (hslot : ((sys.leftSupMarks cc₁.rL).get (idx₁.cast cc₁.len_sup.symm)).1 =
             ((sys.leftSupMarks cc₂.rL).get (idx₂.cast cc₂.len_sup.symm)).1) :
    ¬ PWSeparated (castWord5 hpool (supW₁ idx₁).1) (supW₂ idx₂).1 := by
  intro hsep
  apply hnl
  apply pwSeparated_mergePW_left
  let j₁ : Fin (sys.leftSupMarks cc₁.rL).length := idx₁.cast cc₁.len_sup.symm
  let j₂ : Fin (sys.leftSupMarks cc₂.rL).length := idx₂.cast cc₂.len_sup.symm
  have hcast1 : j₁.cast cc₁.len_sup = idx₁ := by ext; rfl
  have hcast2 : j₂.cast cc₂.len_sup = idx₂ := by ext; rfl
  let wEmb₁ : PartialWord CopyCoord :=
    embedSlotPrefix false ((sys.leftSupMarks cc₁.rL).get j₁).1
      (by
        have hw := cc₁.hsupW (j₁.cast cc₁.len_sup)
        have hpol := sys.leftSupMarks_width_le cc₁.rL j₁
        have hc : ((j₁.cast cc₁.len_sup).cast cc₁.len_sup.symm) = j₁ := by ext; rfl
        rw [hw]; simpa [hc] using hpol)
      (supW₁ (j₁.cast cc₁.len_sup)).1
  let wEmb₂ : PartialWord CopyCoord :=
    embedSlotPrefix false ((sys.leftSupMarks cc₂.rL).get j₂).1
      (by
        have hw := cc₂.hsupW (j₂.cast cc₂.len_sup)
        have hpol := sys.leftSupMarks_width_le cc₂.rL j₂
        have hc : ((j₂.cast cc₂.len_sup).cast cc₂.len_sup.symm) = j₂ := by ext; rfl
        rw [hw]; simpa [hc] using hpol)
      (supW₂ (j₂.cast cc₂.len_sup)).1
  have hm₁ : wEmb₁ ∈ cc₁.remL ::
      ((List.ofFn fun idx : Fin (sys.leftSupMarks cc₁.rL).length =>
          embedSlotPrefix false ((sys.leftSupMarks cc₁.rL).get idx).1
            (by
              have hw := cc₁.hsupW (idx.cast cc₁.len_sup)
              have hpol := sys.leftSupMarks_width_le cc₁.rL idx
              have hc : ((idx.cast cc₁.len_sup).cast cc₁.len_sup.symm) = idx := by ext; rfl
              rw [hw]; simpa [hc] using hpol)
            (supW₁ (idx.cast cc₁.len_sup)).1) ++
       (List.ofFn fun idx : Fin (sys.altT cc₁.z).length => (cc₁.jwL idx).loc)) :=
    List.Mem.tail _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j₁, rfl⟩))
  have hm₂ : wEmb₂ ∈ cc₂.remL ::
      ((List.ofFn fun idx : Fin (sys.leftSupMarks cc₂.rL).length =>
          embedSlotPrefix false ((sys.leftSupMarks cc₂.rL).get idx).1
            (by
              have hw := cc₂.hsupW (idx.cast cc₂.len_sup)
              have hpol := sys.leftSupMarks_width_le cc₂.rL idx
              have hc : ((idx.cast cc₂.len_sup).cast cc₂.len_sup.symm) = idx := by ext; rfl
              rw [hw]; simpa [hc] using hpol)
            (supW₂ (idx.cast cc₂.len_sup)).1) ++
       (List.ofFn fun idx : Fin (sys.altT cc₂.z).length => (cc₂.jwL idx).loc)) :=
    List.Mem.tail _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j₂, rfl⟩))
  -- Extract separating coordinate in `Word5` and push into `CopyCoord` via `pwSeparated_embedSlotPrefix`!
  have hsep_emb : PWSeparated wEmb₁ wEmb₂ := by
    have aux : ∀ (k₁ k₂ : Pool) (hk : k₁ = k₂) (s₁ s₂ : Slot) (hs : s₁ = s₂)
        (h1 : poolWidth k₁ ≤ slotWidth s₁) (h2 : poolWidth k₂ ≤ slotWidth s₂)
        (u₁ : Word5 (poolWidth k₁)) (u₂ : Word5 (poolWidth k₂)),
        PWSeparated (castWord5 hk u₁) u₂ →
        PWSeparated (embedSlotPrefix false s₁ h1 u₁) (embedSlotPrefix false s₂ h2 u₂) := by
      rintro k _ rfl s _ rfl h1 h2 u₁ u₂ hsp
      exact pwSeparated_embedSlotPrefix false s h1 hsp
    have hpool' : ((sigToList σ₁).get (j₁.cast cc₁.len_sup)).1 =
                  ((sigToList σ₂).get (j₂.cast cc₂.len_sup)).1 := by
      rw [hcast1, hcast2]; exact hpool
    have hsep' : PWSeparated (castWord5 hpool' (supW₁ (j₁.cast cc₁.len_sup)).1)
        (supW₂ (j₂.cast cc₂.len_sup)).1 := by
      have aux_s : ∀ (a₁ : Fin (sigToList σ₁).length) (a₂ : Fin (sigToList σ₂).length)
          (h₁ : a₁ = idx₁) (h₂ : a₂ = idx₂)
          (hp : ((sigToList σ₁).get a₁).1 = ((sigToList σ₂).get a₂).1),
          PWSeparated (castWord5 hp (supW₁ a₁).1) (supW₂ a₂).1 := by
        rintro _ _ rfl rfl _; exact hsep
      exact aux_s _ _ hcast1 hcast2 hpool'
    exact aux _ _ hpool' _ _ hslot _ _ _ _ hsep'
  rcases hsep_emb with ⟨c, a, b, ha, hb, hna⟩
  exact ⟨c, a, b, mergePWList_eq_of_mem cc₁.left_pieces_pw hm₁ ha,
         mergePWList_eq_of_mem cc₂.left_pieces_pw hm₂ hb, hna⟩

/-- Helper: `specCount` of a `Word5 (poolWidth k)` is at most `45` (since `poolWidth k ≤ 9`). -/
lemma specCount_word5_le (k : Pool) (w : Word5 (poolWidth k)) : specCount w ≤ 45 := by
  have h1 := specCount_le_card w
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
  have hpw := poolWidth_le k
  omega

/-- Helper: fixed supply words for signature `σ` using `sys.defaultWord`. -/
def fixedSupWords (sys : BilateralSystem) (σ : Sig18) : sys.SupWords σ :=
  fun idx => sys.defaultWord ((sigToList σ).get idx).1 ((sigToList σ).get idx).2

lemma specCount_fixedSupWords_le (sys : BilateralSystem) (σ : Sig18) :
    (∑ idx : Fin (sigToList σ).length, specCount (fixedSupWords sys σ idx).1) ≤ 90 := by
  have hle : ∀ idx : Fin (sigToList σ).length, specCount (fixedSupWords sys σ idx).1 ≤ 45 :=
    fun idx => specCount_word5_le _ _
  have hlen : (sigToList σ).length ≤ 2 := by
    cases σ with
    | none => simp [sigToList]
    | some p => rcases p with ⟨s, ot⟩; cases ot <;> simp [sigToList]
  calc (∑ idx : Fin (sigToList σ).length, specCount (fixedSupWords sys σ idx).1)
      ≤ ∑ _idx : Fin (sigToList σ).length, 45 := Finset.sum_le_sum fun idx _ => hle idx
    _ = (sigToList σ).length * 45 := by simp
    _ ≤ 2 * 45 := Nat.mul_le_mul_right 45 hlen
    _ = 90 := by norm_num

/-! ## 2. Recursive Tree Parameters, Coordinates, and Schedules -/

section TreeParams

variable (sys : CertifiedBilateralSystem) (L R kN : ℕ)

/-- Branching factor `F = L * R`. -/
abbrev F : ℕ := L * R

/-- Node copy-count multiplier at subtree height `rem`: `multAt rem = kN * F ^ rem`. -/
abbrev multAt (rem : ℕ) : ℕ := kN * (F L R) ^ rem

/-- Main copies in a node at height `rem`: `nCopy rem = multAt rem * sys.Z`. -/
abbrev nCopy (rem : ℕ) : ℕ := multAt L R kN rem * sys.Z

/-- Reserved parent slots per pool exposed by one child of height `rem`: `3456 * nCopy rem`. -/
abbrev mStep (rem : ℕ) : ℕ := 3456 * nCopy sys L R kN rem

/-- Single-batch multiplier at height `rem + 1`: `batchMult rem = R * multAt rem`. -/
abbrev batchMult (rem : ℕ) : ℕ := R * multAt L R kN rem

/-- Main copies in one batch at height `rem + 1`: `W = batchMult rem * sys.Z`. -/
abbrev batchW (rem : ℕ) : ℕ := batchMult L R kN rem * sys.Z

lemma L_mul_batchMult (rem : ℕ) :
    L * batchMult L R kN rem = multAt L R kN (rem + 1) := by
  unfold batchMult multAt F
  ring

lemma L_mul_batchW (rem : ℕ) :
    L * batchW sys L R kN rem = nCopy sys L R kN (rem + 1) := by
  unfold batchW nCopy
  rw [← mul_assoc, L_mul_batchMult]

lemma multAt_pos (hL : 0 < L) (hR : 0 < R) (hkN : 0 < kN) (rem : ℕ) :
    0 < multAt L R kN rem :=
  Nat.mul_pos hkN (pow_pos (Nat.mul_pos hL hR) rem)

lemma batchMult_pos (hL : 0 < L) (hR : 0 < R) (hkN : 0 < kN) (rem : ℕ) :
    0 < batchMult L R kN rem :=
  Nat.mul_pos hR (multAt_pos L R kN hL hR hkN rem)

lemma mStep_pos (hL : 0 < L) (hR : 0 < R) (hkN : 0 < kN) (rem : ℕ) :
    0 < mStep sys L R kN rem :=
  Nat.mul_pos (by omega) (Nat.mul_pos (multAt_pos L R kN hL hR hkN rem) sys.hZ_pos)

/-- Non-dependent recursive coordinate type of a height-`rem` subtree. -/
@[reducible] def SubtreeCoord : ℕ → Type
  | 0 => Fin (nCopy sys L R kN 0) × CopyCoord
  | rem + 1 =>
    (Fin L × Fin (batchW sys L R kN rem) × CopyCoord) ⊕
    (Σ k : Pool, Σ s : Typ, Fin (batchMult L R kN rem * sys.toBilateralSystem.psPool s (some k)) × ExtraCoord) ⊕
    (Fin L × Fin R × SubtreeCoord rem)

instance instFintypeSubtreeCoord : ∀ rem, Fintype (SubtreeCoord sys L R kN rem)
  | 0 => inferInstanceAs (Fintype (Fin _ × CopyCoord))
  | rem + 1 =>
    let _ := instFintypeSubtreeCoord rem
    inferInstanceAs (Fintype ((_ × _ × CopyCoord) ⊕ _ ⊕ (_ × _ × SubtreeCoord sys L R kN rem)))

open scoped Classical in
noncomputable instance instDecEqSubtreeCoord (rem : ℕ) : DecidableEq (SubtreeCoord sys L R kN rem) :=
  Classical.decEq _

/-- Root coordinate type for a height-`h + 1` tree (`F = L * R` children of height `h`). -/
abbrev RootCoord (h : ℕ) : Type :=
  (Σ k : Pool, Fin (multAt L R kN (h + 1) * sys.toBilateralSystem.B_pool k + mStep sys L R kN h) × ExtraCoord) ⊕
  (Fin L × Fin R × SubtreeCoord sys L R kN h)

open scoped Classical in
/-- Canonical global `Fintype` instance for `StepPerm` (avoids duplicate-instance `whnf`). -/
noncomputable instance instFintypeStepPerm {mult mStep : ℕ} {k : Pool} :
    Fintype (sys.toBilateralSystem.StepPerm mult mStep k) :=
  @Equiv.instFintype _ _ (Classical.decEq _) (Classical.decEq _) inferInstance inferInstance

/-- Non-dependent recursive schedule type of a height-`rem` subtree. -/
@[reducible] def SubtreeSched : ℕ → Type
  | 0 => Fin (nCopy sys L R kN 0) → sys.toBilateralSystem.SingleCopySched
  | rem + 1 =>
    (Fin L → Fin R → SubtreeSched rem) ×
    (Fin L → ∀ k : Pool, sys.toBilateralSystem.StepPerm (batchMult L R kN rem) (mStep sys L R kN rem) k) ×
    (Fin L → Fin (batchW sys L R kN rem) → sys.toBilateralSystem.SingleCopySched)

open scoped Classical in
noncomputable instance instFintypeSubtreeSched : ∀ rem, Fintype (SubtreeSched sys L R kN rem)
  | 0 => inferInstanceAs (Fintype (Fin _ → _))
  | rem + 1 =>
    let _ := instFintypeSubtreeSched rem
    inferInstanceAs (Fintype ((Fin L → Fin R → SubtreeSched sys L R kN rem) × _ × _))

/-- Exact probability of a subtree schedule `sc : SubtreeSched rem`. -/
noncomputable def schedProb : ∀ {rem : ℕ}, SubtreeSched sys L R kN rem → ℝ
  | 0, nS => ∏ c : Fin (nCopy sys L R kN 0), sys.toBilateralSystem.singleCopyProb (nS c)
  | rem + 1, (cS, _pS, nS) =>
    (∏ l : Fin L, ∏ r : Fin R, schedProb (cS l r)) *
    (∏ _l : Fin L, ∏ k : Pool,
      (Fintype.card (sys.toBilateralSystem.StepPerm (batchMult L R kN rem) (mStep sys L R kN rem) k) : ℝ)⁻¹) *
    (∏ l : Fin L, ∏ c : Fin (batchW sys L R kN rem), sys.toBilateralSystem.singleCopyProb (nS l c))

lemma schedProb_nonneg : ∀ {rem : ℕ} (sc : SubtreeSched sys L R kN rem),
    0 ≤ schedProb sys L R kN sc
  | 0, nS => Finset.prod_nonneg fun c _ => sys.toBilateralSystem.singleCopyProb_nonneg (nS c)
  | rem + 1, (cS, _, nS) => by
    dsimp only [schedProb]
    apply mul_nonneg (mul_nonneg _ _) _
    · exact Finset.prod_nonneg fun l _ => Finset.prod_nonneg fun r _ => schedProb_nonneg (cS l r)
    · exact Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact Finset.prod_nonneg fun l _ => Finset.prod_nonneg fun c _ =>
        sys.toBilateralSystem.singleCopyProb_nonneg (nS l c)

lemma sum_schedProb : ∀ (rem : ℕ),
    ∑ sc : SubtreeSched sys L R kN rem, schedProb sys L R kN sc = 1
  | 0 => by
    change ∑ nS : Fin (nCopy sys L R kN 0) → sys.toBilateralSystem.SingleCopySched,
      ∏ c : Fin (nCopy sys L R kN 0), sys.toBilateralSystem.singleCopyProb (nS c) = 1
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun _ _ => sys.toBilateralSystem.sum_singleCopyProb
  | rem + 1 => by
    have ih := sum_schedProb rem
    change ∑ sc : (Fin L → Fin R → SubtreeSched sys L R kN rem) ×
        (Fin L → ∀ k : Pool, sys.toBilateralSystem.StepPerm (batchMult L R kN rem) (mStep sys L R kN rem) k) ×
        (Fin L → Fin (batchW sys L R kN rem) → sys.toBilateralSystem.SingleCopySched),
        (∏ l : Fin L, ∏ r : Fin R, schedProb sys L R kN (sc.1 l r)) *
        (∏ _l : Fin L, ∏ k : Pool,
          (Fintype.card (sys.toBilateralSystem.StepPerm (batchMult L R kN rem) (mStep sys L R kN rem) k) : ℝ)⁻¹) *
        (∏ l : Fin L, ∏ c : Fin (batchW sys L R kN rem), sys.toBilateralSystem.singleCopyProb (sc.2.2 l c)) = 1
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have h1 : (∑ cS : Fin L → Fin R → SubtreeSched sys L R kN rem,
        ∏ l : Fin L, ∏ r : Fin R, schedProb sys L R kN (cS l r)) = 1 := by
      have hL_f := (Fintype.prod_sum (fun (_ : Fin L) (g : Fin R → SubtreeSched sys L R kN rem) =>
        ∏ r : Fin R, schedProb sys L R kN (g r))).symm
      rw [hL_f]
      refine Finset.prod_eq_one fun _ _ => ?_
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun _ _ => ih
    have h2 : (∑ _pS : Fin L → ∀ k : Pool,
          sys.toBilateralSystem.StepPerm (batchMult L R kN rem) (mStep sys L R kN rem) k,
        ∏ _l : Fin L, ∏ k : Pool,
          (Fintype.card (sys.toBilateralSystem.StepPerm (batchMult L R kN rem) (mStep sys L R kN rem) k) : ℝ)⁻¹) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_pi]
      simp_rw [Fintype.card_pi, Nat.cast_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun _ _ => ?_
      refine Finset.prod_eq_one fun k _ => ?_
      have hcard_eq : Fintype.card (sys.toBilateralSystem.StepPerm (batchMult L R kN rem) (mStep sys L R kN rem) k) =
          (batchMult L R kN rem * sys.toBilateralSystem.B_pool k + mStep sys L R kN rem)! := by
        convert sys.toBilateralSystem.card_stepPerm (batchMult L R kN rem) (mStep sys L R kN rem) k
      have hpos : (0 : ℝ) < Fintype.card (sys.toBilateralSystem.StepPerm (batchMult L R kN rem) (mStep sys L R kN rem) k) := by
        rw [hcard_eq]; exact Nat.cast_pos.mpr (Nat.factorial_pos _)
      exact mul_inv_cancel₀ hpos.ne'
    have h3 : (∑ nS : Fin L → Fin (batchW sys L R kN rem) → sys.toBilateralSystem.SingleCopySched,
        ∏ l : Fin L, ∏ c : Fin (batchW sys L R kN rem), sys.toBilateralSystem.singleCopyProb (nS l c)) = 1 := by
      have hL_f := (Fintype.prod_sum (fun (_ : Fin L) (g : Fin (batchW sys L R kN rem) → sys.toBilateralSystem.SingleCopySched) =>
        ∏ c : Fin (batchW sys L R kN rem), sys.toBilateralSystem.singleCopyProb (g c))).symm
      rw [hL_f]
      refine Finset.prod_eq_one fun _ _ => ?_
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun _ _ => sys.toBilateralSystem.sum_singleCopyProb
    have hstep : ∀ cS : Fin L → Fin R → SubtreeSched sys L R kN rem,
        (∑ pS : Fin L → ∀ k : Pool,
            sys.toBilateralSystem.StepPerm (batchMult L R kN rem) (mStep sys L R kN rem) k,
         ∑ nS : Fin L → Fin (batchW sys L R kN rem) → sys.toBilateralSystem.SingleCopySched,
          (∏ l : Fin L, ∏ r : Fin R, schedProb sys L R kN (cS l r)) *
          (∏ _l : Fin L, ∏ k : Pool,
            (Fintype.card (sys.toBilateralSystem.StepPerm (batchMult L R kN rem) (mStep sys L R kN rem) k) : ℝ)⁻¹) *
          (∏ l : Fin L, ∏ c : Fin (batchW sys L R kN rem), sys.toBilateralSystem.singleCopyProb (nS l c))) =
        ∏ l : Fin L, ∏ r : Fin R, schedProb sys L R kN (cS l r) := by
      intro cS
      have hinner : ∀ pS : Fin L → ∀ k : Pool,
          sys.toBilateralSystem.StepPerm (batchMult L R kN rem) (mStep sys L R kN rem) k,
          (∑ nS : Fin L → Fin (batchW sys L R kN rem) → sys.toBilateralSystem.SingleCopySched,
            (∏ l : Fin L, ∏ r : Fin R, schedProb sys L R kN (cS l r)) *
            (∏ _l : Fin L, ∏ k : Pool,
              (Fintype.card (sys.toBilateralSystem.StepPerm (batchMult L R kN rem) (mStep sys L R kN rem) k) : ℝ)⁻¹) *
            (∏ l : Fin L, ∏ c : Fin (batchW sys L R kN rem), sys.toBilateralSystem.singleCopyProb (nS l c))) =
          (∏ l : Fin L, ∏ r : Fin R, schedProb sys L R kN (cS l r)) *
          (∏ _l : Fin L, ∏ k : Pool,
            (Fintype.card (sys.toBilateralSystem.StepPerm (batchMult L R kN rem) (mStep sys L R kN rem) k) : ℝ)⁻¹) := fun pS => by
        rw [← Finset.mul_sum, h3, mul_one]
      exact (Finset.sum_congr rfl fun pS _ => hinner pS).trans (by rw [← Finset.mul_sum, h2, mul_one])
    exact (Finset.sum_congr rfl fun cS _ => hstep cS).trans h1

/-- Root schedule type for height `h + 1` (`F = L * R` independent height-`h` child schedules). -/
abbrev RootSched (h : ℕ) : Type := Fin L → Fin R → SubtreeSched sys L R kN h

noncomputable def rootProb {h : ℕ} (sc : RootSched sys L R kN h) : ℝ :=
  ∏ l : Fin L, ∏ r : Fin R, schedProb sys L R kN (sc l r)

lemma rootProb_nonneg {h : ℕ} (sc : RootSched sys L R kN h) : 0 ≤ rootProb sys L R kN sc :=
  Finset.prod_nonneg fun l _ => Finset.prod_nonneg fun r _ => schedProb_nonneg sys L R kN (sc l r)

lemma sum_rootProb (h : ℕ) : ∑ sc : RootSched sys L R kN h, rootProb sys L R kN sc = 1 := by
  have hL_f := (Fintype.prod_sum (fun (_ : Fin L) (g : Fin R → SubtreeSched sys L R kN h) =>
    ∏ r : Fin R, schedProb sys L R kN (g r))).symm
  change ∑ sc : Fin L → Fin R → SubtreeSched sys L R kN h,
    ∏ l : Fin L, ∏ r : Fin R, schedProb sys L R kN (sc l r) = 1
  rw [hL_f]
  refine Finset.prod_eq_one fun _ _ => ?_
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun _ _ => sum_schedProb sys L R kN h

/-! ## 3. Exact Non-Dependent Pool Proposals & Last-Batch Deterministic Second Marks -/

/-- Exact-count first-pool proposal `Fin W → Option Pool` for one batch. -/
abbrev ExactP1 (rem : ℕ) :=
  {f : Fin (batchW sys L R kN rem) → Option Pool //
    ∀ ok : Option Pool, (Finset.univ.filter fun c => f c = ok).card =
      batchMult L R kN rem * sys.toBilateralSystem.p0Pool ok}

/-- Exact-count second-pool proposal `∀ s : Typ, Fin (mult * aTyp s) → Option Pool` for one batch. -/
abbrev ExactP2 (rem : ℕ) :=
  ∀ s : Typ,
    {f : Fin (batchMult L R kN rem * sys.toBilateralSystem.aTyp s) → Option Pool //
      ∀ ok : Option Pool, (Finset.univ.filter fun j => f j = ok).card =
        batchMult L R kN rem * sys.toBilateralSystem.psPool s ok}

lemma card_exactP1 (rem : ℕ) :
    Fintype.card (ExactP1 sys L R kN rem) =
    Nat.multinomial Finset.univ (fun ok : Option Pool => batchMult L R kN rem * sys.toBilateralSystem.p0Pool ok) := by
  apply BilateralSystem.card_exact_counts Finset.univ (batchW sys L R kN rem)
  · rw [← Finset.mul_sum, sys.toBilateralSystem.sum_p0Pool_eq_Z]
  · intro _ _; exact Finset.mem_univ _

lemma card_exactP2 (rem : ℕ) :
    Fintype.card (ExactP2 sys L R kN rem) =
    ∏ s : Typ, Nat.multinomial Finset.univ
      (fun ok : Option Pool => batchMult L R kN rem * sys.toBilateralSystem.psPool s ok) := by
  rw [Fintype.card_pi]
  refine Finset.prod_congr rfl fun s _ => ?_
  apply BilateralSystem.card_exact_counts Finset.univ (batchMult L R kN rem * sys.toBilateralSystem.aTyp s)
  · rw [← Finset.mul_sum, sys.toBilateralSystem.sum_psPool_eq_aTyp]
  · intro _ _; exact Finset.mem_univ _

/-- Exact-count signature assignment on `Fin (mult * sys.Z)` using `canonicalOfCountsCast`. -/
noncomputable def leafSigAssign (mult : ℕ) : Fin (mult * sys.Z) → Sig18 :=
  canonicalOfCountsCast (fun σ => mult * sys.toBilateralSystem.Nsig σ) (mult * sys.Z)
    (by rw [← Finset.mul_sum, sys.toBilateralSystem.sum_Nsig_eq_Z])

lemma leafSigAssign_card (mult : ℕ) (σ : Sig18) :
    (Finset.univ.filter fun k : Fin (mult * sys.Z) => leafSigAssign sys mult k = σ).card =
    mult * sys.C_sig σ * sys.toBilateralSystem.sigV σ := by
  unfold leafSigAssign
  rw [canonicalOfCountsCast_card]
  unfold BilateralSystem.Nsig; ring

/-- Canonical deterministic second-type assignment for batch `L - 1` (depends ONLY on `firstTyp`!). -/
noncomputable def lastSecondTyp (mult : ℕ) (s : Typ) :
    Fin (mult * sys.toBilateralSystem.aTyp s) → Option Typ :=
  canonicalOfCountsCast (fun ot => mult * sys.toBilateralSystem.Nsig (some (s, ot)))
    (mult * sys.toBilateralSystem.aTyp s)
    (by rw [← Finset.mul_sum, Fintype.sum_option]; rfl)

lemma lastSecondTyp_card (mult : ℕ) (s : Typ) (ot : Option Typ) :
    (Finset.univ.filter fun j : Fin (mult * sys.toBilateralSystem.aTyp s) =>
      lastSecondTyp sys mult s j = ot).card = mult * sys.toBilateralSystem.Nsig (some (s, ot)) := by
  unfold lastSecondTyp
  exact canonicalOfCountsCast_card _ _ _ ot

/-! ## 4. Active-Place Consumption & Inductive `ValidSubtree` -/

/-- Exact local completion type for `n = mult * Z` copies given `sigAssign` and `supW`. -/
abbrev LocalComp (mult : ℕ) (sigAssign : Fin (mult * sys.Z) → Sig18)
    (supW : ∀ c : Fin (mult * sys.Z), sys.toBilateralSystem.SupWords (sigAssign c))
    (nS : Fin (mult * sys.Z) → sys.toBilateralSystem.SingleCopySched) :=
  {p : Σ alt : {alt : ∀ c : Fin (mult * sys.Z), sys.toBilateralSystem.Alt (sigAssign c) //
        ∀ σ ∈ sys.activeSigs, ∀ z : sys.toBilateralSystem.Alt σ,
          (Finset.univ.filter fun c : Fin (mult * sys.Z) =>
            ∃ h : sigAssign c = σ, h ▸ alt c = z).card =
          mult * sys.C_sig σ * sys.N_alt σ z},
      ∀ c : Fin (mult * sys.Z),
        sys.toBilateralSystem.CopyChoiceZ (sigAssign c) (supW c) (alt.1 c) //
    ∀ c : Fin (mult * sys.Z), (p.2 c).1.matchesSched (nS c)}

/-- Parent-slot output map extracted from a `LocalComp`: sends `(k, i)` to `Option (Role × Word5 (poolWidth k))`. -/
noncomputable def compParOut {mult : ℕ} {sigAssign : Fin (mult * sys.Z) → Sig18}
    {supW : ∀ c, sys.toBilateralSystem.SupWords (sigAssign c)}
    {nS : Fin (mult * sys.Z) → sys.toBilateralSystem.SingleCopySched}
    (comp : LocalComp sys mult sigAssign supW nS) (k : Pool) (i : Fin (3456 * (mult * sys.Z))) :
    Option (Role × Word5 (poolWidth k)) :=
  let cp := (BilateralSystem.slotEquiv (mult * sys.Z)).symm i
  (comp.1.2 cp.1).1.parEntry k cp.2

lemma compParOut_roleCount {mult : ℕ} {sigAssign : Fin (mult * sys.Z) → Sig18}
    (hsig_cnt : ∀ σ : Sig18,
      (Finset.univ.filter fun c : Fin (mult * sys.Z) => sigAssign c = σ).card =
      mult * sys.C_sig σ * sys.toBilateralSystem.sigV σ)
    {supW : ∀ c, sys.toBilateralSystem.SupWords (sigAssign c)}
    {nS : Fin (mult * sys.Z) → sys.toBilateralSystem.SingleCopySched}
    (comp : LocalComp sys mult sigAssign supW nS) (k : Pool) (a : Role) :
    (Finset.univ.filter fun i : Fin (3456 * (mult * sys.Z)) =>
      (compParOut sys comp k i).map Prod.fst = some a).card = mult * sys.B (k, a) := by
  classical
  let B := sys.toBilateralSystem
  -- Reindex along `slotEquiv` to sum over `c : Fin (mult * sys.Z)` and `ps : ParSlot`!
  have hre : (Finset.univ.filter fun i : Fin (3456 * (mult * sys.Z)) =>
      (compParOut sys comp k i).map Prod.fst = some a).card =
      ∑ c : Fin (mult * sys.Z),
        (Finset.univ.filter fun ps : ParSlot => ((comp.1.2 c).1.parEntry k ps).map Prod.fst = some a).card := by
    rw [← Fintype.card_subtype]
    have heq : Fintype.card {i : Fin (3456 * (mult * sys.Z)) // (compParOut sys comp k i).map Prod.fst = some a} =
        Fintype.card (Σ c : Fin (mult * sys.Z),
          {ps : ParSlot // ((comp.1.2 c).1.parEntry k ps).map Prod.fst = some a}) := by
      refine Fintype.card_of_bijective (f := fun ⟨i, hi⟩ =>
        ⟨((BilateralSystem.slotEquiv (mult * sys.Z)).symm i).1,
         ⟨((BilateralSystem.slotEquiv (mult * sys.Z)).symm i).2, hi⟩⟩) ?_
      constructor
      · rintro ⟨i₁, _⟩ ⟨i₂, _⟩ hEq
        apply Subtype.ext
        have h1 : ((BilateralSystem.slotEquiv (mult * sys.Z)).symm i₁).1 =
                  ((BilateralSystem.slotEquiv (mult * sys.Z)).symm i₂).1 := congrArg Sigma.fst hEq
        have h2 : ((BilateralSystem.slotEquiv (mult * sys.Z)).symm i₁).2 =
                  ((BilateralSystem.slotEquiv (mult * sys.Z)).symm i₂).2 := by
          have hs := (Sigma.mk.inj_iff.mp hEq).2
          have aux : ∀ (c₁ c₂ : Fin (mult * sys.Z)) (hc : c₁ = c₂)
              (p₁ : {ps : ParSlot // ((comp.1.2 c₁).1.parEntry k ps).map Prod.fst = some a})
              (p₂ : {ps : ParSlot // ((comp.1.2 c₂).1.parEntry k ps).map Prod.fst = some a}),
              HEq p₁ p₂ → p₁.1 = p₂.1 := by
            rintro c _ rfl p₁ p₂ h; cases eq_of_heq h; rfl
          exact aux _ _ h1 _ _ hs
        exact (BilateralSystem.slotEquiv (mult * sys.Z)).symm.injective (Prod.ext h1 h2)
      · rintro ⟨c, ⟨ps, hps⟩⟩
        refine ⟨⟨BilateralSystem.slotEquiv (mult * sys.Z) (c, ps), ?_⟩, ?_⟩
        · dsimp only [compParOut]; rw [Equiv.symm_apply_apply]; exact hps
        · refine Sigma.ext (congrArg Prod.fst (Equiv.symm_apply_apply (BilateralSystem.slotEquiv (mult * sys.Z)) (c, ps))) ?_
          have aux : ∀ (cp : Fin (mult * sys.Z) × ParSlot) (h : cp = (c, ps))
              (hp1 : ((comp.1.2 cp.1).1.parEntry k cp.2).map Prod.fst = some a),
              HEq (⟨cp.2, hp1⟩ : {q : ParSlot // ((comp.1.2 cp.1).1.parEntry k q).map Prod.fst = some a})
                  (⟨ps, hps⟩ : {q : ParSlot // ((comp.1.2 c).1.parEntry k q).map Prod.fst = some a}) := by
            rintro _ rfl _; rfl
          exact aux ((BilateralSystem.slotEquiv (mult * sys.Z)).symm
            (BilateralSystem.slotEquiv (mult * sys.Z) (c, ps))) (Equiv.symm_apply_apply _ _) _
    rw [heq, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun c _ => Fintype.card_subtype _
  rw [hre]
  have hcopy : ∀ c : Fin (mult * sys.Z),
      (Finset.univ.filter fun ps : ParSlot => ((comp.1.2 c).1.parEntry k ps).map Prod.fst = some a).card =
      B.altParDemand (comp.1.1.1 c) (k, a) := fun c => by
    rw [(comp.1.2 c).1.parDemand_card k a, (comp.1.2 c).2]
  simp_rw [hcopy]
  -- Exact same 36-type balance sum as `halt_demand` in `BilateralCount`!
  have halt_mem_active : ∀ c : Fin (mult * sys.Z), sigAssign c ∈ sys.activeSigs := by
    intro c; by_contra hni
    have h0 := hsig_cnt (sigAssign c)
    rw [sys.hC_zero (sigAssign c) hni, mul_zero, zero_mul] at h0
    have hpos : 0 < (Finset.univ.filter fun x : Fin (mult * sys.Z) => sigAssign x = sigAssign c).card :=
      Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    omega
  rw [sys.hBalance (k, a), Finset.mul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := sigAssign) (t := sys.activeSigs)
    (fun c _ => halt_mem_active c)]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  let Sσ := Finset.univ.filter (fun c : Fin (mult * sys.Z) => sigAssign c = σ)
  rw [← Finset.sum_coe_sort Sσ (fun c => B.altParDemand (comp.1.1.1 c) (k, a))]
  let g : Sσ → B.Alt σ := fun c => (Finset.mem_filter.mp c.2).2 ▸ comp.1.1.1 c.1
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := (Finset.univ : Finset (B.Alt σ)))
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hconst : ∀ c ∈ Finset.univ.filter (fun x : Sσ => g x = z),
      B.altParDemand (comp.1.1.1 c.1) (k, a) = B.altParDemand z (k, a) := by
    intro c hc
    have hgz : g c = z := (Finset.mem_filter.mp hc).2
    have hsig : sigAssign c.1 = σ := (Finset.mem_filter.mp c.2).2
    have aux : ∀ (σ₁ σ₂ : Sig18) (h : σ₁ = σ₂) (z₁ : B.Alt σ₁),
        B.altParDemand (h ▸ z₁) (k, a) = B.altParDemand z₁ (k, a) := by rintro _ _ rfl _; rfl
    rw [← hgz]; exact (aux _ _ hsig _).symm
  have hsum_c : (∑ c ∈ Finset.univ.filter (fun x : Sσ => g x = z), B.altParDemand (comp.1.1.1 c.1) (k, a)) =
      ∑ _c ∈ Finset.univ.filter (fun x : Sσ => g x = z), B.altParDemand z (k, a) :=
    Finset.sum_congr rfl hconst
  rw [hsum_c, Finset.sum_const, smul_eq_mul]
  have hcard_z : (Finset.univ.filter fun x : Sσ => g x = z).card =
      mult * sys.C_sig σ * sys.N_alt σ z := by
    rw [← comp.1.1.2 σ hσ z]
    refine Finset.card_bij (fun c _ => c.1) ?_ ?_ ?_
    · intro c hc; rw [Finset.mem_filter] at hc ⊢
      exact ⟨Finset.mem_univ _, ⟨(Finset.mem_filter.mp c.2).2, hc.2⟩⟩
    · intro a _ b _ h; exact Subtype.ext h
    · intro c hc
      rw [Finset.mem_filter] at hc
      rcases hc.2 with ⟨hsig, hgz⟩
      refine ⟨⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsig⟩⟩, ?_, rfl⟩
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hgz⟩
  rw [hcard_z]; ring

lemma compParOut_isSome_count {mult : ℕ} {sigAssign : Fin (mult * sys.Z) → Sig18}
    (hsig_cnt : ∀ σ : Sig18,
      (Finset.univ.filter fun c : Fin (mult * sys.Z) => sigAssign c = σ).card =
      mult * sys.C_sig σ * sys.toBilateralSystem.sigV σ)
    {supW : ∀ c, sys.toBilateralSystem.SupWords (sigAssign c)}
    {nS : Fin (mult * sys.Z) → sys.toBilateralSystem.SingleCopySched}
    (comp : LocalComp sys mult sigAssign supW nS) (k : Pool) :
    (Finset.univ.filter fun i : Fin (3456 * (mult * sys.Z)) => (compParOut sys comp k i).isSome).card =
    mult * sys.toBilateralSystem.B_pool k := by
  have hunion : (Finset.univ.filter fun i : Fin (3456 * (mult * sys.Z)) => (compParOut sys comp k i).isSome) =
      (Finset.univ.filter fun i => (compParOut sys comp k i).map Prod.fst = some false) ∪
      (Finset.univ.filter fun i => (compParOut sys comp k i).map Prod.fst = some true) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    cases h : compParOut sys comp k i with
    | none => simp
    | some p => cases p.1 <;> simp
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin (3456 * (mult * sys.Z)) => (compParOut sys comp k i).map Prod.fst = some false)
      (Finset.univ.filter fun i => (compParOut sys comp k i).map Prod.fst = some true) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    have a1 := (Finset.mem_filter.mp h1).2
    have a2 := (Finset.mem_filter.mp h2).2
    rw [a1] at a2; cases a2
  rw [hunion, Finset.card_union_of_disjoint hdisj,
      compParOut_roleCount sys hsig_cnt comp k false,
      compParOut_roleCount sys hsig_cnt comp k true]
  unfold BilateralSystem.B_pool; rw [Nat.mul_add]

lemma compParOut_spec_sum {mult : ℕ} {sigAssign : Fin (mult * sys.Z) → Sig18}
    {supW : ∀ c, sys.toBilateralSystem.SupWords (sigAssign c)}
    {nS : Fin (mult * sys.Z) → sys.toBilateralSystem.SingleCopySched}
    (comp : LocalComp sys mult sigAssign supW nS) :
    (∑ k : Pool, ∑ i : Fin (3456 * (mult * sys.Z)),
      match compParOut sys comp k i with | some (_, w) => specCount w | none => 0) =
    ∑ c : Fin (mult * sys.Z), (comp.1.2 c).1.parSpec := by
  unfold BilateralSystem.CopyChoice.parSpec
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (mult * sys.Z)))) (t := (Finset.univ : Finset Pool))]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hre := Equiv.sum_comp (BilateralSystem.slotEquiv (mult * sys.Z))
    (fun i => match compParOut sys comp k i with | some (_, w) => specCount w | none => 0)
  rw [← hre, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun ps _ => ?_
  dsimp only [compParOut]
  rw [Equiv.symm_apply_apply]
  rfl

lemma compParOut_hasRole {mult : ℕ} {sigAssign : Fin (mult * sys.Z) → Sig18}
    {supW : ∀ c, sys.toBilateralSystem.SupWords (sigAssign c)}
    {nS : Fin (mult * sys.Z) → sys.toBilateralSystem.SingleCopySched}
    (comp : LocalComp sys mult sigAssign supW nS)
    {k : Pool} {i : Fin (3456 * (mult * sys.Z))} {a : Role} {w : Word5 (poolWidth k)}
    (h : compParOut sys comp k i = some (a, w)) :
    sys.HasRole k a w :=
  (comp.1.2 _).1.parEntry_hasRole h

/-- Given a `StepPerm` matching `finalState` (where every spare maps to `none` and total `some`
    count equals total active places), EVERY active place `Sum.inl ⟨g, x⟩` maps to `some (a, w)`! -/
lemma active_place_isSome {mult mStep : ℕ} {k : Pool}
    {val : Fin (mult * sys.toBilateralSystem.B_pool k + mStep) → Option (Role × Word5 (poolWidth k))}
    (hNone : (Finset.univ.filter fun rk => val rk = none).card = mStep)
    (π : sys.toBilateralSystem.StepPerm mult mStep k)
    (hspare : ∀ s : Fin mStep, (val (π (Sum.inr s))).map Prod.fst = none)
    (g : Option Typ) (x : Fin (mult * sys.toBilateralSystem.grpSize k g)) :
    (val (π (Sum.inl ⟨g, x⟩))).isSome := by
  let S_none := Finset.univ.filter fun rk : Fin (mult * sys.toBilateralSystem.B_pool k + mStep) => val rk = none
  let S_sp : Finset (Fin (mult * sys.toBilateralSystem.B_pool k + mStep)) :=
    Finset.univ.image (fun s : Fin mStep => π (Sum.inr s))
  have hsub : S_sp ⊆ S_none := by
    intro rk hrk
    rcases Finset.mem_image.mp hrk with ⟨s, _, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have h1 := hspare s
    cases hv : val (π (Sum.inr s)) with
    | none => rfl
    | some p => rw [hv] at h1; simp at h1
  have hcard_eq : S_sp.card = S_none.card := by
    rw [Finset.card_image_of_injective _ (fun a b h => Sum.inr_injective (π.injective h)),
        Finset.card_univ, Fintype.card_fin, hNone]
  have heq : S_sp = S_none := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
  rw [Option.isSome_iff_ne_none]
  intro hval_none
  have hmem : π (Sum.inl ⟨g, x⟩) ∈ S_sp := by
    rw [heq, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hval_none⟩
  rcases Finset.mem_image.mp hmem with ⟨s, _, hs⟩
  have := π.injective hs
  cases this

/-- Extract the exact `(Role × Word5 (poolWidth k))` written at an active place `(g, x)`! -/
def activeVal {mult mStep : ℕ} {k : Pool}
    {val : Fin (mult * sys.toBilateralSystem.B_pool k + mStep) → Option (Role × Word5 (poolWidth k))}
    (hNone : (Finset.univ.filter fun rk => val rk = none).card = mStep)
    (π : sys.toBilateralSystem.StepPerm mult mStep k)
    (hspare : ∀ s : Fin mStep, (val (π (Sum.inr s))).map Prod.fst = none)
    (g : Option Typ) (x : Fin (mult * sys.toBilateralSystem.grpSize k g)) :
    Role × Word5 (poolWidth k) :=
  (val (π (Sum.inl ⟨g, x⟩))).get (active_place_isSome sys hNone π hspare g x)

lemma activeVal_spec {mult mStep : ℕ} {k : Pool}
    {val : Fin (mult * sys.toBilateralSystem.B_pool k + mStep) → Option (Role × Word5 (poolWidth k))}
    (hNone : (Finset.univ.filter fun rk => val rk = none).card = mStep)
    (π : sys.toBilateralSystem.StepPerm mult mStep k)
    (hspare : ∀ s : Fin mStep, (val (π (Sum.inr s))).map Prod.fst = none)
    (g : Option Typ) (x : Fin (mult * sys.toBilateralSystem.grpSize k g)) :
    val (π (Sum.inl ⟨g, x⟩)) = some (activeVal sys hNone π hspare g x) :=
  (Option.some_get _).symm

/-- Exact sum of `specCount` over all active places equals the sum of `specCount` over all ranks
    when every spare maps to `none`! -/
lemma sum_activeVal_spec {mult mStep : ℕ} {k : Pool}
    {val : Fin (mult * sys.toBilateralSystem.B_pool k + mStep) → Option (Role × Word5 (poolWidth k))}
    (hNone : (Finset.univ.filter fun rk => val rk = none).card = mStep)
    (π : sys.toBilateralSystem.StepPerm mult mStep k)
    (hspare : ∀ s : Fin mStep, (val (π (Sum.inr s))).map Prod.fst = none) :
    (∑ g : Option Typ, ∑ x : Fin (mult * sys.toBilateralSystem.grpSize k g),
      specCount (activeVal sys hNone π hspare g x).2) =
    ∑ rk : Fin (mult * sys.toBilateralSystem.B_pool k + mStep),
      match val rk with | some (_, w) => specCount w | none => 0 := by
  have hre := Equiv.sum_comp π (fun rk => match val rk with | some (_, w) => specCount w | none => 0)
  rw [← hre, Fintype.sum_sum_type]
  have hsp0 : (∑ s : Fin mStep,
      (match val (π (Sum.inr s)) with | some (_, w) => specCount w | none => 0 : ℕ)) = 0 := by
    apply Finset.sum_eq_zero; intro s _
    have h1 := hspare s
    cases hv : val (π (Sum.inr s)) with
    | none => rfl
    | some p => rw [hv] at h1; simp at h1
  rw [hsp0, add_zero, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun x _ => ?_
  rw [activeVal_spec sys hNone π hspare g x]

/-- Pairwise non-separation predicate on parent output maps `Fin mStep → Option (Role × Word5)`. -/
def ParOutSep {mStep : ℕ}
    (out₁ out₂ : ∀ k : Pool, Fin mStep → Option (Role × Word5 (poolWidth k))) : Prop :=
  ∃ k : Pool, ∃ i : Fin mStep, ∃ p₁ p₂ : Role × Word5 (poolWidth k),
    out₁ k i = some p₁ ∧ out₂ k i = some p₂ ∧ PWSeparated p₁.2 p₂.2

/-- Bundled inductive specification of a height-`rem` subtree code family,
    carrying its valid assignment type, word extraction, parent output, alignment theorem,
    and exact expected-weight lower bound! -/
structure SubtreeFamily (rem : ℕ) where
  Assign : SubtreeSched sys L R kN rem → Type
  assignFintype : ∀ sc, Fintype (Assign sc)
  word : ∀ {sc}, Assign sc → PartialWord (SubtreeCoord sys L R kN rem)
  parOut : ∀ {sc}, Assign sc → ∀ k : Pool, Fin (mStep sys L R kN rem) → Option (Role × Word5 (poolWidth k))
  parOut_roleCount : ∀ {sc} (A : Assign sc) (k : Pool) (a : Role),
    (Finset.univ.filter fun i => (parOut A k i).map Prod.fst = some a).card =
    multAt L R kN rem * sys.B (k, a)
  parOut_isSomeCount : ∀ {sc} (A : Assign sc) (k : Pool),
    (Finset.univ.filter fun i => (parOut A k i).isSome).card =
    multAt L R kN rem * sys.toBilateralSystem.B_pool k
  parOut_hasRole : ∀ {sc} (A : Assign sc) {k : Pool} {i : Fin (mStep sys L R kN rem)}
    {a : Role} {w : Word5 (poolWidth k)}, parOut A k i = some (a, w) → sys.HasRole k a w
  alignment : ∀ {sc} (A₁ A₂ : Assign sc),
    ¬ PWSeparated (word A₁) (word A₂) → ¬ ParOutSep (parOut A₁) (parOut A₂) → A₁ = A₂

/-- Total parent output `specCount` of a subtree assignment `A`. -/
def parOutSpec {rem : ℕ} (fam : SubtreeFamily sys L R kN rem) {sc} (A : fam.Assign sc) : ℕ :=
  ∑ k : Pool, ∑ i : Fin (mStep sys L R kN rem),
    match fam.parOut A k i with | some (_, w) => specCount w | none => 0

/-- Expected weighted count `E(fam) = ∑ sc, schedProb sc * ∑ A, (t⁻¹) ^ (specCount A.word + parOutSpec A)`. -/
noncomputable def subtreeExpectedWt {rem : ℕ} (fam : SubtreeFamily sys L R kN rem) : ℝ :=
  ∑ sc : SubtreeSched sys L R kN rem, schedProb sys L R kN sc *
    (@Finset.univ _ (fam.assignFintype sc)).sum (fun A =>
      (sys.t⁻¹) ^ (specCount (fam.word A) + parOutSpec sys L R kN fam A))

/-! ## 5. Base Case: Leaf Subtree Family (`rem = 0`) -/

open scoped Classical in
/-- Construct the height-0 (leaf) subtree family with fixed signature assignment and fixed supply words. -/
noncomputable def leafFamily (_hkN : 0 < kN) : SubtreeFamily sys L R kN 0 :=
  let B := sys.toBilateralSystem
  let sigA : Fin (nCopy sys L R kN 0) → Sig18 := leafSigAssign sys (multAt L R kN 0)
  let supW : ∀ c : Fin (nCopy sys L R kN 0), B.SupWords (sigA c) := fun c => fixedSupWords B (sigA c)
  { Assign := fun nS => LocalComp sys (multAt L R kN 0) sigA supW nS
    assignFintype := fun nS => by
      -- Every copy in `ValidAltAssign` has `N_alt > 0`, hence `supProbProd > 0`, hence finite `CopyChoiceZ`!
      letI := sys.altFintype
      have hsig_cnt : ∀ σ : Sig18,
          (Finset.univ.filter fun c : Fin (nCopy sys L R kN 0) => sigA c = σ).card =
          multAt L R kN 0 * sys.C_sig σ * B.sigV σ := leafSigAssign_card sys (multAt L R kN 0)
      have hsup_pos : ∀ (alt : {alt : ∀ c : Fin (nCopy sys L R kN 0), B.Alt (sigA c) //
            ∀ σ ∈ sys.activeSigs, ∀ z : B.Alt σ,
              (Finset.univ.filter fun c => ∃ h : sigA c = σ, h ▸ alt c = z).card =
              multAt L R kN 0 * sys.C_sig σ * sys.N_alt σ z})
          (c : Fin (nCopy sys L R kN 0)), 0 < B.altSupProb (sigA c) (sys.altMC (alt.1 c)) (sys.altS (alt.1 c)) := by
        intro alt c
        have hact : sigA c ∈ sys.activeSigs := by
          by_contra hni
          have h0 := hsig_cnt (sigA c)
          rw [sys.hC_zero (sigA c) hni, mul_zero, zero_mul] at h0
          have hpos : 0 < (Finset.univ.filter fun x => sigA x = sigA c).card :=
            Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          omega
        have hcnt := alt.2 (sigA c) hact (alt.1 c)
        have hpos : 0 < (Finset.univ.filter fun x => ∃ h : sigA x = sigA c, h ▸ alt.1 x = alt.1 c).card :=
          Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨rfl, rfl⟩⟩⟩
        have hmul_pos : 0 < multAt L R kN 0 * sys.C_sig (sigA c) * sys.N_alt (sigA c) (alt.1 c) := by omega
        have hN : 0 < sys.N_alt (sigA c) (alt.1 c) := Nat.pos_of_mul_pos_left hmul_pos
        have hwt : 0 < B.altExactWt (alt.1 c) :=
          lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hN) sys.hG6_pos) (sys.hN_le _ hact _)
        by_contra hle0
        have h0 : B.altSupProb (sigA c) (sys.altMC (alt.1 c)) (sys.altS (alt.1 c)) = 0 :=
          le_antisymm (not_lt.mp hle0) (B.altSupProb_nonneg _ _ _)
        unfold BilateralSystem.altExactWt at hwt
        rw [h0, mul_zero, zero_mul, zero_mul] at hwt
        exact lt_irrefl 0 hwt
      let instCC (alt : {alt : ∀ c : Fin (nCopy sys L R kN 0), B.Alt (sigA c) //
            ∀ σ ∈ sys.activeSigs, ∀ z : B.Alt σ,
              (Finset.univ.filter fun c => ∃ h : sigA c = σ, h ▸ alt c = z).card =
              multAt L R kN 0 * sys.C_sig σ * sys.N_alt σ z})
          (c : Fin (nCopy sys L R kN 0)) :
          Fintype (B.CopyChoiceZ (sigA c) (supW c) (alt.1 c)) :=
        Fintype.ofEquiv _ (B.copyChoiceZEquiv (supW c) (alt.1 c) (hsup_pos alt c)).symm
      exact @Subtype.fintype _ _ (Classical.decPred _)
        (@Sigma.instFintype _ _
          (fun alt => @Pi.instFintype _ _ inferInstance inferInstance (instCC alt))
          (@Subtype.fintype _ _ (Classical.decPred _)
            (@Pi.instFintype _ _ inferInstance inferInstance (fun c => sys.altFintype (sigA c)))))
    word := fun comp p => (comp.1.2 p.1).1.word p.2
    parOut := fun comp => compParOut sys comp
    parOut_roleCount := fun comp k a =>
      compParOut_roleCount sys (leafSigAssign_card sys (multAt L R kN 0)) comp k a
    parOut_isSomeCount := fun comp k =>
      compParOut_isSome_count sys (leafSigAssign_card sys (multAt L R kN 0)) comp k
    parOut_hasRole := fun {_} comp {_ _ _ _} h => compParOut_hasRole sys comp h
    alignment := fun {nS} A₁ A₂ hnl hnp => by
      have hcc : ∀ c : Fin (nCopy sys L R kN 0), (A₁.1.2 c).1 = (A₂.1.2 c).1 := by
        intro c
        apply BilateralSystem.CopyChoice.eq_of_sup_eq _ _ (A₁.2 c) (A₂.2 c)
        · rintro ⟨x, a, b, ha, hb, hna⟩
          exact hnl ⟨(c, x), a, b, ha, hb, hna⟩
        · rintro ⟨k, ps, a₁, a₂, w₁, w₂, h1, h2, hsep⟩
          let i := BilateralSystem.slotEquiv (multAt L R kN 0 * sys.Z) (c, ps)
          exact hnp ⟨k, i, (a₁, w₁), (a₂, w₂),
            by dsimp only [compParOut, i]; rw [Equiv.symm_apply_apply]; exact h1,
            by dsimp only [compParOut, i]; rw [Equiv.symm_apply_apply]; exact h2, hsep⟩
      apply Subtype.ext
      have halt : A₁.1.1 = A₂.1.1 := by
        apply Subtype.ext; funext c
        rw [← (A₁.1.2 c).2, ← (A₂.1.2 c).2, hcc c]
      refine Sigma.ext halt ?_
      rcases A₁ with ⟨⟨alt₁, cc₁⟩, hm₁⟩
      rcases A₂ with ⟨⟨alt₂, cc₂⟩, hm₂⟩
      dsimp only at halt hcc
      subst halt
      apply heq_of_eq; funext c
      exact Subtype.ext (hcc c) }

/-- Leaf Expected Weight Lower Bound (`rem = 0`):
    `subtreeExpectedWt (leafFamily) ≥ ((n_0 + 1) ^ J)⁻¹ * (ρ / (|activeSigs| * t ^ 90)) ^ n_0`! -/
theorem expected_weight_leaf (hkN : 0 < kN) :
    let n₀ := nCopy sys L R kN 0
    ((n₀ + 1 : ℝ) ^ sys.toBilateralSystem.totalAlts) *
      subtreeExpectedWt sys L R kN (leafFamily sys L R kN hkN) ≥
    (sys.ρ / ((sys.activeSigs.card : ℝ) * sys.t ^ 90)) ^ n₀ := by
  classical
  intro n₀
  let B := sys.toBilateralSystem
  have hmult0 : 0 < multAt L R kN 0 := by simp [multAt, hkN]
  have ht_pos : 0 < sys.t := lt_of_lt_of_le zero_lt_one sys.ht
  have hspec_le : ∀ (nS : SubtreeSched sys L R kN 0) (A : (leafFamily sys L R kN hkN).Assign nS),
      specCount ((leafFamily sys L R kN hkN).word A) +
        parOutSpec sys L R kN (leafFamily sys L R kN hkN) A ≤
      (∑ c : Fin (multAt L R kN 0 * sys.Z), (A.1.2 c).1.ownAndParSpec) + 90 * (multAt L R kN 0 * sys.Z) := by
    intro nS A
    have hw_sum : specCount ((leafFamily sys L R kN hkN).word A) =
        ∑ c : Fin (multAt L R kN 0 * sys.Z), specCount (A.1.2 c).1.word := by
      unfold specCount
      rw [Finset.card_filter]
      change (∑ p : Fin (multAt L R kN 0 * sys.Z) × CopyCoord,
        if ((A.1.2 p.1).1.word p.2).isSome then 1 else 0) = _
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.card_filter]
    have hp_sum : parOutSpec sys L R kN (leafFamily sys L R kN hkN) A =
        ∑ c : Fin (multAt L R kN 0 * sys.Z), (A.1.2 c).1.parSpec := compParOut_spec_sum sys A
    rw [hw_sum, hp_sum, ← Finset.sum_add_distrib]
    have hcopy : ∀ c : Fin (multAt L R kN 0 * sys.Z),
        specCount (A.1.2 c).1.word + (A.1.2 c).1.parSpec ≤
        (A.1.2 c).1.ownAndParSpec + 90 := fun c => by
      rw [(A.1.2 c).1.specCount_add_par]
      exact Nat.add_le_add_left (specCount_fixedSupWords_le B _) _
    calc (∑ c : Fin (multAt L R kN 0 * sys.Z), (specCount (A.1.2 c).1.word + (A.1.2 c).1.parSpec))
        ≤ ∑ c : Fin (multAt L R kN 0 * sys.Z), ((A.1.2 c).1.ownAndParSpec + 90) :=
          Finset.sum_le_sum fun c _ => hcopy c
      _ = (∑ c : Fin (multAt L R kN 0 * sys.Z), (A.1.2 c).1.ownAndParSpec) +
            90 * (multAt L R kN 0 * sys.Z) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          omega
  have hwt_mono : ∀ (nS : SubtreeSched sys L R kN 0) (A : (leafFamily sys L R kN hkN).Assign nS),
      (sys.t⁻¹) ^ (90 * n₀) * (∏ c : Fin (multAt L R kN 0 * sys.Z), (sys.t⁻¹) ^ (A.1.2 c).1.ownAndParSpec) ≤
      (sys.t⁻¹) ^ (specCount ((leafFamily sys L R kN hkN).word A) +
        parOutSpec sys L R kN (leafFamily sys L R kN hkN) A) := by
    intro nS A
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add, add_comm]
    exact pow_le_pow_of_le_one (inv_nonneg.mpr ht_pos.le) (inv_le_one_of_one_le₀ sys.ht) (hspec_le nS A)
  have hE_ge : (sys.t⁻¹) ^ (90 * n₀) *
      (∑ nS : SubtreeSched sys L R kN 0,
        (∏ c : Fin (multAt L R kN 0 * sys.Z), B.singleCopyProb (nS c)) *
        ((@Finset.univ _ ((leafFamily sys L R kN hkN).assignFintype nS)).sum
          fun A => ∏ c : Fin (multAt L R kN 0 * sys.Z), (sys.t⁻¹) ^ (A.1.2 c).1.ownAndParSpec)) ≤
      subtreeExpectedWt sys L R kN (leafFamily sys L R kN hkN) := by
    unfold subtreeExpectedWt
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun nS _ => ?_
    change (sys.t⁻¹) ^ (90 * n₀) *
        ((∏ c : Fin (multAt L R kN 0 * sys.Z), B.singleCopyProb (nS c)) * _) ≤
        (∏ c : Fin (multAt L R kN 0 * sys.Z), B.singleCopyProb (nS c)) * _
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun c _ => B.singleCopyProb_nonneg _)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun A _ => hwt_mono nS A
  -- Apply `node_local_completion_bound` + `leaf_A_ge_rho_div_card_pow`!
  have hnlc := node_local_completion_bound sys hmult0
    (leafSigAssign sys (multAt L R kN 0))
    (leafSigAssign_card sys (multAt L R kN 0))
    (fun c => fixedSupWords B (leafSigAssign sys (multAt L R kN 0) c))
    (leafFamily sys L R kN hkN).assignFintype
  have hx_pos : 0 < ∏ s : Typ, (sys.x s) ^ (multAt L R kN 0 * sys.B s) :=
    Finset.prod_pos fun s _ => pow_pos (sys.hx_pos s) _
  have hloc_div :
      (∏ σ ∈ sys.activeSigs, ((B.sigV σ : ℝ) / sys.G6) ^ (multAt L R kN 0 * sys.C_sig σ * B.sigV σ)) /
      (∏ s : Typ, (sys.x s) ^ (multAt L R kN 0 * sys.B s)) ≤
      ((n₀ + 1 : ℝ) ^ B.totalAlts) *
        (∑ nS : SubtreeSched sys L R kN 0,
          (∏ c : Fin (multAt L R kN 0 * sys.Z), B.singleCopyProb (nS c)) *
          ((@Finset.univ _ ((leafFamily sys L R kN hkN).assignFintype nS)).sum
            fun A => ∏ c : Fin (multAt L R kN 0 * sys.Z), (sys.t⁻¹) ^ (A.1.2 c).1.ownAndParSpec)) := by
    rw [div_le_iff₀ hx_pos]
    have hnlc' :
        (∏ σ ∈ sys.activeSigs, ((B.sigV σ : ℝ) / sys.G6) ^ (multAt L R kN 0 * sys.C_sig σ * B.sigV σ)) ≤
        ((n₀ + 1 : ℝ) ^ B.totalAlts) * (∏ s : Typ, (sys.x s) ^ (multAt L R kN 0 * sys.B s)) *
        (∑ nS : SubtreeSched sys L R kN 0,
          (∏ c : Fin (multAt L R kN 0 * sys.Z), B.singleCopyProb (nS c)) *
          ((@Finset.univ _ ((leafFamily sys L R kN hkN).assignFintype nS)).sum
            fun A => ∏ c : Fin (multAt L R kN 0 * sys.Z), (sys.t⁻¹) ^ (A.1.2 c).1.ownAndParSpec)) := hnlc
    linarith
  have hleafA := leaf_A_ge_rho_div_card_pow sys hmult0
  have hcard_pos : (0 : ℝ) < (sys.activeSigs.card : ℝ) := Nat.cast_pos.mpr sys.hactive_nonempty.card_pos
  have hrew_pow : (sys.ρ / ((sys.activeSigs.card : ℝ) * sys.t ^ 90)) ^ n₀ =
      (sys.t⁻¹) ^ (90 * n₀) * (sys.ρ / (sys.activeSigs.card : ℝ)) ^ n₀ := by
    rw [show (sys.t⁻¹) ^ (90 * n₀) = ((sys.t⁻¹) ^ 90) ^ n₀ from pow_mul _ _ _, ← mul_pow]
    congr 1
    rw [inv_pow]; field_simp [ht_pos.ne', hcard_pos.ne']
  rw [ge_iff_le, hrew_pow]
  calc (sys.t⁻¹) ^ (90 * n₀) * (sys.ρ / (sys.activeSigs.card : ℝ)) ^ n₀
      ≤ (sys.t⁻¹) ^ (90 * n₀) *
          ((∏ σ ∈ sys.activeSigs, ((B.sigV σ : ℝ) / sys.G6) ^ (multAt L R kN 0 * sys.C_sig σ * B.sigV σ)) /
           (∏ s : Typ, (sys.x s) ^ (multAt L R kN 0 * sys.B s))) :=
        mul_le_mul_of_nonneg_left hleafA (pow_nonneg (inv_nonneg.mpr ht_pos.le) _)
    _ ≤ (sys.t⁻¹) ^ (90 * n₀) *
          (((n₀ + 1 : ℝ) ^ B.totalAlts) *
            (∑ nS : SubtreeSched sys L R kN 0,
              (∏ c : Fin (multAt L R kN 0 * sys.Z), B.singleCopyProb (nS c)) *
              ((@Finset.univ _ ((leafFamily sys L R kN hkN).assignFintype nS)).sum
                fun A => ∏ c : Fin (multAt L R kN 0 * sys.Z), (sys.t⁻¹) ^ (A.1.2 c).1.ownAndParSpec))) :=
        mul_le_mul_of_nonneg_left hloc_div (pow_nonneg (inv_nonneg.mpr ht_pos.le) _)
    _ = ((n₀ + 1 : ℝ) ^ B.totalAlts) *
          ((sys.t⁻¹) ^ (90 * n₀) *
            (∑ nS : SubtreeSched sys L R kN 0,
              (∏ c : Fin (multAt L R kN 0 * sys.Z), B.singleCopyProb (nS c)) *
              ((@Finset.univ _ ((leafFamily sys L R kN hkN).assignFintype nS)).sum
                fun A => ∏ c : Fin (multAt L R kN 0 * sys.Z), (sys.t⁻¹) ^ (A.1.2 c).1.ownAndParSpec))) := by ring
    _ ≤ ((n₀ + 1 : ℝ) ^ B.totalAlts) * subtreeExpectedWt sys L R kN (leafFamily sys L R kN hkN) :=
        mul_le_mul_of_nonneg_left hE_ge (by positivity)

/-! ## 6. Inductive Step: Internal Subtree Family (`rem → rem + 1`) -/

def castSeqState {α : Type*} {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (st : BilateralSystem.SeqState α n₁) : BilateralSystem.SeqState α n₂ :=
  h ▸ st

lemma castSeqState_avail_length {α : Type*} {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (st : BilateralSystem.SeqState α n₁) :
    (castSeqState h st).avail.length = st.avail.length := by
  subst h; rfl

lemma seqState_cast_val {α : Type*} {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (st : BilateralSystem.SeqState α n₁) (rk : Fin n₂) :
    (castSeqState h st).val rk = st.val (rk.cast h.symm) := by
  subst h; rfl

/-- Run sequential reservation for one batch of `R` children of height `rem` in pool `k`. -/
def batchSeqState {rem : ℕ} (fam : SubtreeFamily sys L R kN rem)
    {cS : Fin R → SubtreeSched sys L R kN rem}
    (ch : ∀ r : Fin R, fam.Assign (cS r)) (k : Pool) :
    {st : BilateralSystem.SeqState (Role × Word5 (poolWidth k))
        (batchMult L R kN rem * sys.toBilateralSystem.B_pool k + mStep sys L R kN rem) //
      st.avail.length = mStep sys L R kN rem} :=
  have htot : R * (multAt L R kN rem * sys.toBilateralSystem.B_pool k) + mStep sys L R kN rem =
      batchMult L R kN rem * sys.toBilateralSystem.B_pool k + mStep sys L R kN rem := by
    unfold batchMult; ring
  let st0 := BilateralSystem.runSeqState (fun r => fam.parOut (ch r) k)
    (fun r => fam.parOut_isSomeCount (ch r) k) R le_rfl
  ⟨castSeqState htot st0.1, by rw [castSeqState_avail_length]; simpa using st0.2⟩

lemma batchSeqState_counts {rem : ℕ} (fam : SubtreeFamily sys L R kN rem)
    {cS : Fin R → SubtreeSched sys L R kN rem}
    (ch : ∀ r : Fin R, fam.Assign (cS r)) (k : Pool) :
    let val := (batchSeqState sys L R kN fam ch k).1.val
    (Finset.univ.filter fun rk => (val rk).map Prod.fst = some false).card =
      batchMult L R kN rem * sys.B (k, false) ∧
    (Finset.univ.filter fun rk => (val rk).map Prod.fst = some true).card =
      batchMult L R kN rem * sys.B (k, true) ∧
    (Finset.univ.filter fun rk => val rk = none).card = mStep sys L R kN rem := by
  have htot : R * (multAt L R kN rem * sys.toBilateralSystem.B_pool k) + mStep sys L R kN rem =
      batchMult L R kN rem * sys.toBilateralSystem.B_pool k + mStep sys L R kN rem := by
    unfold batchMult; ring
  let st0 := BilateralSystem.runSeqState (fun r => fam.parOut (ch r) k)
    (fun r => fam.parOut_isSomeCount (ch r) k) R le_rfl
  have hrole : ∀ a : Role,
      (Finset.univ.filter fun rk => ((batchSeqState sys L R kN fam ch k).1.val rk).map Prod.fst = some a).card =
      batchMult L R kN rem * sys.B (k, a) := by
    intro a
    have hbij : (Finset.univ.filter fun rk => ((batchSeqState sys L R kN fam ch k).1.val rk).map Prod.fst = some a).card =
        (Finset.univ.filter fun rk =>
          (match st0.1.val rk with | some p => decide (p.1 = a) | none => false) = true).card := by
      refine Finset.card_bij (fun rk _ => rk.cast htot.symm) ?_ ?_ ?_
      · intro rk hrk
        rw [Finset.mem_filter] at hrk ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hv := hrk.2
        change ((castSeqState htot st0.1).val rk).map Prod.fst = some a at hv
        rw [seqState_cast_val] at hv
        cases h0 : st0.1.val (rk.cast htot.symm) with
        | none => rw [h0] at hv; simp at hv
        | some p => rw [h0] at hv; simpa using hv
      · intro x _ y _ hEq; exact Fin.ext (by simpa using congrArg Fin.val hEq)
      · intro rk hrk
        rw [Finset.mem_filter] at hrk
        refine ⟨rk.cast htot, ?_, by ext; rfl⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        change ((castSeqState htot st0.1).val (rk.cast htot)).map Prod.fst = some a
        rw [seqState_cast_val]
        have hc : (rk.cast htot).cast htot.symm = rk := by ext; rfl
        rw [hc]
        cases h0 : st0.1.val rk with
        | none => rw [h0] at hrk; simp at hrk
        | some p => rw [h0] at hrk; simpa using hrk.2
    rw [hbij]
    dsimp only [st0]
    have hcnt := BilateralSystem.runSeqState_count (fun r => fam.parOut (ch r) k)
      (fun r => fam.parOut_isSomeCount (ch r) k) (fun p => decide (p.1 = a)) R le_rfl
    have hterm : ∀ r : Fin R,
        (Finset.univ.filter fun i : Fin (mStep sys L R kN rem) =>
          (match fam.parOut (ch ⟨r.val, r.isLt⟩) k i with | some p => decide (p.1 = a) | none => false) = true).card =
        multAt L R kN rem * sys.B (k, a) := by
      intro r
      have hf : (Finset.univ.filter fun i : Fin (mStep sys L R kN rem) =>
          (match fam.parOut (ch r) k i with | some p => decide (p.1 = a) | none => false) = true) =
          (Finset.univ.filter fun i => (fam.parOut (ch r) k i).map Prod.fst = some a) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases fam.parOut (ch r) k i <;> simp
      change (Finset.univ.filter fun i : Fin (mStep sys L R kN rem) =>
          (match fam.parOut (ch r) k i with | some p => decide (p.1 = a) | none => false) = true).card = _
      rw [hf, fam.parOut_roleCount (ch r) k a]
    have hcnt' : (Finset.univ.filter fun rk =>
        (match (BilateralSystem.runSeqState (fun r => fam.parOut (ch r) k)
          (fun r => fam.parOut_isSomeCount (ch r) k) R le_rfl).1.val rk with
         | some p => decide (p.1 = a) | none => false) = true).card =
        ∑ r : Fin R, (Finset.univ.filter fun i : Fin (mStep sys L R kN rem) =>
          (match fam.parOut (ch ⟨r.val, r.isLt⟩) k i with | some p => decide (p.1 = a) | none => false) = true).card := by
      convert hcnt using 1
      · congr 1; ext rk; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases (BilateralSystem.runSeqState (fun r => fam.parOut (ch r) k)
          (fun r => fam.parOut_isSomeCount (ch r) k) R le_rfl).1.val rk <;> rfl
      · refine Finset.sum_congr rfl fun r _ => ?_
        congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases fam.parOut (ch ⟨r.val, r.isLt⟩) k i <;> rfl
    refine hcnt'.trans ?_
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← mul_assoc]
  refine ⟨hrole false, hrole true, ?_⟩
  have hmem : (batchSeqState sys L R kN fam ch k).1.avail.length =
      (Finset.univ.filter fun rk => (batchSeqState sys L R kN fam ch k).1.val rk = none).card := by
    rw [← List.toFinset_card_of_nodup (batchSeqState sys L R kN fam ch k).1.avail_nodup]
    congr 1; ext rk; simp [(batchSeqState sys L R kN fam ch k).1.avail_iff]
  rw [← hmem, (batchSeqState sys L R kN fam ch k).2]

lemma batchSeqState_hasRole {rem : ℕ} (fam : SubtreeFamily sys L R kN rem)
    {cS : Fin R → SubtreeSched sys L R kN rem}
    (ch : ∀ r : Fin R, fam.Assign (cS r)) (k : Pool)
    {rk} {a : Role} {w : Word5 (poolWidth k)}
    (hv : (batchSeqState sys L R kN fam ch k).1.val rk = some (a, w)) :
    sys.HasRole k a w := by
  have htot : R * (multAt L R kN rem * sys.toBilateralSystem.B_pool k) + mStep sys L R kN rem =
      batchMult L R kN rem * sys.toBilateralSystem.B_pool k + mStep sys L R kN rem := by
    unfold batchMult; ring
  change (castSeqState htot (BilateralSystem.runSeqState (fun r => fam.parOut (ch r) k)
      (fun r => fam.parOut_isSomeCount (ch r) k) R le_rfl).1).val rk = some (a, w) at hv
  rw [seqState_cast_val] at hv
  have hstep : ∀ j (hj : j ≤ R) (x : Fin (R * (multAt L R kN rem * sys.toBilateralSystem.B_pool k) + mStep sys L R kN rem)),
      (BilateralSystem.runSeqState (fun r => fam.parOut (ch r) k)
        (fun r => fam.parOut_isSomeCount (ch r) k) j hj).1.val x = some (a, w) →
      sys.HasRole k a w := by
    intro j
    induction j with
    | zero => intro _ x h; simp [BilateralSystem.runSeqState, BilateralSystem.initSeqState] at h
    | succ j ih =>
      intro hj x h
      dsimp only [BilateralSystem.runSeqState] at h
      rcases BilateralSystem.stepSeqState_val_eq_or_old
        (BilateralSystem.runSeqState (fun r => fam.parOut (ch r) k)
          (fun r => fam.parOut_isSomeCount (ch r) k) j (Nat.le_of_succ_le hj)).1
        _ (fam.parOut (ch ⟨j, hj⟩) k) x with heq | ⟨i, _, _, p, ho, hnv⟩
      · exact ih (Nat.le_of_succ_le hj) x (heq.symm.trans h)
      · rw [hnv] at h; injection h with hp; subst hp
        exact fam.parOut_hasRole (ch ⟨j, hj⟩) ho
  exact hstep R le_rfl (rk.cast htot.symm) hv

lemma batchSeqState_spec_sum {rem : ℕ} (fam : SubtreeFamily sys L R kN rem)
    {cS : Fin R → SubtreeSched sys L R kN rem}
    (ch : ∀ r : Fin R, fam.Assign (cS r)) :
    (∑ k : Pool, ∑ rk : Fin (batchMult L R kN rem * sys.toBilateralSystem.B_pool k + mStep sys L R kN rem),
      match (batchSeqState sys L R kN fam ch k).1.val rk with | some (_, w) => specCount w | none => 0) =
    ∑ r : Fin R, parOutSpec sys L R kN fam (ch r) := by
  have htot : ∀ k : Pool, R * (multAt L R kN rem * sys.toBilateralSystem.B_pool k) + mStep sys L R kN rem =
      batchMult L R kN rem * sys.toBilateralSystem.B_pool k + mStep sys L R kN rem := fun k => by
    unfold batchMult; ring
  have hk_sum : ∀ k : Pool,
      (∑ rk : Fin (batchMult L R kN rem * sys.toBilateralSystem.B_pool k + mStep sys L R kN rem),
        match (batchSeqState sys L R kN fam ch k).1.val rk with | some (_, w) => specCount w | none => 0) =
      ∑ r : Fin R, ∑ i : Fin (mStep sys L R kN rem),
        match fam.parOut (ch r) k i with | some (_, w) => specCount w | none => 0 := by
    intro k
    have hre : (∑ rk : Fin (batchMult L R kN rem * sys.toBilateralSystem.B_pool k + mStep sys L R kN rem),
        match (batchSeqState sys L R kN fam ch k).1.val rk with | some (_, w) => specCount w | none => 0) =
        ∑ rk : Fin (R * (multAt L R kN rem * sys.toBilateralSystem.B_pool k) + mStep sys L R kN rem),
          match (BilateralSystem.runSeqState (fun r => fam.parOut (ch r) k)
            (fun r => fam.parOut_isSomeCount (ch r) k) R le_rfl).1.val rk with
          | some (_, w) => specCount w | none => 0 := by
      exact Fintype.sum_equiv (finCongr (htot k).symm) _ _ fun rk => by
        change (match (castSeqState (htot k) (BilateralSystem.runSeqState (fun r => fam.parOut (ch r) k)
          (fun r => fam.parOut_isSomeCount (ch r) k) R le_rfl).1).val rk with | some (_, w) => specCount w | none => 0) = _
        rw [seqState_cast_val]; rfl
    rw [hre]
    have hs := BilateralSystem.runSeqState_sum (fun r => fam.parOut (ch r) k)
      (fun r => fam.parOut_isSomeCount (ch r) k) (fun p => specCount p.2) R le_rfl
    have h1 : (∑ rk : Fin (R * (multAt L R kN rem * sys.toBilateralSystem.B_pool k) + mStep sys L R kN rem),
        match (BilateralSystem.runSeqState (fun r => fam.parOut (ch r) k)
          (fun r => fam.parOut_isSomeCount (ch r) k) R le_rfl).1.val rk with
        | some (_, w) => specCount w | none => 0) =
        ∑ rk : Fin (R * (multAt L R kN rem * sys.toBilateralSystem.B_pool k) + mStep sys L R kN rem),
          match (BilateralSystem.runSeqState (fun r => fam.parOut (ch r) k)
            (fun r => fam.parOut_isSomeCount (ch r) k) R le_rfl).1.val rk with
          | some p => specCount p.2 | none => 0 :=
      Finset.sum_congr rfl fun rk _ => by cases (BilateralSystem.runSeqState _ _ R le_rfl).1.val rk <;> rfl
    have hs' : (∑ rk : Fin (R * (multAt L R kN rem * sys.toBilateralSystem.B_pool k) + mStep sys L R kN rem),
        match (BilateralSystem.runSeqState (fun r => fam.parOut (ch r) k)
          (fun r => fam.parOut_isSomeCount (ch r) k) R le_rfl).1.val rk with
        | some p => specCount p.2 | none => 0) =
        ∑ r : Fin R, ∑ i : Fin (mStep sys L R kN rem),
          match fam.parOut (ch r) k i with | some p => specCount p.2 | none => 0 := by
      convert hs using 1
      · refine Finset.sum_congr rfl fun rk _ => ?_
        cases (BilateralSystem.runSeqState (fun r => fam.parOut (ch r) k)
          (fun r => fam.parOut_isSomeCount (ch r) k) R le_rfl).1.val rk <;> rfl
      · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
        simp only [Fin.eta]
        cases fam.parOut (ch r) k i <;> rfl
    refine h1.trans (hs'.trans ?_)
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
    cases fam.parOut (ch r) k i <;> rfl
  simp_rw [hk_sum]
  rw [Finset.sum_comm]
  rfl

/-- Canonical copy-index equivalence `Fin L × Fin (batchW rem) ≃ Fin (nCopy (rem + 1))`. -/
def copyIdxEquiv (rem : ℕ) :
    Fin L × Fin (batchW sys L R kN rem) ≃ Fin (nCopy sys L R kN (rem + 1)) :=
  finProdFinEquiv.trans (finCongr (L_mul_batchW sys L R kN rem))

/- Bundle of derived supply types, supply words, signatures, and batch-0 substitute words
   for an internal node of height `rem + 1` given matching children, pool proposals, and permutations. -/
section InternalWiring

variable {rem : ℕ}
  (fam : SubtreeFamily sys L R kN rem)
  {cS : Fin L → Fin R → SubtreeSched sys L R kN rem}
  (ch : ∀ l : Fin L, ∀ r : Fin R, fam.Assign (cS l r))
  (p1 : Fin L → ExactP1 sys L R kN rem)
  (p2 : Fin (L - 1) → ExactP2 sys L R kN rem)
  (pS : Fin L → ∀ k : Pool, sys.toBilateralSystem.StepPerm (batchMult L R kN rem) (mStep sys L R kN rem) k)
  (hmatch : ∀ l : Fin L, ∀ k : Pool,
    sys.toBilateralSystem.stepPermMatches (batchMult L R kN rem) (mStep sys L R kN rem) k
      (fun rk => ((batchSeqState sys L R kN fam (ch l) k).1.val rk).map Prod.fst) (pS l k))

/-- Active-place `(Role × Word5)` received at step `l`, pool `k`, group `g`, index `x`. -/
def nodeActVal (l : Fin L) (k : Pool) (g : Option Typ)
    (x : Fin (batchMult L R kN rem * sys.toBilateralSystem.grpSize k g)) :
    Role × Word5 (poolWidth k) :=
  activeVal sys (batchSeqState_counts sys L R kN fam (ch l) k).2.2 (pS l k) (hmatch l k).1 g x

lemma nodeActVal_hasRole (l : Fin L) (k : Pool) (g : Option Typ)
    (x : Fin (batchMult L R kN rem * sys.toBilateralSystem.grpSize k g)) :
    sys.HasRole k (nodeActVal sys L R kN fam ch pS hmatch l k g x).1
      (nodeActVal sys L R kN fam ch pS hmatch l k g x).2 := by
  have hsp := activeVal_spec sys (batchSeqState_counts sys L R kN fam (ch l) k).2.2 (pS l k) (hmatch l k).1 g x
  exact batchSeqState_hasRole sys L R kN fam (ch l) k hsp

lemma nodeActVal_roleCount (l : Fin L) (k : Pool) (g : Option Typ) (a : Role) :
    (Finset.univ.filter fun x : Fin (batchMult L R kN rem * sys.toBilateralSystem.grpSize k g) =>
      (nodeActVal sys L R kN fam ch pS hmatch l k g x).1 = a).card =
    batchMult L R kN rem * (if a = false then sys.toBilateralSystem.grpP k g else sys.toBilateralSystem.grpQ k g) := by
  have hP : (Finset.univ.filter fun x : Fin (batchMult L R kN rem * sys.toBilateralSystem.grpSize k g) =>
      (nodeActVal sys L R kN fam ch pS hmatch l k g x).1 = false).card =
      batchMult L R kN rem * sys.toBilateralSystem.grpP k g := by
    have hf : (Finset.univ.filter fun x : Fin (batchMult L R kN rem * sys.toBilateralSystem.grpSize k g) =>
        (nodeActVal sys L R kN fam ch pS hmatch l k g x).1 = false) =
        (Finset.univ.filter fun x =>
          ((batchSeqState sys L R kN fam (ch l) k).1.val (pS l k (Sum.inl ⟨g, x⟩))).map Prod.fst = some false) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hsp := activeVal_spec sys (batchSeqState_counts sys L R kN fam (ch l) k).2.2 (pS l k) (hmatch l k).1 g x
      change (nodeActVal sys L R kN fam ch pS hmatch l k g x).1 = false ↔ _
      rw [hsp]; simp [nodeActVal]
    rw [hf]
    exact (hmatch l k).2 g
  cases a with
  | false => simpa using hP
  | true =>
    simp only [Bool.true_eq_false, ↓reduceIte]
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (batchMult L R kN rem * sys.toBilateralSystem.grpSize k g))))
      (p := fun x => (nodeActVal sys L R kN fam ch pS hmatch l k g x).1 = false)
    simp only [Finset.card_univ, Fintype.card_fin] at hcomp
    have hfilt : (Finset.univ.filter fun x : Fin (batchMult L R kN rem * sys.toBilateralSystem.grpSize k g) =>
        ¬ ((nodeActVal sys L R kN fam ch pS hmatch l k g x).1 = false)) =
        (Finset.univ.filter fun x => (nodeActVal sys L R kN fam ch pS hmatch l k g x).1 = true) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases (nodeActVal sys L R kN fam ch pS hmatch l k g x).1 <;> simp
    rw [hP, hfilt] at hcomp
    have hsz : batchMult L R kN rem * sys.toBilateralSystem.grpSize k g =
        batchMult L R kN rem * sys.toBilateralSystem.grpP k g +
        batchMult L R kN rem * sys.toBilateralSystem.grpQ k g := by
      rw [sys.toBilateralSystem.grpSize_eq_add, Nat.mul_add]
    omega

/-- Group-0 canonical bijection `Fin (batchMult * grpSize k none) ≃ {c // p1 l c = some k}`. -/
noncomputable def g0Equiv (l : Fin L) (k : Pool) :
    Fin (batchMult L R kN rem * sys.toBilateralSystem.grpSize k none) ≃
    {c : Fin (batchW sys L R kN rem) // (p1 l).1 c = some k} :=
  filterEquiv (fun c => (p1 l).1 c = some k) ((p1 l).2 (some k))

/-- First supply data `(k, role, word)` received by copy `c` of batch `l` (or `none` if `p1 l c = none`). -/
noncomputable def nodeFirstData (l : Fin L) (c : Fin (batchW sys L R kN rem)) :
    Option (Σ k : Pool, Role × Word5 (poolWidth k)) :=
  match h : (p1 l).1 c with
  | none => none
  | some k => some ⟨k, nodeActVal sys L R kN fam ch pS hmatch l k none ((g0Equiv sys L R kN p1 l k).symm ⟨c, h⟩)⟩

/-- First supply type `Option Typ` received by copy `c` of batch `l`. -/
noncomputable def nodeFirstTyp (l : Fin L) (c : Fin (batchW sys L R kN rem)) : Option Typ :=
  (nodeFirstData sys L R kN fam ch p1 pS hmatch l c).map fun ⟨k, p⟩ => (k, p.1)

lemma nodeFirstTyp_card_none (l : Fin L) :
    (Finset.univ.filter fun c : Fin (batchW sys L R kN rem) =>
      nodeFirstTyp sys L R kN fam ch p1 pS hmatch l c = none).card =
    batchMult L R kN rem * sys.toBilateralSystem.Nsig none := by
  have hf : (Finset.univ.filter fun c : Fin (batchW sys L R kN rem) =>
      nodeFirstTyp sys L R kN fam ch p1 pS hmatch l c = none) =
      (Finset.univ.filter fun c => (p1 l).1 c = none) := by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold nodeFirstTyp nodeFirstData
    split <;> simp_all
  rw [hf]
  exact (p1 l).2 none

lemma nodeFirstTyp_card_some (l : Fin L) (s : Typ) :
    (Finset.univ.filter fun c : Fin (batchW sys L R kN rem) =>
      nodeFirstTyp sys L R kN fam ch p1 pS hmatch l c = some s).card =
    batchMult L R kN rem * sys.toBilateralSystem.aTyp s := by
  rcases s with ⟨k, a⟩
  have heq : (Finset.univ.filter fun c : Fin (batchW sys L R kN rem) =>
      nodeFirstTyp sys L R kN fam ch p1 pS hmatch l c = some (k, a)).card =
      (Finset.univ.filter fun x : Fin (batchMult L R kN rem * sys.toBilateralSystem.grpSize k none) =>
        (nodeActVal sys L R kN fam ch pS hmatch l k none x).1 = a).card := by
    symm
    refine Finset.card_bij (fun x _ => (g0Equiv sys L R kN p1 l k x).1) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [nodeFirstTyp, nodeFirstData]
      have hp := (g0Equiv sys L R kN p1 l k x).2
      split
      · next h0 => rw [hp] at h0; cases h0
      · next k' hk' =>
        have hk : k' = k := Option.some.inj (hk'.symm.trans hp)
        subst k'
        have hsub : (⟨(g0Equiv sys L R kN p1 l k x).1, hk'⟩ : {c // (p1 l).1 c = some k}) =
            g0Equiv sys L R kN p1 l k x := Subtype.ext rfl
        rw [hsub, Equiv.symm_apply_apply]
        simp [hx.2]
    · intro x₁ _ x₂ _ hEq
      exact (g0Equiv sys L R kN p1 l k).injective (Subtype.ext hEq)
    · intro c hc
      rw [Finset.mem_filter] at hc
      have h1 := hc.2
      dsimp only [nodeFirstTyp, nodeFirstData] at h1
      split at h1
      · simp at h1
      · next k' hk' =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, ha⟩
        refine ⟨(g0Equiv sys L R kN p1 l k').symm ⟨c, hk'⟩, ?_, by simp⟩
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, ha⟩
  rw [heq, nodeActVal_roleCount]
  cases a <;> rfl

/-- Canonical bijection `Fin (batchMult * aTyp s) ≃ {c // nodeFirstTyp l c = some s}`. -/
noncomputable def firstTypEquiv (l : Fin L) (s : Typ) :
    Fin (batchMult L R kN rem * sys.toBilateralSystem.aTyp s) ≃
    {c : Fin (batchW sys L R kN rem) // nodeFirstTyp sys L R kN fam ch p1 pS hmatch l c = some s} :=
  filterEquiv (fun c => nodeFirstTyp sys L R kN fam ch p1 pS hmatch l c = some s)
    (nodeFirstTyp_card_some sys L R kN fam ch p1 pS hmatch l s)

/-- Group-`s` canonical bijection `Fin (batchMult * grpSize k (some s)) ≃ {j // p2 l_idx s j = some k}`. -/
noncomputable def gsEquiv (l_idx : Fin (L - 1)) (s : Typ) (k : Pool) :
    Fin (batchMult L R kN rem * sys.toBilateralSystem.grpSize k (some s)) ≃
    {j : Fin (batchMult L R kN rem * sys.toBilateralSystem.aTyp s) // (p2 l_idx s).1 j = some k} :=
  filterEquiv (fun j => (p2 l_idx s).1 j = some k) ((p2 l_idx s).2 (some k))

/-- Second supply data `(k, role, word)` received by copy `c` of batch `l` given `nodeFirstTyp l c = some s`. -/
noncomputable def nodeSecondData (l : Fin L) (s : Typ)
    (j : Fin (batchMult L R kN rem * sys.toBilateralSystem.aTyp s)) :
    Option (Σ k : Pool, Role × Word5 (poolWidth k)) :=
  if hl : l.val + 1 < L then
    let l_idx : Fin (L - 1) := ⟨l.val, by omega⟩
    let l' : Fin L := ⟨l.val + 1, hl⟩
    match h2 : (p2 l_idx s).1 j with
    | none => none
    | some k => some ⟨k, nodeActVal sys L R kN fam ch pS hmatch l' k (some s)
        ((gsEquiv sys L R kN p2 l_idx s k).symm ⟨j, h2⟩)⟩
  else
    match lastSecondTyp sys (batchMult L R kN rem) s j with
    | none => none
    | some (k, a) => some ⟨k, (a, (sys.defaultWord k a).1)⟩

lemma nodeSecondData_hasRole (l : Fin L) (s : Typ)
    (j : Fin (batchMult L R kN rem * sys.toBilateralSystem.aTyp s))
    {k : Pool} {a : Role} {w : Word5 (poolWidth k)}
    (h : nodeSecondData sys L R kN fam ch p2 pS hmatch l s j = some ⟨k, (a, w)⟩) :
    sys.HasRole k a w := by
  unfold nodeSecondData at h
  split at h
  · next hl =>
    dsimp only at h
    split at h
    · cases h
    · next k' hk' =>
      injection h with hs
      rcases Sigma.mk.inj_iff.mp hs with ⟨rfl, hp⟩
      have hp' := eq_of_heq hp
      have hr := nodeActVal_hasRole sys L R kN fam ch pS hmatch ⟨l.val + 1, hl⟩ k' (some s)
        ((gsEquiv sys L R kN p2 ⟨l.val, by omega⟩ s k').symm ⟨j, hk'⟩)
      rw [hp'] at hr; exact hr
  · split at h
    · cases h
    · next k' a' _ =>
      injection h with hs
      rcases Sigma.mk.inj_iff.mp hs with ⟨rfl, hp⟩
      have hp' := eq_of_heq hp
      injection hp' with ha hw
      subst ha; subst hw
      exact (sys.defaultWord k' a').2

lemma nodeSecondData_typ_card (l : Fin L) (s : Typ) (ot : Option Typ) :
    (Finset.univ.filter fun j : Fin (batchMult L R kN rem * sys.toBilateralSystem.aTyp s) =>
      ((nodeSecondData sys L R kN fam ch p2 pS hmatch l s j).map fun ⟨k, p⟩ => (k, p.1)) = ot).card =
    batchMult L R kN rem * sys.toBilateralSystem.Nsig (some (s, ot)) := by
  unfold nodeSecondData
  by_cases hl : l.val + 1 < L
  · simp only [hl, dite_true]
    let l_idx : Fin (L - 1) := ⟨l.val, by omega⟩
    let l' : Fin L := ⟨l.val + 1, hl⟩
    cases ot with
    | none =>
      have hf : (Finset.univ.filter fun j : Fin (batchMult L R kN rem * sys.toBilateralSystem.aTyp s) =>
          (Option.map (fun x : Σ k, Role × Word5 (poolWidth k) => (x.1, x.2.1))
            (match h2 : (p2 l_idx s).1 j with
             | none => none
             | some k => some ⟨k, nodeActVal sys L R kN fam ch pS hmatch l' k (some s)
                 ((gsEquiv sys L R kN p2 l_idx s k).symm ⟨j, h2⟩)⟩)) = none) =
          (Finset.univ.filter fun j => (p2 l_idx s).1 j = none) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split <;> simp_all
      rw [hf]
      exact (p2 l_idx s).2 none
    | some t =>
      rcases t with ⟨k, a⟩
      have heq : (Finset.univ.filter fun j : Fin (batchMult L R kN rem * sys.toBilateralSystem.aTyp s) =>
          (Option.map (fun x : Σ k, Role × Word5 (poolWidth k) => (x.1, x.2.1))
            (match h2 : (p2 l_idx s).1 j with
             | none => none
             | some k₀ => some ⟨k₀, nodeActVal sys L R kN fam ch pS hmatch l' k₀ (some s)
                 ((gsEquiv sys L R kN p2 l_idx s k₀).symm ⟨j, h2⟩)⟩)) = some (k, a)).card =
          (Finset.univ.filter fun x : Fin (batchMult L R kN rem * sys.toBilateralSystem.grpSize k (some s)) =>
            (nodeActVal sys L R kN fam ch pS hmatch l' k (some s) x).1 = a).card := by
        symm
        refine Finset.card_bij (fun x _ => (gsEquiv sys L R kN p2 l_idx s k x).1) ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_filter] at hx ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have hp := (gsEquiv sys L R kN p2 l_idx s k x).2
          split
          · next h0 => rw [hp] at h0; cases h0
          · next k₀ hk₀ =>
            have hk : k₀ = k := Option.some.inj (hk₀.symm.trans hp)
            subst k₀
            have hsub : (⟨(gsEquiv sys L R kN p2 l_idx s k x).1, hk₀⟩ : {j // (p2 l_idx s).1 j = some k}) =
                gsEquiv sys L R kN p2 l_idx s k x := Subtype.ext rfl
            rw [hsub, Equiv.symm_apply_apply]
            simp [hx.2]
        · intro x₁ _ x₂ _ hEq
          exact (gsEquiv sys L R kN p2 l_idx s k).injective (Subtype.ext hEq)
        · intro j hj
          rw [Finset.mem_filter] at hj
          have h1 := hj.2
          split at h1
          · simp at h1
          · next k₀ hk₀ =>
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
            rcases h1 with ⟨rfl, ha⟩
            refine ⟨(gsEquiv sys L R kN p2 l_idx s k₀).symm ⟨j, hk₀⟩, ?_, by simp⟩
            rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, ha⟩
      rw [heq, nodeActVal_roleCount]
      cases a <;> rfl
  · simp only [hl, dite_false]
    have hf : (Finset.univ.filter fun j : Fin (batchMult L R kN rem * sys.toBilateralSystem.aTyp s) =>
        (Option.map (fun x : Σ k, Role × Word5 (poolWidth k) => (x.1, x.2.1))
          (match lastSecondTyp sys (batchMult L R kN rem) s j with
           | none => none
           | some (k, a) => some ⟨k, (a, (sys.defaultWord k a).1)⟩)) = ot) =
        (Finset.univ.filter fun j => lastSecondTyp sys (batchMult L R kN rem) s j = ot) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases lastSecondTyp sys (batchMult L R kN rem) s j <;> simp
    rw [hf]
    exact lastSecondTyp_card sys (batchMult L R kN rem) s ot

/-- Helper constructing `Sig18` from two optional supply values `(d1, d2)` (definitionally transparent!). -/
def mkSigOpt (d1 d2 : Option (Σ k : Pool, Role × Word5 (poolWidth k))) : Sig18 :=
  match d1 with
  | none => none
  | some ⟨k1, (a1, _)⟩ =>
    match d2 with
    | none => some ((k1, a1), none)
    | some ⟨k2, (a2, _)⟩ => some ((k1, a1), some (k2, a2))

/-- Constructive `SupWords (mkSigOpt d1 d2)` with ZERO casts and ZERO `Classical.choose`! -/
def mkSupWordsOpt (d1 d2 : Option (Σ k : Pool, Role × Word5 (poolWidth k)))
    (hd1 : ∀ k a w, d1 = some ⟨k, (a, w)⟩ → sys.HasRole k a w)
    (hd2 : ∀ k a w, d2 = some ⟨k, (a, w)⟩ → sys.HasRole k a w) :
    sys.toBilateralSystem.SupWords (mkSigOpt d1 d2) :=
  match d1, d2, hd1, hd2 with
  | none, _, _, _ => fun idx => Fin.elim0 idx
  | some ⟨k1, (a1, w1)⟩, none, hd1, _ => fun ⟨i, hi⟩ =>
    match i, hi with
    | 0, _ => ⟨w1, hd1 k1 a1 w1 rfl⟩
    | _ + 1, hi => False.elim (by simp [mkSigOpt, sigToList] at hi)
  | some ⟨k1, (a1, w1)⟩, some ⟨k2, (a2, w2)⟩, hd1, hd2 => fun ⟨i, hi⟩ =>
    match i, hi with
    | 0, _ => ⟨w1, hd1 k1 a1 w1 rfl⟩
    | 1, _ => ⟨w2, hd2 k2 a2 w2 rfl⟩
    | _ + 2, hi => False.elim (by simp [mkSigOpt, sigToList] at hi)

lemma mkSupWordsOpt_zero_eq {d1 d2 hd1 hd2} {k1 : Pool} {a1 : Role} {w1 : Word5 (poolWidth k1)}
    (h1 : d1 = some ⟨k1, (a1, w1)⟩) :
    ∃ (h0 : 0 < (sigToList (mkSigOpt d1 d2)).length)
      (hk : ((sigToList (mkSigOpt d1 d2)).get ⟨0, h0⟩).1 = k1),
      castWord5 hk (mkSupWordsOpt sys d1 d2 hd1 hd2 ⟨0, h0⟩).1 = w1 := by
  subst h1
  cases d2 with
  | none => exact ⟨by simp [mkSigOpt, sigToList], rfl, rfl⟩
  | some p2 => rcases p2 with ⟨k2, ⟨a2, w2⟩⟩; exact ⟨by simp [mkSigOpt, sigToList], rfl, rfl⟩

lemma mkSupWordsOpt_one_eq {d1 d2 hd1 hd2} {k1 : Pool} {a1 : Role} {w1 : Word5 (poolWidth k1)}
    {k2 : Pool} {a2 : Role} {w2 : Word5 (poolWidth k2)}
    (h1 : d1 = some ⟨k1, (a1, w1)⟩) (h2 : d2 = some ⟨k2, (a2, w2)⟩) :
    ∃ (h1lt : 1 < (sigToList (mkSigOpt d1 d2)).length)
      (hk : ((sigToList (mkSigOpt d1 d2)).get ⟨1, h1lt⟩).1 = k2),
      castWord5 hk (mkSupWordsOpt sys d1 d2 hd1 hd2 ⟨1, h1lt⟩).1 = w2 := by
  subst h1; subst h2
  exact ⟨by simp [mkSigOpt, sigToList], rfl, rfl⟩

def optWordSpec : Option (Σ k : Pool, Role × Word5 (poolWidth k)) → ℕ
  | none => 0
  | some ⟨_, (_, w)⟩ => specCount w

lemma mkSupWordsOpt_spec_sum {d1 d2 hd1 hd2} :
    (∑ idx : Fin (sigToList (mkSigOpt d1 d2)).length,
      specCount (mkSupWordsOpt sys d1 d2 hd1 hd2 idx).1) =
    optWordSpec d1 + (if d1.isSome then optWordSpec d2 else 0) := by
  cases d1 with
  | none => simp [mkSigOpt, sigToList, optWordSpec]
  | some p1 =>
    rcases p1 with ⟨k1, ⟨a1, w1⟩⟩
    cases d2 with
    | none =>
      change (∑ idx : Fin 1, specCount (mkSupWordsOpt sys (some ⟨k1, (a1, w1)⟩) none hd1 hd2 idx).1) =
        specCount w1 + 0
      rw [Fin.sum_univ_one]; rfl
    | some p2 =>
      rcases p2 with ⟨k2, ⟨a2, w2⟩⟩
      change (∑ idx : Fin 2, specCount (mkSupWordsOpt sys (some ⟨k1, (a1, w1)⟩) (some ⟨k2, (a2, w2)⟩) hd1 hd2 idx).1) =
        specCount w1 + specCount w2
      rw [Fin.sum_univ_two]; rfl

lemma nodeFirstData_hasRole (l : Fin L) (c : Fin (batchW sys L R kN rem))
    {k : Pool} {a : Role} {w : Word5 (poolWidth k)}
    (h : nodeFirstData sys L R kN fam ch p1 pS hmatch l c = some ⟨k, (a, w)⟩) :
    sys.HasRole k a w := by
  unfold nodeFirstData at h
  split at h
  · cases h
  · next k' hk' =>
    injection h with hs
    rcases Sigma.mk.inj_iff.mp hs with ⟨rfl, hp⟩
    have hp' := eq_of_heq hp
    have hr := nodeActVal_hasRole sys L R kN fam ch pS hmatch l k' none
      ((g0Equiv sys L R kN p1 l k').symm ⟨c, hk'⟩)
    rw [hp'] at hr; exact hr

/-- Combined optional second supply data for copy `(l, c)`. -/
noncomputable def nodeSecondDataOpt (l : Fin L) (c : Fin (batchW sys L R kN rem)) :
    Option (Σ k : Pool, Role × Word5 (poolWidth k)) :=
  match h : nodeFirstTyp sys L R kN fam ch p1 pS hmatch l c with
  | none => none
  | some s => nodeSecondData sys L R kN fam ch p2 pS hmatch l s
      ((firstTypEquiv sys L R kN fam ch p1 pS hmatch l s).symm ⟨c, h⟩)

lemma nodeSecondDataOpt_hasRole (l : Fin L) (c : Fin (batchW sys L R kN rem))
    {k : Pool} {a : Role} {w : Word5 (poolWidth k)}
    (h : nodeSecondDataOpt sys L R kN fam ch p1 p2 pS hmatch l c = some ⟨k, (a, w)⟩) :
    sys.HasRole k a w := by
  unfold nodeSecondDataOpt at h
  split at h
  · cases h
  · exact nodeSecondData_hasRole sys L R kN fam ch p2 pS hmatch l _ _ h

/-- Full signature of copy `(l, c)`! -/
noncomputable def nodeBatchSig (l : Fin L) (c : Fin (batchW sys L R kN rem)) : Sig18 :=
  mkSigOpt (nodeFirstData sys L R kN fam ch p1 pS hmatch l c)
    (nodeSecondDataOpt sys L R kN fam ch p1 p2 pS hmatch l c)

lemma nodeBatchSig_eq_match (l : Fin L) (c : Fin (batchW sys L R kN rem)) :
    nodeBatchSig sys L R kN fam ch p1 p2 pS hmatch l c =
    match h : nodeFirstTyp sys L R kN fam ch p1 pS hmatch l c with
    | none => none
    | some s => some (s, (nodeSecondData sys L R kN fam ch p2 pS hmatch l s
        ((firstTypEquiv sys L R kN fam ch p1 pS hmatch l s).symm ⟨c, h⟩)).map fun x => (x.1, x.2.1)) := by
  cases h1 : nodeFirstData sys L R kN fam ch p1 pS hmatch l c with
  | none =>
    have hft : nodeFirstTyp sys L R kN fam ch p1 pS hmatch l c = none := by simp [nodeFirstTyp, h1]
    simp only [nodeBatchSig, mkSigOpt, h1]
    split
    · rfl
    · next s hs => rw [hft] at hs; cases hs
  | some p1d =>
    rcases p1d with ⟨k1, ⟨a1, w1⟩⟩
    have hft : nodeFirstTyp sys L R kN fam ch p1 pS hmatch l c = some (k1, a1) := by simp [nodeFirstTyp, h1]
    have hopt : nodeSecondDataOpt sys L R kN fam ch p1 p2 pS hmatch l c =
        nodeSecondData sys L R kN fam ch p2 pS hmatch l (k1, a1)
          ((firstTypEquiv sys L R kN fam ch p1 pS hmatch l (k1, a1)).symm ⟨c, hft⟩) := by
      unfold nodeSecondDataOpt
      split
      · next h0 => rw [hft] at h0; cases h0
      · next s hs =>
        have hss : s = (k1, a1) := Option.some.inj (hs.symm.trans hft)
        subst s; rfl
    simp only [nodeBatchSig, mkSigOpt, h1, hopt]
    have hRHS : (match h : nodeFirstTyp sys L R kN fam ch p1 pS hmatch l c with
        | none => (none : Sig18)
        | some s =>
          some (s, (nodeSecondData sys L R kN fam ch p2 pS hmatch l s
            ((firstTypEquiv sys L R kN fam ch p1 pS hmatch l s).symm ⟨c, h⟩)).map fun x => (x.1, x.2.1))) =
        some ((k1, a1), (nodeSecondData sys L R kN fam ch p2 pS hmatch l (k1, a1)
          ((firstTypEquiv sys L R kN fam ch p1 pS hmatch l (k1, a1)).symm ⟨c, hft⟩)).map fun x => (x.1, x.2.1)) := by
      split
      · next h0 => rw [hft] at h0; cases h0
      · next s' hs' =>
        have hss' : s' = (k1, a1) := Option.some.inj (hs'.symm.trans hft)
        subst s'; rfl
    rw [hRHS]
    cases nodeSecondData sys L R kN fam ch p2 pS hmatch l (k1, a1)
      ((firstTypEquiv sys L R kN fam ch p1 pS hmatch l (k1, a1)).symm ⟨c, hft⟩) <;> rfl

lemma nodeBatchSig_firstPool (l : Fin L) (c : Fin (batchW sys L R kN rem)) :
    firstSigPool (nodeBatchSig sys L R kN fam ch p1 p2 pS hmatch l c) = (p1 l).1 c := by
  cases hp : (p1 l).1 c with
  | none =>
    have hfd : nodeFirstData sys L R kN fam ch p1 pS hmatch l c = none := by
      unfold nodeFirstData
      split
      · rfl
      · next k hk => rw [hp] at hk; cases hk
    simp [nodeBatchSig, mkSigOpt, hfd, firstSigPool]
  | some k =>
    have hfd : nodeFirstData sys L R kN fam ch p1 pS hmatch l c =
        some ⟨k, nodeActVal sys L R kN fam ch pS hmatch l k none ((g0Equiv sys L R kN p1 l k).symm ⟨c, hp⟩)⟩ := by
      unfold nodeFirstData; split
      · next h0 => rw [hp] at h0; cases h0
      · next k' hk' =>
        have hk : k' = k := Option.some.inj (hk'.symm.trans hp)
        subst k'; rfl
    simp only [nodeBatchSig, mkSigOpt, hfd]
    cases nodeSecondDataOpt sys L R kN fam ch p1 p2 pS hmatch l c <;> rfl

lemma nodeBatchSig_firstTyp (l : Fin L) (c : Fin (batchW sys L R kN rem)) :
    firstSigTyp (nodeBatchSig sys L R kN fam ch p1 p2 pS hmatch l c) =
    nodeFirstTyp sys L R kN fam ch p1 pS hmatch l c := by
  rw [nodeBatchSig_eq_match]
  split <;> simp_all [firstSigTyp]

lemma nodeBatchSig_secondPool (l : Fin L) (hl : l.val + 1 < L) (s : Typ)
    (j : Fin (batchMult L R kN rem * sys.toBilateralSystem.aTyp s)) :
    secondSigPool (nodeBatchSig sys L R kN fam ch p1 p2 pS hmatch l
      (firstTypEquiv sys L R kN fam ch p1 pS hmatch l s j).1) =
    (p2 ⟨l.val, by omega⟩ s).1 j := by
  rw [nodeBatchSig_eq_match]
  have hf := (firstTypEquiv sys L R kN fam ch p1 pS hmatch l s j).2
  split
  · next h0 => rw [hf] at h0; cases h0
  · next s' hs' =>
    have hs : s' = s := Option.some.inj (hs'.symm.trans hf)
    subst s'
    have hsub : (⟨(firstTypEquiv sys L R kN fam ch p1 pS hmatch l s j).1, hs'⟩ :
        {c // nodeFirstTyp sys L R kN fam ch p1 pS hmatch l c = some s}) =
        firstTypEquiv sys L R kN fam ch p1 pS hmatch l s j := Subtype.ext rfl
    rw [hsub, Equiv.symm_apply_apply]
    unfold nodeSecondData
    simp only [hl, dite_true]
    split
    · next hp2 => simp [secondSigPool, hp2]
    · next k hp2 => simp [secondSigPool, hp2]

lemma nodeBatchSig_card (l : Fin L) (σ : Sig18) :
    (Finset.univ.filter fun c : Fin (batchW sys L R kN rem) =>
      nodeBatchSig sys L R kN fam ch p1 p2 pS hmatch l c = σ).card =
    batchMult L R kN rem * sys.toBilateralSystem.Nsig σ := by
  cases σ with
  | none =>
    have hf : (Finset.univ.filter fun c : Fin (batchW sys L R kN rem) =>
        nodeBatchSig sys L R kN fam ch p1 p2 pS hmatch l c = none) =
        (Finset.univ.filter fun c => nodeFirstTyp sys L R kN fam ch p1 pS hmatch l c = none) := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [nodeBatchSig_eq_match]
      split <;> simp_all
    rw [hf]
    exact nodeFirstTyp_card_none sys L R kN fam ch p1 pS hmatch l
  | some pair =>
    rcases pair with ⟨s, ot⟩
    rw [← nodeSecondData_typ_card sys L R kN fam ch p2 pS hmatch l s ot]
    symm
    refine Finset.card_bij (fun j _ => (firstTypEquiv sys L R kN fam ch p1 pS hmatch l s j).1) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [nodeBatchSig_eq_match]
      have hf := (firstTypEquiv sys L R kN fam ch p1 pS hmatch l s j).2
      split
      · next h0 => rw [hf] at h0; cases h0
      · next s' hs' =>
        have hs : s' = s := Option.some.inj (hs'.symm.trans hf)
        subst s'
        have hsub : (⟨(firstTypEquiv sys L R kN fam ch p1 pS hmatch l s j).1, hs'⟩ :
            {c // nodeFirstTyp sys L R kN fam ch p1 pS hmatch l c = some s}) =
            firstTypEquiv sys L R kN fam ch p1 pS hmatch l s j := Subtype.ext rfl
        rw [hsub, Equiv.symm_apply_apply, hj.2]
    · intro j₁ _ j₂ _ hEq
      exact (firstTypEquiv sys L R kN fam ch p1 pS hmatch l s).injective (Subtype.ext hEq)
    · intro c hc
      rw [Finset.mem_filter] at hc
      have h1 := hc.2
      rw [nodeBatchSig_eq_match] at h1
      split at h1
      · cases h1
      · next s' hs' =>
        injection h1 with hp
        rcases Prod.mk.inj hp with ⟨rfl, hot⟩
        refine ⟨(firstTypEquiv sys L R kN fam ch p1 pS hmatch l s').symm ⟨c, hs'⟩, ?_, by simp⟩
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hot⟩

/-- Full signature assignment on `Fin (nCopy (rem + 1))`! -/
noncomputable def nodeSigAssign : Fin (nCopy sys L R kN (rem + 1)) → Sig18 :=
  fun idx =>
    let lc := (copyIdxEquiv sys L R kN rem).symm idx
    nodeBatchSig sys L R kN fam ch p1 p2 pS hmatch lc.1 lc.2

lemma nodeSigAssign_card (σ : Sig18) :
    (Finset.univ.filter fun idx : Fin (nCopy sys L R kN (rem + 1)) =>
      nodeSigAssign sys L R kN fam ch p1 p2 pS hmatch idx = σ).card =
    multAt L R kN (rem + 1) * sys.C_sig σ * sys.toBilateralSystem.sigV σ := by
  rw [Finset.card_filter, ← Equiv.sum_comp (copyIdxEquiv sys L R kN rem), Fintype.sum_prod_type]
  have hinner : ∀ l : Fin L,
      (∑ c : Fin (batchW sys L R kN rem),
        if nodeSigAssign sys L R kN fam ch p1 p2 pS hmatch (copyIdxEquiv sys L R kN rem (l, c)) = σ
        then 1 else 0) = batchMult L R kN rem * sys.toBilateralSystem.Nsig σ := by
    intro l
    have hsimp : ∀ c : Fin (batchW sys L R kN rem),
        nodeSigAssign sys L R kN fam ch p1 p2 pS hmatch (copyIdxEquiv sys L R kN rem (l, c)) =
        nodeBatchSig sys L R kN fam ch p1 p2 pS hmatch l c := fun c => by simp [nodeSigAssign]
    simp_rw [hsimp]
    rw [← Finset.card_filter, nodeBatchSig_card]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      ← mul_assoc, L_mul_batchMult]
  unfold BilateralSystem.Nsig; ring

/-- Supply words `SupWords (nodeBatchSig l c)` assembled directly from `nodeFirstData` and `nodeSecondDataOpt`! -/
noncomputable def nodeBatchSupW (l : Fin L) (c : Fin (batchW sys L R kN rem)) :
    sys.toBilateralSystem.SupWords (nodeBatchSig sys L R kN fam ch p1 p2 pS hmatch l c) :=
  mkSupWordsOpt sys
    (nodeFirstData sys L R kN fam ch p1 pS hmatch l c)
    (nodeSecondDataOpt sys L R kN fam ch p1 p2 pS hmatch l c)
    (fun _ _ _ h => nodeFirstData_hasRole sys L R kN fam ch p1 pS hmatch l c h)
    (fun _ _ _ h => nodeSecondDataOpt_hasRole sys L R kN fam ch p1 p2 pS hmatch l c h)

/-- Exact first supply word equality for `nodeBatchSupW`. -/
lemma nodeBatchSupW_zero_eq (l : Fin L) (k : Pool)
    (x : Fin (batchMult L R kN rem * sys.toBilateralSystem.grpSize k none)) :
    let c := (g0Equiv sys L R kN p1 l k x).1
    let σ := nodeBatchSig sys L R kN fam ch p1 p2 pS hmatch l c
    ∃ (h0 : 0 < (sigToList σ).length) (hk : ((sigToList σ).get ⟨0, h0⟩).1 = k),
      castWord5 hk (nodeBatchSupW sys L R kN fam ch p1 p2 pS hmatch l c ⟨0, h0⟩).1 =
      (nodeActVal sys L R kN fam ch pS hmatch l k none x).2 := by
  intro c σ
  have hp : (p1 l).1 c = some k := (g0Equiv sys L R kN p1 l k x).2
  have hfd : nodeFirstData sys L R kN fam ch p1 pS hmatch l c =
      some ⟨k, nodeActVal sys L R kN fam ch pS hmatch l k none x⟩ := by
    dsimp only [nodeFirstData]
    split
    · next h0 => rw [hp] at h0; cases h0
    · next k' hk' =>
      have hk : k' = k := Option.some.inj (hk'.symm.trans hp)
      subst k'
      have hsub : (⟨c, hk'⟩ : {y // (p1 l).1 y = some k}) = g0Equiv sys L R kN p1 l k x := Subtype.ext rfl
      rw [hsub, Equiv.symm_apply_apply]
  exact mkSupWordsOpt_zero_eq sys hfd

/-- Exact second supply word equality for `nodeBatchSupW` (for `l + 1 < L`). -/
lemma nodeBatchSupW_one_eq (l : Fin L) (hl : l.val + 1 < L) (s : Typ) (k : Pool)
    (x : Fin (batchMult L R kN rem * sys.toBilateralSystem.grpSize k (some s))) :
    let l_idx : Fin (L - 1) := ⟨l.val, by omega⟩
    let l' : Fin L := ⟨l.val + 1, hl⟩
    let j := (gsEquiv sys L R kN p2 l_idx s k x).1
    let c := (firstTypEquiv sys L R kN fam ch p1 pS hmatch l s j).1
    let σ := nodeBatchSig sys L R kN fam ch p1 p2 pS hmatch l c
    ∃ (h1 : 1 < (sigToList σ).length) (hk : ((sigToList σ).get ⟨1, h1⟩).1 = k),
      castWord5 hk (nodeBatchSupW sys L R kN fam ch p1 p2 pS hmatch l c ⟨1, h1⟩).1 =
      (nodeActVal sys L R kN fam ch pS hmatch l' k (some s) x).2 := by
  intro l_idx l' j c σ
  have hft : nodeFirstTyp sys L R kN fam ch p1 pS hmatch l c = some s :=
    (firstTypEquiv sys L R kN fam ch p1 pS hmatch l s j).2
  have hfd : ∃ w1 : Word5 (poolWidth s.1),
      nodeFirstData sys L R kN fam ch p1 pS hmatch l c = some ⟨s.1, (s.2, w1)⟩ := by
    dsimp only [nodeFirstTyp] at hft
    cases h : nodeFirstData sys L R kN fam ch p1 pS hmatch l c with
    | none => rw [h] at hft; cases hft
    | some p =>
      rcases p with ⟨k1, ⟨a1, w1⟩⟩
      rw [h] at hft
      simp only [Option.map_some, Option.some.injEq] at hft
      subst hft
      exact ⟨w1, rfl⟩
  rcases hfd with ⟨w1, hw1⟩
  have hp2 : (p2 l_idx s).1 j = some k := (gsEquiv sys L R kN p2 l_idx s k x).2
  have hsd : nodeSecondData sys L R kN fam ch p2 pS hmatch l s j =
      some ⟨k, nodeActVal sys L R kN fam ch pS hmatch l' k (some s) x⟩ := by
    unfold nodeSecondData
    simp only [hl, dite_true]
    split
    · next h0 => rw [hp2] at h0; cases h0
    · next k' hk' =>
      have hk : k' = k := Option.some.inj (hk'.symm.trans hp2)
      subst k'
      have hsub : (⟨j, hk'⟩ : {u // (p2 l_idx s).1 u = some k}) = gsEquiv sys L R kN p2 l_idx s k x :=
        Subtype.ext rfl
      rw [hsub, Equiv.symm_apply_apply]
  have hj_eq : (firstTypEquiv sys L R kN fam ch p1 pS hmatch l s).symm ⟨c, hft⟩ = j := by
    have hsub : (⟨c, hft⟩ : {u // nodeFirstTyp sys L R kN fam ch p1 pS hmatch l u = some s}) =
        firstTypEquiv sys L R kN fam ch p1 pS hmatch l s j := Subtype.ext rfl
    rw [hsub, Equiv.symm_apply_apply]
  have hsdOpt : nodeSecondDataOpt sys L R kN fam ch p1 p2 pS hmatch l c =
      some ⟨k, nodeActVal sys L R kN fam ch pS hmatch l' k (some s) x⟩ := by
    unfold nodeSecondDataOpt
    split
    · next h0 => rw [hft] at h0; cases h0
    · next s' hs' =>
      have hss : s' = s := Option.some.inj (hs'.symm.trans hft)
      subst s'
      rw [hj_eq, hsd]
  exact mkSupWordsOpt_one_eq sys hw1 hsdOpt

/-- Exact telescoping `specCount` bound for ALL supply marks of ALL `L` batches PLUS batch-0 substitutes:
    `∑ l c idx, specCount (supW l c idx) + ∑ subst, specCount (substWord) ≤ 45 * W + ∑ l r, parOutSpec (ch l r)`! -/
lemma node_supply_plus_subst_spec_le (hL : 0 < L) :
    (∑ l : Fin L, ∑ c : Fin (batchW sys L R kN rem),
      ∑ idx : Fin (sigToList (nodeBatchSig sys L R kN fam ch p1 p2 pS hmatch l c)).length,
        specCount (nodeBatchSupW sys L R kN fam ch p1 p2 pS hmatch l c idx).1) +
    (∑ k : Pool, ∑ s : Typ, ∑ x : Fin (batchMult L R kN rem * sys.toBilateralSystem.psPool s (some k)),
      specCount (nodeActVal sys L R kN fam ch pS hmatch ⟨0, hL⟩ k (some s) x).2) ≤
    45 * batchW sys L R kN rem +
    ∑ l : Fin L, ∑ r : Fin R, parOutSpec sys L R kN fam (ch l r) := by
  -- Split every copy's supply sum into (1st mark `specCount`) + (2nd mark `specCount`) via `mkSupWordsOpt_spec_sum`!
  have hcopy_split : ∀ (l : Fin L) (c : Fin (batchW sys L R kN rem)),
      (∑ idx : Fin (sigToList (nodeBatchSig sys L R kN fam ch p1 p2 pS hmatch l c)).length,
        specCount (nodeBatchSupW sys L R kN fam ch p1 p2 pS hmatch l c idx).1) =
      (match nodeFirstData sys L R kN fam ch p1 pS hmatch l c with
       | none => 0 | some ⟨_, (_, w)⟩ => specCount w) +
      (match h : nodeFirstTyp sys L R kN fam ch p1 pS hmatch l c with
       | none => 0
       | some s =>
         match nodeSecondData sys L R kN fam ch p2 pS hmatch l s
           ((firstTypEquiv sys L R kN fam ch p1 pS hmatch l s).symm ⟨c, h⟩) with
         | none => 0 | some ⟨_, (_, w)⟩ => specCount w) := by
    intro l c
    refine (mkSupWordsOpt_spec_sum sys).trans (congrArg₂ (· + ·) ?_ ?_)
    · cases nodeFirstData sys L R kN fam ch p1 pS hmatch l c <;> rfl
    · cases h1 : nodeFirstData sys L R kN fam ch p1 pS hmatch l c with
      | none =>
        have hft : nodeFirstTyp sys L R kN fam ch p1 pS hmatch l c = none := by simp [nodeFirstTyp, h1]
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        split
        · rfl
        · next s hs => rw [hft] at hs; cases hs
      | some p1d =>
        rcases p1d with ⟨k1, ⟨a1, w1⟩⟩
        have hft : nodeFirstTyp sys L R kN fam ch p1 pS hmatch l c = some (k1, a1) := by simp [nodeFirstTyp, h1]
        simp only [Option.isSome_some, ↓reduceIte]
        have hopt : nodeSecondDataOpt sys L R kN fam ch p1 p2 pS hmatch l c =
            nodeSecondData sys L R kN fam ch p2 pS hmatch l (k1, a1)
              ((firstTypEquiv sys L R kN fam ch p1 pS hmatch l (k1, a1)).symm ⟨c, hft⟩) := by
          unfold nodeSecondDataOpt
          split
          · next h0 => rw [hft] at h0; cases h0
          · next s hs =>
            have hss : s = (k1, a1) := Option.some.inj (hs.symm.trans hft)
            subst s; rfl
        rw [hopt]
        split
        · next h0 => rw [hft] at h0; cases h0
        · next s hs =>
          have hss : s = (k1, a1) := Option.some.inj (hs.symm.trans hft)
          subst s
          cases nodeSecondData sys L R kN fam ch p2 pS hmatch l (k1, a1)
            ((firstTypEquiv sys L R kN fam ch p1 pS hmatch l (k1, a1)).symm ⟨c, hft⟩) <;> rfl
  simp_rw [hcopy_split, Finset.sum_add_distrib]
  -- Sum of 1st marks in batch `l` = `∑ k, ∑ x, specCount (nodeActVal l k none x).2`!
  have hsum1 : ∀ l : Fin L,
      (∑ c : Fin (batchW sys L R kN rem),
        match nodeFirstData sys L R kN fam ch p1 pS hmatch l c with
        | none => 0 | some ⟨_, (_, w)⟩ => specCount w) =
      ∑ k : Pool, ∑ x : Fin (batchMult L R kN rem * sys.toBilateralSystem.grpSize k none),
        specCount (nodeActVal sys L R kN fam ch pS hmatch l k none x).2 := by
    intro l
    rw [← Finset.sum_fiberwise_of_maps_to (g := (p1 l).1) (t := (Finset.univ : Finset (Option Pool)))
      (fun _ _ => Finset.mem_univ _), Fintype.sum_option]
    have hnone0 : (∑ c ∈ Finset.univ.filter (fun c => (p1 l).1 c = none),
        match nodeFirstData sys L R kN fam ch p1 pS hmatch l c with
        | none => 0 | some ⟨_, (_, w)⟩ => specCount w) = 0 := by
      apply Finset.sum_eq_zero; intro c hc
      have hp := (Finset.mem_filter.mp hc).2
      have hfd0 : nodeFirstData sys L R kN fam ch p1 pS hmatch l c = none := by
        unfold nodeFirstData; split
        · rfl
        · next k hk => rw [hp] at hk; cases hk
      rw [hfd0]
    rw [hnone0, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    symm
    refine Finset.sum_bij (fun x _ => (g0Equiv sys L R kN p1 l k x).1) ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (g0Equiv sys L R kN p1 l k x).2⟩
    · intro x₁ _ x₂ _ hEq
      exact (g0Equiv sys L R kN p1 l k).injective (Subtype.ext hEq)
    · intro c hc
      exact ⟨(g0Equiv sys L R kN p1 l k).symm ⟨c, (Finset.mem_filter.mp hc).2⟩, Finset.mem_univ _, by simp⟩
    · intro x _
      have hp := (g0Equiv sys L R kN p1 l k x).2
      have hfd : nodeFirstData sys L R kN fam ch p1 pS hmatch l (g0Equiv sys L R kN p1 l k x).1 =
          some ⟨k, nodeActVal sys L R kN fam ch pS hmatch l k none x⟩ := by
        unfold nodeFirstData
        split
        · next h0 => rw [hp] at h0; cases h0
        · next k' hk' =>
          have hk : k' = k := Option.some.inj (hk'.symm.trans hp)
          subst k'
          have hsub : (⟨(g0Equiv sys L R kN p1 l k x).1, hk'⟩ : {c // (p1 l).1 c = some k}) =
              g0Equiv sys L R kN p1 l k x := Subtype.ext rfl
          rw [hsub, Equiv.symm_apply_apply]
      rw [hfd]
  -- Sum of 2nd marks in batch `l` with `hl : l.val + 1 < L` = `∑ k, ∑ s, ∑ x, specCount (nodeActVal (l+1) k (some s) x).2`!
  have hsum2_lt : ∀ (l : Fin L) (hl : l.val + 1 < L),
      (∑ c : Fin (batchW sys L R kN rem),
        match h : nodeFirstTyp sys L R kN fam ch p1 pS hmatch l c with
        | none => 0
        | some s =>
          match nodeSecondData sys L R kN fam ch p2 pS hmatch l s
            ((firstTypEquiv sys L R kN fam ch p1 pS hmatch l s).symm ⟨c, h⟩) with
          | none => 0 | some ⟨_, (_, w)⟩ => specCount w) =
      ∑ k : Pool, ∑ s : Typ, ∑ x : Fin (batchMult L R kN rem * sys.toBilateralSystem.grpSize k (some s)),
        specCount (nodeActVal sys L R kN fam ch pS hmatch ⟨l.val + 1, hl⟩ k (some s) x).2 := by
    intro l hl
    let l_idx : Fin (L - 1) := ⟨l.val, by omega⟩
    let l' : Fin L := ⟨l.val + 1, hl⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := nodeFirstTyp sys L R kN fam ch p1 pS hmatch l)
      (t := (Finset.univ : Finset (Option Typ))) (fun _ _ => Finset.mem_univ _), Fintype.sum_option]
    have hnone0 : (∑ c ∈ Finset.univ.filter (fun c => nodeFirstTyp sys L R kN fam ch p1 pS hmatch l c = none),
        match h : nodeFirstTyp sys L R kN fam ch p1 pS hmatch l c with
        | none => 0
        | some s =>
          match nodeSecondData sys L R kN fam ch p2 pS hmatch l s
            ((firstTypEquiv sys L R kN fam ch p1 pS hmatch l s).symm ⟨c, h⟩) with
          | none => 0 | some ⟨_, (_, w)⟩ => specCount w) = 0 := by
      apply Finset.sum_eq_zero; intro c hc
      have h0 := (Finset.mem_filter.mp hc).2
      split
      · rfl
      · next s hs => rw [h0] at hs; cases hs
    rw [hnone0, zero_add, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hre1 : (∑ c ∈ Finset.univ.filter (fun c => nodeFirstTyp sys L R kN fam ch p1 pS hmatch l c = some s),
        match h : nodeFirstTyp sys L R kN fam ch p1 pS hmatch l c with
        | none => 0
        | some s₀ =>
          match nodeSecondData sys L R kN fam ch p2 pS hmatch l s₀
            ((firstTypEquiv sys L R kN fam ch p1 pS hmatch l s₀).symm ⟨c, h⟩) with
          | none => 0 | some ⟨_, (_, w)⟩ => specCount w) =
        ∑ j : Fin (batchMult L R kN rem * sys.toBilateralSystem.aTyp s),
          match nodeSecondData sys L R kN fam ch p2 pS hmatch l s j with
          | none => 0 | some ⟨_, (_, w)⟩ => specCount w := by
      symm
      refine Finset.sum_bij (fun j _ => (firstTypEquiv sys L R kN fam ch p1 pS hmatch l s j).1) ?_ ?_ ?_ ?_
      · intro j _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (firstTypEquiv sys L R kN fam ch p1 pS hmatch l s j).2⟩
      · intro j₁ _ j₂ _ hEq
        exact (firstTypEquiv sys L R kN fam ch p1 pS hmatch l s).injective (Subtype.ext hEq)
      · intro c hc
        exact ⟨(firstTypEquiv sys L R kN fam ch p1 pS hmatch l s).symm ⟨c, (Finset.mem_filter.mp hc).2⟩,
          Finset.mem_univ _, by simp⟩
      · intro j _
        have hf := (firstTypEquiv sys L R kN fam ch p1 pS hmatch l s j).2
        have hEq : (match h : nodeFirstTyp sys L R kN fam ch p1 pS hmatch l
              (firstTypEquiv sys L R kN fam ch p1 pS hmatch l s j).1 with
            | none => 0
            | some s₀ =>
              match nodeSecondData sys L R kN fam ch p2 pS hmatch l s₀
                ((firstTypEquiv sys L R kN fam ch p1 pS hmatch l s₀).symm ⟨_, h⟩) with
              | none => 0 | some ⟨_, (_, w)⟩ => specCount w) =
            match nodeSecondData sys L R kN fam ch p2 pS hmatch l s j with
            | none => 0 | some ⟨_, (_, w)⟩ => specCount w := by
          split
          · next h0 => rw [hf] at h0; cases h0
          · next s₀ hs₀ =>
            have hss : s₀ = s := Option.some.inj (hs₀.symm.trans hf)
            subst s₀
            have hsub : (⟨(firstTypEquiv sys L R kN fam ch p1 pS hmatch l s j).1, hs₀⟩ :
                {c // nodeFirstTyp sys L R kN fam ch p1 pS hmatch l c = some s}) =
                firstTypEquiv sys L R kN fam ch p1 pS hmatch l s j := Subtype.ext rfl
            rw [hsub, Equiv.symm_apply_apply]
        exact hEq.symm
    rw [hre1]
    -- Now fiber by `(p2 l_idx s).1`!
    rw [← Finset.sum_fiberwise_of_maps_to (g := (p2 l_idx s).1) (t := (Finset.univ : Finset (Option Pool)))
      (fun _ _ => Finset.mem_univ _), Fintype.sum_option]
    have hp2_none0 : (∑ j ∈ Finset.univ.filter (fun j => (p2 l_idx s).1 j = none),
        match nodeSecondData sys L R kN fam ch p2 pS hmatch l s j with
        | none => 0 | some ⟨_, (_, w)⟩ => specCount w) = 0 := by
      apply Finset.sum_eq_zero; intro j hj
      have h0 := (Finset.mem_filter.mp hj).2
      have hsd0 : nodeSecondData sys L R kN fam ch p2 pS hmatch l s j = none := by
        unfold nodeSecondData
        simp only [hl, dite_true]
        split
        · rfl
        · next k hk => rw [h0] at hk; cases hk
      rw [hsd0]
    rw [hp2_none0, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    symm
    refine Finset.sum_bij (fun x _ => (gsEquiv sys L R kN p2 l_idx s k x).1) ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (gsEquiv sys L R kN p2 l_idx s k x).2⟩
    · intro x₁ _ x₂ _ hEq
      exact (gsEquiv sys L R kN p2 l_idx s k).injective (Subtype.ext hEq)
    · intro j hj
      exact ⟨(gsEquiv sys L R kN p2 l_idx s k).symm ⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, by simp⟩
    · intro x _
      have hp := (gsEquiv sys L R kN p2 l_idx s k x).2
      have hsd : nodeSecondData sys L R kN fam ch p2 pS hmatch l s (gsEquiv sys L R kN p2 l_idx s k x).1 =
          some ⟨k, nodeActVal sys L R kN fam ch pS hmatch ⟨l.val + 1, hl⟩ k (some s) x⟩ := by
        unfold nodeSecondData
        simp only [hl, dite_true]
        split
        · next h0 => rw [hp] at h0; cases h0
        · next k' hk' =>
          have hk : k' = k := Option.some.inj (hk'.symm.trans hp)
          subst k'
          have hsub : (⟨(gsEquiv sys L R kN p2 l_idx s k x).1, hk'⟩ : {j // (p2 l_idx s).1 j = some k}) =
              gsEquiv sys L R kN p2 l_idx s k x := Subtype.ext rfl
          rw [hsub, Equiv.symm_apply_apply]
      rw [hsd]
  -- Sum of 2nd marks in last batch `l = L - 1` is `≤ 45 * batchW`!
  have hsum2_last :
      (∑ c : Fin (batchW sys L R kN rem),
        match h : nodeFirstTyp sys L R kN fam ch p1 pS hmatch ⟨L - 1, by omega⟩ c with
        | none => 0
        | some s =>
          match nodeSecondData sys L R kN fam ch p2 pS hmatch ⟨L - 1, by omega⟩ s
            ((firstTypEquiv sys L R kN fam ch p1 pS hmatch ⟨L - 1, by omega⟩ s).symm ⟨c, h⟩) with
          | none => 0 | some ⟨_, (_, w)⟩ => specCount w) ≤ 45 * batchW sys L R kN rem := by
    calc _ ≤ ∑ _c : Fin (batchW sys L R kN rem), 45 := by
            refine Finset.sum_le_sum fun c _ => ?_
            split
            · omega
            · split
              · omega
              · exact specCount_word5_le _ _
      _ = 45 * batchW sys L R kN rem := by simp [mul_comm]
  -- Combine: total active specCount in batch `l` = `∑ r, parOutSpec (ch l r)`!
  have hbatch_tot : ∀ l : Fin L,
      (∑ k : Pool, ∑ x : Fin (batchMult L R kN rem * sys.toBilateralSystem.grpSize k none),
        specCount (nodeActVal sys L R kN fam ch pS hmatch l k none x).2) +
      (∑ k : Pool, ∑ s : Typ, ∑ x : Fin (batchMult L R kN rem * sys.toBilateralSystem.grpSize k (some s)),
        specCount (nodeActVal sys L R kN fam ch pS hmatch l k (some s) x).2) =
      ∑ r : Fin R, parOutSpec sys L R kN fam (ch l r) := by
    intro l
    rw [← batchSeqState_spec_sum sys L R kN fam (ch l), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sum_activeVal_spec sys (batchSeqState_counts sys L R kN fam (ch l) k).2.2 (pS l k) (hmatch l k).1,
        Fintype.sum_option]
    rfl
  -- Reindex `∑ l < L - 1` of 2nd marks + batch-0 substitutes = `∑ l : Fin L` of group-`some s` active vals!
  have hsum2_reidx :
      (∑ l : Fin L,
        ∑ c : Fin (batchW sys L R kN rem),
          match h : nodeFirstTyp sys L R kN fam ch p1 pS hmatch l c with
          | none => 0
          | some s =>
            match nodeSecondData sys L R kN fam ch p2 pS hmatch l s
              ((firstTypEquiv sys L R kN fam ch p1 pS hmatch l s).symm ⟨c, h⟩) with
            | none => 0 | some ⟨_, (_, w)⟩ => specCount w) +
      (∑ k : Pool, ∑ s : Typ, ∑ x : Fin (batchMult L R kN rem * sys.toBilateralSystem.psPool s (some k)),
        specCount (nodeActVal sys L R kN fam ch pS hmatch ⟨0, hL⟩ k (some s) x).2) ≤
      45 * batchW sys L R kN rem +
      ∑ l : Fin L, ∑ k : Pool, ∑ s : Typ,
        ∑ x : Fin (batchMult L R kN rem * sys.toBilateralSystem.grpSize k (some s)),
          specCount (nodeActVal sys L R kN fam ch pS hmatch l k (some s) x).2 := by
    have hL_eq : L = (L - 1) + 1 := by omega
    -- Split `Fin L` at `last` (on LHS) and at `0` (on RHS)!
    let f2 (l : Fin L) : ℕ :=
      ∑ c : Fin (batchW sys L R kN rem),
        match h : nodeFirstTyp sys L R kN fam ch p1 pS hmatch l c with
        | none => 0
        | some s =>
          match nodeSecondData sys L R kN fam ch p2 pS hmatch l s
            ((firstTypEquiv sys L R kN fam ch p1 pS hmatch l s).symm ⟨c, h⟩) with
          | none => 0 | some ⟨_, (_, w)⟩ => specCount w
    let g2 (l : Fin L) : ℕ :=
      ∑ k : Pool, ∑ s : Typ,
        ∑ x : Fin (batchMult L R kN rem * sys.toBilateralSystem.grpSize k (some s)),
          specCount (nodeActVal sys L R kN fam ch pS hmatch l k (some s) x).2
    have hsplitL : ∑ l : Fin L, f2 l =
        (∑ j : Fin (L - 1), f2 ⟨j.val, by omega⟩) + f2 ⟨L - 1, by omega⟩ := by
      rw [Fintype.sum_equiv (finCongr hL_eq) (fun l => f2 l) (fun l => f2 (l.cast hL_eq.symm))
        (fun _ => by simp), Fin.sum_univ_castSucc]
      rfl
    have hsplitR : ∑ l : Fin L, g2 l =
        g2 ⟨0, hL⟩ + ∑ j : Fin (L - 1), g2 ⟨j.val + 1, by omega⟩ := by
      rw [Fintype.sum_equiv (finCongr hL_eq) (fun l => g2 l) (fun l => g2 (l.cast hL_eq.symm))
        (fun _ => by simp), Fin.sum_univ_succ]
      rfl
    have hmatch_j : ∑ j : Fin (L - 1), f2 ⟨j.val, by omega⟩ =
        ∑ j : Fin (L - 1), g2 ⟨j.val + 1, by omega⟩ :=
      Finset.sum_congr rfl fun j _ => hsum2_lt ⟨j.val, by omega⟩ (by dsimp only; omega)
    change (∑ l : Fin L, f2 l) + g2 ⟨0, hL⟩ ≤ 45 * batchW sys L R kN rem + ∑ l : Fin L, g2 l
    rw [hsplitL, hsplitR, hmatch_j]
    have hlast : f2 ⟨L - 1, by omega⟩ ≤ 45 * batchW sys L R kN rem := hsum2_last
    linarith
  simp_rw [hsum1]
  have htot_sum : (∑ l : Fin L, ∑ k : Pool, ∑ x : Fin (batchMult L R kN rem * sys.toBilateralSystem.grpSize k none),
        specCount (nodeActVal sys L R kN fam ch pS hmatch l k none x).2) +
      (∑ l : Fin L, ∑ k : Pool, ∑ s : Typ,
        ∑ x : Fin (batchMult L R kN rem * sys.toBilateralSystem.grpSize k (some s)),
          specCount (nodeActVal sys L R kN fam ch pS hmatch l k (some s) x).2) =
      ∑ l : Fin L, ∑ r : Fin R, parOutSpec sys L R kN fam (ch l r) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => hbatch_tot l
  omega

/-- Full supply-word map on `Fin (nCopy (rem + 1))`. -/
noncomputable def nodeSupW :
    ∀ idx : Fin (nCopy sys L R kN (rem + 1)),
      sys.toBilateralSystem.SupWords (nodeSigAssign sys L R kN fam ch p1 p2 pS hmatch idx) :=
  fun idx =>
    let lc := (copyIdxEquiv sys L R kN rem).symm idx
    nodeBatchSupW sys L R kN fam ch p1 p2 pS hmatch lc.1 lc.2

end InternalWiring

/-- Concrete assignment structure for an internal node of height `rem + 1`. -/
structure InternalAssign {rem : ℕ} (fam : SubtreeFamily sys L R kN rem)
    (sc : SubtreeSched sys L R kN (rem + 1)) where
  ch : ∀ l : Fin L, ∀ r : Fin R, fam.Assign (sc.1 l r)
  p1 : Fin L → ExactP1 sys L R kN rem
  p2 : Fin (L - 1) → ExactP2 sys L R kN rem
  hmatch : ∀ l : Fin L, ∀ k : Pool,
    sys.toBilateralSystem.stepPermMatches (batchMult L R kN rem) (mStep sys L R kN rem) k
      (fun rk => ((batchSeqState sys L R kN fam (ch l) k).1.val rk).map Prod.fst) (sc.2.1 l k)
  comp : LocalComp sys (multAt L R kN (rem + 1))
    (nodeSigAssign sys L R kN fam ch p1 p2 sc.2.1 hmatch)
    (nodeSupW sys L R kN fam ch p1 p2 sc.2.1 hmatch)
    (fun idx => let lc := (copyIdxEquiv sys L R kN rem).symm idx; sc.2.2 lc.1 lc.2)

/-- Internal node partial word on `SubtreeCoord (rem + 1)`. -/
noncomputable def internalWord {rem : ℕ} (hL : 0 < L) (fam : SubtreeFamily sys L R kN rem)
    {sc : SubtreeSched sys L R kN (rem + 1)} (A : InternalAssign sys L R kN fam sc) :
    PartialWord (SubtreeCoord sys L R kN (rem + 1))
  | Sum.inl (l, c, x) => (A.comp.1.2 (copyIdxEquiv sys L R kN rem (l, c))).1.word x
  | Sum.inr (Sum.inl ⟨k, ⟨s, (x, e)⟩⟩) =>
    embedExtra (poolWidth_le k) (nodeActVal sys L R kN fam A.ch sc.2.1 A.hmatch ⟨0, hL⟩ k (some s) x).2 e
  | Sum.inr (Sum.inr (l, r, sub)) => fam.word (A.ch l r) sub

open scoped Classical in
/-- Fintype instance for `InternalAssign` (factored out so `internalFamily` reduces instantaneously). -/
@[instance_reducible] noncomputable def internalFamily_assignFintype {rem : ℕ} (fam : SubtreeFamily sys L R kN rem)
    (sc : SubtreeSched sys L R kN (rem + 1)) : Fintype (InternalAssign sys L R kN fam sc) := by
  let B := sys.toBilateralSystem
  -- Biject `InternalAssign` with a Sigma type of finite types!
  letI := fam.assignFintype
  letI := sys.altFintype
  let Base := {t : (∀ l r, fam.Assign (sc.1 l r)) × (Fin L → ExactP1 sys L R kN rem) ×
      (Fin (L - 1) → ExactP2 sys L R kN rem) //
      ∀ l k, B.stepPermMatches (batchMult L R kN rem) (mStep sys L R kN rem) k
        (fun rk => ((batchSeqState sys L R kN fam (t.1 l) k).1.val rk).map Prod.fst) (sc.2.1 l k)}
  have hfin_comp : ∀ b : Base,
      Fintype (LocalComp sys (multAt L R kN (rem + 1))
        (nodeSigAssign sys L R kN fam b.1.1 b.1.2.1 b.1.2.2 sc.2.1 b.2)
        (nodeSupW sys L R kN fam b.1.1 b.1.2.1 b.1.2.2 sc.2.1 b.2)
        (fun idx => let lc := (copyIdxEquiv sys L R kN rem).symm idx; sc.2.2 lc.1 lc.2)) := by
    intro b
    let sigA := nodeSigAssign sys L R kN fam b.1.1 b.1.2.1 b.1.2.2 sc.2.1 b.2
    let supW := nodeSupW sys L R kN fam b.1.1 b.1.2.1 b.1.2.2 sc.2.1 b.2
    have hsig_cnt := nodeSigAssign_card sys L R kN fam b.1.1 b.1.2.1 b.1.2.2 sc.2.1 b.2
    have hsup_pos : ∀ (alt : {alt : ∀ c : Fin (nCopy sys L R kN (rem + 1)), B.Alt (sigA c) //
          ∀ σ ∈ sys.activeSigs, ∀ z : B.Alt σ,
            (Finset.univ.filter fun c => ∃ h : sigA c = σ, h ▸ alt c = z).card =
            multAt L R kN (rem + 1) * sys.C_sig σ * sys.N_alt σ z})
        (c : Fin (nCopy sys L R kN (rem + 1))), 0 < B.altSupProb (sigA c) (sys.altMC (alt.1 c)) (sys.altS (alt.1 c)) := by
      intro alt c
      have hact : sigA c ∈ sys.activeSigs := by
        by_contra hni
        have h0 := hsig_cnt (sigA c)
        rw [sys.hC_zero (sigA c) hni, mul_zero, zero_mul] at h0
        have hpos : 0 < (Finset.univ.filter fun x => sigA x = sigA c).card :=
          Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        exact absurd (hpos.trans_eq h0) (lt_irrefl 0)
      have hcnt := alt.2 (sigA c) hact (alt.1 c)
      have hpos : 0 < (Finset.univ.filter fun x => ∃ h : sigA x = sigA c, h ▸ alt.1 x = alt.1 c).card :=
        Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨rfl, rfl⟩⟩⟩
      have hmul_pos : 0 < multAt L R kN (rem + 1) * sys.C_sig (sigA c) * sys.N_alt (sigA c) (alt.1 c) := by omega
      have hN : 0 < sys.N_alt (sigA c) (alt.1 c) := Nat.pos_of_mul_pos_left hmul_pos
      have hwt : 0 < B.altExactWt (alt.1 c) :=
        lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hN) sys.hG6_pos) (sys.hN_le _ hact _)
      by_contra hle0
      have h0 : B.altSupProb (sigA c) (sys.altMC (alt.1 c)) (sys.altS (alt.1 c)) = 0 :=
        le_antisymm (not_lt.mp hle0) (B.altSupProb_nonneg _ _ _)
      unfold BilateralSystem.altExactWt at hwt
      rw [h0, mul_zero, zero_mul, zero_mul] at hwt
      exact lt_irrefl 0 hwt
    let instCC (alt : {alt : ∀ c : Fin (nCopy sys L R kN (rem + 1)), B.Alt (sigA c) //
          ∀ σ ∈ sys.activeSigs, ∀ z : B.Alt σ,
            (Finset.univ.filter fun c => ∃ h : sigA c = σ, h ▸ alt c = z).card =
            multAt L R kN (rem + 1) * sys.C_sig σ * sys.N_alt σ z})
        (c : Fin (nCopy sys L R kN (rem + 1))) :
        Fintype (B.CopyChoiceZ (sigA c) (supW c) (alt.1 c)) :=
      Fintype.ofEquiv _ (B.copyChoiceZEquiv (supW c) (alt.1 c) (hsup_pos alt c)).symm
    exact @Subtype.fintype _ _ (Classical.decPred _)
      (@Sigma.instFintype _ _
        (fun alt => @Pi.instFintype _ _ inferInstance inferInstance (instCC alt))
        (@Subtype.fintype _ _ (Classical.decPred _)
          (@Pi.instFintype _ _ inferInstance inferInstance (fun c => sys.altFintype (sigA c)))))
  letI := hfin_comp
  exact Fintype.ofEquiv (Σ b : Base, LocalComp sys (multAt L R kN (rem + 1))
        (nodeSigAssign sys L R kN fam b.1.1 b.1.2.1 b.1.2.2 sc.2.1 b.2)
        (nodeSupW sys L R kN fam b.1.1 b.1.2.1 b.1.2.2 sc.2.1 b.2)
        (fun idx => let lc := (copyIdxEquiv sys L R kN rem).symm idx; sc.2.2 lc.1 lc.2))
    { toFun := fun ⟨b, comp⟩ => ⟨b.1.1, b.1.2.1, b.1.2.2, b.2, comp⟩
      invFun := fun A => ⟨⟨(A.ch, A.p1, A.p2), A.hmatch⟩, A.comp⟩
      left_inv := fun ⟨⟨⟨_, _, _⟩, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _⟩ => rfl }

/-- Alignment theorem for `InternalAssign` (factored out so `internalFamily` reduces instantaneously). -/
lemma internalFamily_alignment {rem : ℕ} (hL : 0 < L) (fam : SubtreeFamily sys L R kN rem)
    {sc : SubtreeSched sys L R kN (rem + 1)} (A₁ A₂ : InternalAssign sys L R kN fam sc)
    (hnl : ¬ PWSeparated (internalWord sys L R kN hL fam A₁) (internalWord sys L R kN hL fam A₂))
    (hnp : ¬ ParOutSep (compParOut sys A₁.comp) (compParOut sys A₂.comp)) :
    A₁ = A₂ := by
      let B := sys.toBilateralSystem
      -- Local & parent non-separation of every main copy `(l, c)`:
      have hcopy_nl : ∀ (l : Fin L) (c : Fin (batchW sys L R kN rem)),
          ¬ PWSeparated (A₁.comp.1.2 (copyIdxEquiv sys L R kN rem (l, c))).1.word
                        (A₂.comp.1.2 (copyIdxEquiv sys L R kN rem (l, c))).1.word := by
        intro l c ⟨x, a, b, ha, hb, hna⟩
        exact hnl ⟨Sum.inl (l, c, x), a, b, ha, hb, hna⟩
      have hcopy_np : ∀ (l : Fin L) (c : Fin (batchW sys L R kN rem)),
          ¬ BilateralSystem.CopyParSeparated
              (A₁.comp.1.2 (copyIdxEquiv sys L R kN rem (l, c))).1
              (A₂.comp.1.2 (copyIdxEquiv sys L R kN rem (l, c))).1 := by
        intro l c ⟨k, ps, a₁, a₂, w₁, w₂, h1, h2, hsep⟩
        let idx := copyIdxEquiv sys L R kN rem (l, c)
        let i := BilateralSystem.slotEquiv (multAt L R kN (rem + 1) * sys.Z) (idx, ps)
        exact hnp ⟨k, i, (a₁, w₁), (a₂, w₂),
          by dsimp only [compParOut, i]; rw [Equiv.symm_apply_apply]; exact h1,
          by dsimp only [compParOut, i]; rw [Equiv.symm_apply_apply]; exact h2, hsep⟩
      -- Step 1: First supply `(slot, pol)` and pool agree for EVERY `(l, c)`, hence `A₁.p1 = A₂.p1`!
      have hfirst_agree : ∀ (l : Fin L) (c : Fin (batchW sys L R kN rem)),
          ((sys.leftSupMarks (A₁.comp.1.2 (copyIdxEquiv sys L R kN rem (l, c))).1.rL)[0]?.map fun t => (t.1, t.2.1)) =
            ((sys.leftSupMarks (A₂.comp.1.2 (copyIdxEquiv sys L R kN rem (l, c))).1.rL)[0]?.map fun t => (t.1, t.2.1)) ∧
          (A₁.p1 l).1 c = (A₂.p1 l).1 c := by
        intro l c
        let idx := copyIdxEquiv sys L R kN rem (l, c)
        have hfa := (A₁.comp.1.2 idx).1.first_sup_agree (A₂.comp.1.2 idx).1
          (A₁.comp.2 idx) (A₂.comp.2 idx) (hcopy_nl l c) (hcopy_np l c)
        refine ⟨hfa.1, ?_⟩
        have hfp1 := nodeBatchSig_firstPool sys L R kN fam A₁.ch A₁.p1 A₁.p2 sc.2.1 A₁.hmatch l c
        have hfp2 := nodeBatchSig_firstPool sys L R kN fam A₂.ch A₂.p1 A₂.p2 sc.2.1 A₂.hmatch l c
        have heq_sig1 : nodeSigAssign sys L R kN fam A₁.ch A₁.p1 A₁.p2 sc.2.1 A₁.hmatch idx =
            nodeBatchSig sys L R kN fam A₁.ch A₁.p1 A₁.p2 sc.2.1 A₁.hmatch l c := by simp [nodeSigAssign, idx]
        have heq_sig2 : nodeSigAssign sys L R kN fam A₂.ch A₂.p1 A₂.p2 sc.2.1 A₂.hmatch idx =
            nodeBatchSig sys L R kN fam A₂.ch A₂.p1 A₂.p2 sc.2.1 A₂.hmatch l c := by simp [nodeSigAssign, idx]
        have hfa2 := hfa.2
        rw [heq_sig1, heq_sig2, hfp1, hfp2] at hfa2
        exact hfa2
      have hp1_eq : A₁.p1 = A₂.p1 := by
        funext l; apply Subtype.ext; funext c; exact (hfirst_agree l c).2
      -- Step 2: Strong induction on batch `l : ℕ` (`hl : l < L`) proving:
      --   (a) if `l > 0`, `A₁.p2 ⟨l - 1, _⟩ = A₂.p2 ⟨l - 1, _⟩`
      --   (b) `∀ r : Fin R, A₁.ch ⟨l, hl⟩ r = A₂.ch ⟨l, hl⟩ r`
      --   (c) `nodeFirstTyp A₁ ⟨l, hl⟩ = nodeFirstTyp A₂ ⟨l, hl⟩`!
      have hbatch_ind : ∀ l : ℕ, ∀ hl : l < L,
          (∀ hpos : 0 < l, A₁.p2 ⟨l - 1, by omega⟩ = A₂.p2 ⟨l - 1, by omega⟩) ∧
          (∀ r : Fin R, A₁.ch ⟨l, hl⟩ r = A₂.ch ⟨l, hl⟩ r) ∧
          nodeFirstTyp sys L R kN fam A₁.ch A₁.p1 sc.2.1 A₁.hmatch ⟨l, hl⟩ =
          nodeFirstTyp sys L R kN fam A₂.ch A₂.p1 sc.2.1 A₂.hmatch ⟨l, hl⟩ := by
        intro l
        induction l using Nat.strong_induction_on with
        | ind l ihl =>
          intro hl
          let lF : Fin L := ⟨l, hl⟩
          -- (a) If `l > 0`, deduce `A₁.p2 ⟨l - 1, _⟩ = A₂.p2 ⟨l - 1, _⟩` and second slot agreement!
          have hsec_agree : ∀ (hpos : 0 < l),
              A₁.p2 ⟨l - 1, by omega⟩ = A₂.p2 ⟨l - 1, by omega⟩ ∧
              ∀ c : Fin (batchW sys L R kN rem),
                ((sys.leftSupMarks (A₁.comp.1.2 (copyIdxEquiv sys L R kN rem (⟨l - 1, by omega⟩, c))).1.rL)[1]?.map fun t => (t.1, t.2.1)) =
                ((sys.leftSupMarks (A₂.comp.1.2 (copyIdxEquiv sys L R kN rem (⟨l - 1, by omega⟩, c))).1.rL)[1]?.map fun t => (t.1, t.2.1)) := by
            intro hpos
            have hprev := (ihl (l - 1) (by omega) (by omega)).2.2
            let lp : Fin L := ⟨l - 1, by omega⟩
            have hsa : ∀ c : Fin (batchW sys L R kN rem),
                ((sys.leftSupMarks (A₁.comp.1.2 (copyIdxEquiv sys L R kN rem (lp, c))).1.rL)[1]?.map fun t => (t.1, t.2.1)) =
                  ((sys.leftSupMarks (A₂.comp.1.2 (copyIdxEquiv sys L R kN rem (lp, c))).1.rL)[1]?.map fun t => (t.1, t.2.1)) ∧
                secondSigPool (nodeBatchSig sys L R kN fam A₁.ch A₁.p1 A₁.p2 sc.2.1 A₁.hmatch lp c) =
                  secondSigPool (nodeBatchSig sys L R kN fam A₂.ch A₂.p1 A₂.p2 sc.2.1 A₂.hmatch lp c) := by
              intro c
              let idx := copyIdxEquiv sys L R kN rem (lp, c)
              have hft_eq : firstSigTyp (nodeSigAssign sys L R kN fam A₁.ch A₁.p1 A₁.p2 sc.2.1 A₁.hmatch idx) =
                  firstSigTyp (nodeSigAssign sys L R kN fam A₂.ch A₂.p1 A₂.p2 sc.2.1 A₂.hmatch idx) := by
                simp only [nodeSigAssign, idx, Equiv.symm_apply_apply, nodeBatchSig_firstTyp]
                exact congrFun hprev c
              have h2a := (A₁.comp.1.2 idx).1.second_sup_agree (A₂.comp.1.2 idx).1
                (A₁.comp.2 idx) (A₂.comp.2 idx) (hcopy_nl lp c) (hcopy_np lp c) hft_eq
              simpa [nodeSigAssign, idx] using h2a
            refine ⟨?_, fun c => (hsa c).1⟩
            funext s; apply Subtype.ext; funext j
            have hc_eq : (firstTypEquiv sys L R kN fam A₁.ch A₁.p1 sc.2.1 A₁.hmatch lp s j).1 =
                (firstTypEquiv sys L R kN fam A₂.ch A₂.p1 sc.2.1 A₂.hmatch lp s j).1 :=
              filterEquiv_congr _ _ (by funext c; rw [hprev]) j
            have h1 := nodeBatchSig_secondPool sys L R kN fam A₁.ch A₁.p1 A₁.p2 sc.2.1 A₁.hmatch lp (by dsimp [lp]; omega) s j
            have h2 := nodeBatchSig_secondPool sys L R kN fam A₂.ch A₂.p1 A₂.p2 sc.2.1 A₂.hmatch lp (by dsimp [lp]; omega) s j
            rw [← h1, ← h2, hc_eq]
            exact (hsa _).2
          -- (b) Induct on child `r : ℕ` (`hr : r < R`) inside batch `l`!
          have hch_ind : ∀ r : ℕ, ∀ hr : r < R, A₁.ch lF ⟨r, hr⟩ = A₂.ch lF ⟨r, hr⟩ := by
            intro r
            induction r using Nat.strong_induction_on with
            | ind r ihr =>
              intro hr
              let rF : Fin R := ⟨r, hr⟩
              apply fam.alignment (A₁.ch lF rF) (A₂.ch lF rF)
              · rintro ⟨sub, a, b, ha, hb, hna⟩
                exact hnl ⟨Sum.inr (Sum.inr (lF, rF, sub)), a, b, ha, hb, hna⟩
              · rintro ⟨k, i, p₁, p₂, h1, h2, hsep⟩
                -- Both children write to the EXACT SAME rank `rk` in `batchSeqState lF k`!
                have htot : R * (multAt L R kN rem * B.B_pool k) + mStep sys L R kN rem =
                    batchMult L R kN rem * B.B_pool k + mStep sys L R kN rem := by
                  unfold batchMult; ring
                let prev₁ := BilateralSystem.runSeqState (fun r' => fam.parOut (A₁.ch lF r') k)
                  (fun r' => fam.parOut_isSomeCount (A₁.ch lF r') k) r (Nat.le_of_lt hr)
                let prev₂ := BilateralSystem.runSeqState (fun r' => fam.parOut (A₂.ch lF r') k)
                  (fun r' => fam.parOut_isSomeCount (A₂.ch lF r') k) r (Nat.le_of_lt hr)
                have hprev_eq : prev₁.1 = prev₂.1 :=
                  BilateralSystem.runSeqState_congr _ _ _ _ r (Nat.le_of_lt hr) fun r' hr' => by
                    rw [ihr r'.val hr' r'.isLt]
                let rk0 : Fin (R * (multAt L R kN rem * B.B_pool k) + mStep sys L R kN rem) :=
                  prev₁.1.res (by rw [prev₁.2]; omega) i
                have hrk_eq : prev₁.1.res (by rw [prev₁.2]; omega) i =
                    prev₂.1.res (by rw [prev₂.2]; omega) i := by
                  dsimp only [BilateralSystem.SeqState.res]
                  have aux : ∀ (s₁ s₂ : BilateralSystem.SeqState (Role × Word5 (poolWidth k))
                        (R * (multAt L R kN rem * B.B_pool k) + mStep sys L R kN rem))
                      (h₁ : mStep sys L R kN rem ≤ s₁.avail.length)
                      (h₂ : mStep sys L R kN rem ≤ s₂.avail.length),
                      s₁ = s₂ → s₁.avail.get ⟨i.val, lt_of_lt_of_le i.isLt h₁⟩ =
                                s₂.avail.get ⟨i.val, lt_of_lt_of_le i.isLt h₂⟩ := by
                    rintro s _ _ _ rfl; rfl
                  exact aux prev₁.1 prev₂.1 (by rw [prev₁.2]; omega) (by rw [prev₂.2]; omega) hprev_eq
                let rk : Fin (batchMult L R kN rem * B.B_pool k + mStep sys L R kN rem) := rk0.cast htot
                have hv1 : (batchSeqState sys L R kN fam (A₁.ch lF) k).1.val rk = some p₁ := by
                  change (castSeqState htot _).val rk = some p₁
                  rw [seqState_cast_val]
                  have hc : rk.cast htot.symm = rk0 := by ext; rfl
                  rw [hc]
                  exact BilateralSystem.runSeqState_preserves_val _ _ rF i p₁ h1
                have hv2 : (batchSeqState sys L R kN fam (A₂.ch lF) k).1.val rk = some p₂ := by
                  change (castSeqState htot _).val rk = some p₂
                  rw [seqState_cast_val]
                  have hc : rk.cast htot.symm = rk0 := by ext; rfl
                  rw [hc]
                  dsimp only [rk0]
                  rw [hrk_eq]
                  exact BilateralSystem.runSeqState_preserves_val _ _ rF i p₂ h2
                -- Pull `rk` back through `sc.2.1 lF k`: MUST be an active place `Sum.inl ⟨g, x⟩`!
                cases hpre : (sc.2.1 lF k).symm rk with
                | inr sp =>
                  have hsp_none := (A₁.hmatch lF k).1 sp
                  have hpi : sc.2.1 lF k (Sum.inr sp) = rk := by rw [← hpre, Equiv.apply_symm_apply]
                  dsimp only at hsp_none
                  rw [hpi, hv1] at hsp_none
                  simp at hsp_none
                | inl gx =>
                  rcases gx with ⟨g, x⟩
                  have hpi : sc.2.1 lF k (Sum.inl ⟨g, x⟩) = rk := by rw [← hpre, Equiv.apply_symm_apply]
                  have ha1 : nodeActVal sys L R kN fam A₁.ch sc.2.1 A₁.hmatch lF k g x = p₁ := by
                    have hsp := activeVal_spec sys (batchSeqState_counts sys L R kN fam (A₁.ch lF) k).2.2
                      (sc.2.1 lF k) (A₁.hmatch lF k).1 g x
                    rw [hpi, hv1] at hsp; exact Option.some.inj hsp.symm
                  have ha2 : nodeActVal sys L R kN fam A₂.ch sc.2.1 A₂.hmatch lF k g x = p₂ := by
                    have hsp := activeVal_spec sys (batchSeqState_counts sys L R kN fam (A₂.ch lF) k).2.2
                      (sc.2.1 lF k) (A₂.hmatch lF k).1 g x
                    rw [hpi, hv2] at hsp; exact Option.some.inj hsp.symm
                  cases g with
                  | none =>
                    -- First supply mark of batch `lF`! Both use the SAME copy `c` and SAME slot 0!
                    let c := (g0Equiv sys L R kN A₁.p1 lF k x).1
                    have hc_eq : (g0Equiv sys L R kN A₁.p1 lF k x).1 = (g0Equiv sys L R kN A₂.p1 lF k x).1 :=
                      filterEquiv_congr _ _ (by rw [hp1_eq]) x
                    rcases nodeBatchSupW_zero_eq sys L R kN fam A₁.ch A₁.p1 A₁.p2 sc.2.1 A₁.hmatch lF k x with
                      ⟨h0₁, hk₁, hw₁⟩
                    rcases nodeBatchSupW_zero_eq sys L R kN fam A₂.ch A₂.p1 A₂.p2 sc.2.1 A₂.hmatch lF k x with
                      ⟨h0₂, hk₂, hw₂⟩
                    let idx := copyIdxEquiv sys L R kN rem (lF, c)
                    have hslot_eq : ((sys.leftSupMarks (A₁.comp.1.2 idx).1.rL)[0]?.map fun t => (t.1, t.2.1)) =
                        ((sys.leftSupMarks (A₂.comp.1.2 idx).1.rL)[0]?.map fun t => (t.1, t.2.1)) :=
                      (hfirst_agree lF c).1
                    have hsig1_eq : nodeSigAssign sys L R kN fam A₁.ch A₁.p1 A₁.p2 sc.2.1 A₁.hmatch idx =
                        nodeBatchSig sys L R kN fam A₁.ch A₁.p1 A₁.p2 sc.2.1 A₁.hmatch lF c := by
                      simp [nodeSigAssign, idx]
                    have hsig2_eq : nodeSigAssign sys L R kN fam A₂.ch A₂.p1 A₂.p2 sc.2.1 A₂.hmatch idx =
                        nodeBatchSig sys L R kN fam A₂.ch A₂.p1 A₂.p2 sc.2.1 A₂.hmatch lF
                          (g0Equiv sys L R kN A₂.p1 lF k x).1 := by
                      simp only [nodeSigAssign, idx, Equiv.symm_apply_apply]
                      exact congrArg (nodeBatchSig sys L R kN fam A₂.ch A₂.p1 A₂.p2 sc.2.1 A₂.hmatch lF) hc_eq
                    have hlen1 : 0 < (sys.leftSupMarks (A₁.comp.1.2 idx).1.rL).length := by
                      have h := (A₁.comp.1.2 idx).1.len_sup
                      have hle := congrArg (fun σ => (sigToList σ).length) hsig1_eq
                      rw [h, hle]; exact h0₁
                    have hlen2 : 0 < (sys.leftSupMarks (A₂.comp.1.2 idx).1.rL).length := by
                      have h := (A₂.comp.1.2 idx).1.len_sup
                      have hle := congrArg (fun σ => (sigToList σ).length) hsig2_eq
                      rw [h, hle]; exact h0₂
                    have hsl0 : ((sys.leftSupMarks (A₁.comp.1.2 idx).1.rL).get ⟨0, hlen1⟩).1 =
                                ((sys.leftSupMarks (A₂.comp.1.2 idx).1.rL).get ⟨0, hlen2⟩).1 := by
                      have hg1 : (sys.leftSupMarks (A₁.comp.1.2 idx).1.rL)[0]? =
                          some ((sys.leftSupMarks (A₁.comp.1.2 idx).1.rL).get ⟨0, hlen1⟩) := by simp [hlen1]
                      have hg2 : (sys.leftSupMarks (A₂.comp.1.2 idx).1.rL)[0]? =
                          some ((sys.leftSupMarks (A₂.comp.1.2 idx).1.rL).get ⟨0, hlen2⟩) := by simp [hlen2]
                      rw [hg1, hg2] at hslot_eq
                      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hslot_eq
                      exact hslot_eq.1
                    have h0₁' : 0 < (sigToList (nodeSigAssign sys L R kN fam A₁.ch A₁.p1 A₁.p2 sc.2.1 A₁.hmatch idx)).length := by
                      rw [hsig1_eq]; exact h0₁
                    have h0₂' : 0 < (sigToList (nodeSigAssign sys L R kN fam A₂.ch A₂.p1 A₂.p2 sc.2.1 A₂.hmatch idx)).length := by
                      rw [hsig2_eq]; exact h0₂
                    have hk₁' : ((sigToList (nodeSigAssign sys L R kN fam A₁.ch A₁.p1 A₁.p2 sc.2.1 A₁.hmatch idx)).get ⟨0, h0₁'⟩).1 = k := by
                      have aux : ∀ (a b : Sig18) (hab : a = b) (ha : 0 < (sigToList a).length) (hb : 0 < (sigToList b).length),
                          ((sigToList a).get ⟨0, ha⟩).1 = ((sigToList b).get ⟨0, hb⟩).1 := by rintro _ _ rfl _ _; rfl
                      exact (aux _ _ hsig1_eq h0₁' h0₁).trans hk₁
                    have hk₂' : ((sigToList (nodeSigAssign sys L R kN fam A₂.ch A₂.p1 A₂.p2 sc.2.1 A₂.hmatch idx)).get ⟨0, h0₂'⟩).1 = k := by
                      have aux : ∀ (a b : Sig18) (hab : a = b) (ha : 0 < (sigToList a).length) (hb : 0 < (sigToList b).length),
                          ((sigToList a).get ⟨0, ha⟩).1 = ((sigToList b).get ⟨0, hb⟩).1 := by rintro _ _ rfl _ _; rfl
                      exact (aux _ _ hsig2_eq h0₂' h0₂).trans hk₂
                    have hns := not_sep_supWord_of_slot_eq (A₁.comp.1.2 idx).1 (A₂.comp.1.2 idx).1
                      (hcopy_nl lF c) ⟨0, h0₁'⟩ ⟨0, h0₂'⟩ (hk₁'.trans hk₂'.symm) hsl0
                    apply hns
                    have hcast_eq : ∀ (kA kB : Pool) (hA : kA = k) (hB : kB = k)
                        (u : Word5 (poolWidth kA)) (v : Word5 (poolWidth kB)),
                        PWSeparated (castWord5 hA u) (castWord5 hB v) →
                        PWSeparated (castWord5 (hA.trans hB.symm) u) v := by
                      rintro _ _ rfl rfl u v h; exact h
                    apply hcast_eq _ _ hk₁' hk₂'
                    have hu1 : castWord5 hk₁' (nodeSupW sys L R kN fam A₁.ch A₁.p1 A₁.p2 sc.2.1 A₁.hmatch idx ⟨0, h0₁'⟩).1 = p₁.2 := by
                      rw [← ha1, ← hw₁]
                      have aux : ∀ (lc : Fin L × Fin (batchW sys L R kN rem)) (hlc : lc = (lF, c))
                          (ha : 0 < (sigToList (nodeBatchSig sys L R kN fam A₁.ch A₁.p1 A₁.p2 sc.2.1 A₁.hmatch lc.1 lc.2)).length)
                          (hb : 0 < (sigToList (nodeBatchSig sys L R kN fam A₁.ch A₁.p1 A₁.p2 sc.2.1 A₁.hmatch lF c)).length)
                          (hka : ((sigToList _).get ⟨0, ha⟩).1 = k) (hkb : ((sigToList _).get ⟨0, hb⟩).1 = k),
                          castWord5 hka (nodeBatchSupW sys L R kN fam A₁.ch A₁.p1 A₁.p2 sc.2.1 A₁.hmatch lc.1 lc.2 ⟨0, ha⟩).1 =
                          castWord5 hkb (nodeBatchSupW sys L R kN fam A₁.ch A₁.p1 A₁.p2 sc.2.1 A₁.hmatch lF c ⟨0, hb⟩).1 := by
                        rintro _ rfl _ _ _ _; rfl
                      exact aux ((copyIdxEquiv sys L R kN rem).symm idx) (by simp [idx]) _ _ _ _
                    have hu2 : castWord5 hk₂' (nodeSupW sys L R kN fam A₂.ch A₂.p1 A₂.p2 sc.2.1 A₂.hmatch idx ⟨0, h0₂'⟩).1 = p₂.2 := by
                      rw [← ha2, ← hw₂]
                      have aux : ∀ (lc : Fin L × Fin (batchW sys L R kN rem))
                          (hlc : lc = (lF, (g0Equiv sys L R kN A₂.p1 lF k x).1))
                          (ha : 0 < (sigToList (nodeBatchSig sys L R kN fam A₂.ch A₂.p1 A₂.p2 sc.2.1 A₂.hmatch lc.1 lc.2)).length)
                          (hb : 0 < (sigToList (nodeBatchSig sys L R kN fam A₂.ch A₂.p1 A₂.p2 sc.2.1 A₂.hmatch lF (g0Equiv sys L R kN A₂.p1 lF k x).1)).length)
                          (hka : ((sigToList _).get ⟨0, ha⟩).1 = k) (hkb : ((sigToList _).get ⟨0, hb⟩).1 = k),
                          castWord5 hka (nodeBatchSupW sys L R kN fam A₂.ch A₂.p1 A₂.p2 sc.2.1 A₂.hmatch lc.1 lc.2 ⟨0, ha⟩).1 =
                          castWord5 hkb (nodeBatchSupW sys L R kN fam A₂.ch A₂.p1 A₂.p2 sc.2.1 A₂.hmatch lF (g0Equiv sys L R kN A₂.p1 lF k x).1 ⟨0, hb⟩).1 := by
                        rintro _ rfl _ _ _ _; rfl
                      exact aux ((copyIdxEquiv sys L R kN rem).symm idx)
                        (by simp only [idx, Equiv.symm_apply_apply]; exact Prod.ext rfl hc_eq) _ _ _ _
                    rw [hu1, hu2]; exact hsep
                  | some s =>
                    by_cases hl0 : l = 0
                    · -- Batch 0: substitute extra copy `(k, s, x)`!
                      have hlf : lF = ⟨0, hL⟩ := Fin.ext hl0
                      rw [hlf] at ha1 ha2
                      have hsepE : PWSeparated
                          (embedExtra (poolWidth_le k) (nodeActVal sys L R kN fam A₁.ch sc.2.1 A₁.hmatch ⟨0, hL⟩ k (some s) x).2)
                          (embedExtra (poolWidth_le k) (nodeActVal sys L R kN fam A₂.ch sc.2.1 A₂.hmatch ⟨0, hL⟩ k (some s) x).2) := by
                        rw [ha1, ha2]; exact pwSeparated_embedExtra (poolWidth_le k) hsep
                      rcases hsepE with ⟨e, a, b, he1, he2, hna⟩
                      exact hnl ⟨Sum.inr (Sum.inl ⟨k, ⟨s, (x, e)⟩⟩), a, b, he1, he2, hna⟩
                    · -- Batch `l > 0`: second supply mark of batch `l - 1`!
                      have hpos : 0 < l := Nat.pos_of_ne_zero hl0
                      let lp : Fin L := ⟨l - 1, by omega⟩
                      let l_idx : Fin (L - 1) := ⟨l - 1, by omega⟩
                      have hlp1 : lp.val + 1 < L := by dsimp [lp]; omega
                      have hlf : (⟨lp.val + 1, hlp1⟩ : Fin L) = lF := Fin.ext (by dsimp [lp, lF]; omega)
                      have hprev := (ihl (l - 1) (by omega) (by omega)).2.2
                      have hp2_l := (hsec_agree hpos).1
                      have hslot_l := (hsec_agree hpos).2
                      let j₁ := (gsEquiv sys L R kN A₁.p2 l_idx s k x).1
                      let c₁ := (firstTypEquiv sys L R kN fam A₁.ch A₁.p1 sc.2.1 A₁.hmatch lp s j₁).1
                      have hj_eq : (gsEquiv sys L R kN A₁.p2 l_idx s k x).1 =
                          (gsEquiv sys L R kN A₂.p2 l_idx s k x).1 :=
                        filterEquiv_congr _ _ (by rw [hp2_l]) x
                      have hc_eq : c₁ = (firstTypEquiv sys L R kN fam A₂.ch A₂.p1 sc.2.1 A₂.hmatch lp s
                          (gsEquiv sys L R kN A₂.p2 l_idx s k x).1).1 := by
                        dsimp only [c₁, j₁]; rw [hj_eq]
                        exact filterEquiv_congr _ _ (by funext c; rw [hprev]) _
                      rcases nodeBatchSupW_one_eq sys L R kN fam A₁.ch A₁.p1 A₁.p2 sc.2.1 A₁.hmatch lp hlp1 s k x with
                        ⟨h1₁, hk₁, hw₁⟩
                      rcases nodeBatchSupW_one_eq sys L R kN fam A₂.ch A₂.p1 A₂.p2 sc.2.1 A₂.hmatch lp hlp1 s k x with
                        ⟨h1₂, hk₂, hw₂⟩
                      let idx := copyIdxEquiv sys L R kN rem (lp, c₁)
                      have hslot_eq := hslot_l c₁
                      have hsig1_eq : nodeSigAssign sys L R kN fam A₁.ch A₁.p1 A₁.p2 sc.2.1 A₁.hmatch idx =
                          nodeBatchSig sys L R kN fam A₁.ch A₁.p1 A₁.p2 sc.2.1 A₁.hmatch lp c₁ := by
                        simp [nodeSigAssign, idx]
                      have hsig2_eq : nodeSigAssign sys L R kN fam A₂.ch A₂.p1 A₂.p2 sc.2.1 A₂.hmatch idx =
                          nodeBatchSig sys L R kN fam A₂.ch A₂.p1 A₂.p2 sc.2.1 A₂.hmatch lp
                            (firstTypEquiv sys L R kN fam A₂.ch A₂.p1 sc.2.1 A₂.hmatch lp s
                              (gsEquiv sys L R kN A₂.p2 l_idx s k x).1).1 := by
                        simp [nodeSigAssign, idx, hc_eq]
                      have hlen1 : 1 < (sys.leftSupMarks (A₁.comp.1.2 idx).1.rL).length := by
                        have h := (A₁.comp.1.2 idx).1.len_sup
                        have hle := congrArg (fun σ => (sigToList σ).length) hsig1_eq
                        rw [h, hle]; exact h1₁
                      have hlen2 : 1 < (sys.leftSupMarks (A₂.comp.1.2 idx).1.rL).length := by
                        have h := (A₂.comp.1.2 idx).1.len_sup
                        have hle := congrArg (fun σ => (sigToList σ).length) hsig2_eq
                        rw [h, hle]; exact h1₂
                      have hsl1 : ((sys.leftSupMarks (A₁.comp.1.2 idx).1.rL).get ⟨1, hlen1⟩).1 =
                                  ((sys.leftSupMarks (A₂.comp.1.2 idx).1.rL).get ⟨1, hlen2⟩).1 := by
                        have hg1 : (sys.leftSupMarks (A₁.comp.1.2 idx).1.rL)[1]? =
                            some ((sys.leftSupMarks (A₁.comp.1.2 idx).1.rL).get ⟨1, hlen1⟩) := by simp [hlen1]
                        have hg2 : (sys.leftSupMarks (A₂.comp.1.2 idx).1.rL)[1]? =
                            some ((sys.leftSupMarks (A₂.comp.1.2 idx).1.rL).get ⟨1, hlen2⟩) := by simp [hlen2]
                        rw [hg1, hg2] at hslot_eq
                        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hslot_eq
                        exact hslot_eq.1
                      have h1₁' : 1 < (sigToList (nodeSigAssign sys L R kN fam A₁.ch A₁.p1 A₁.p2 sc.2.1 A₁.hmatch idx)).length := by
                        rw [hsig1_eq]; exact h1₁
                      have h1₂' : 1 < (sigToList (nodeSigAssign sys L R kN fam A₂.ch A₂.p1 A₂.p2 sc.2.1 A₂.hmatch idx)).length := by
                        rw [hsig2_eq]; exact h1₂
                      have hk₁' : ((sigToList (nodeSigAssign sys L R kN fam A₁.ch A₁.p1 A₁.p2 sc.2.1 A₁.hmatch idx)).get ⟨1, h1₁'⟩).1 = k := by
                        have aux : ∀ (a b : Sig18) (hab : a = b) (ha : 1 < (sigToList a).length) (hb : 1 < (sigToList b).length),
                            ((sigToList a).get ⟨1, ha⟩).1 = ((sigToList b).get ⟨1, hb⟩).1 := by rintro _ _ rfl _ _; rfl
                        exact (aux _ _ hsig1_eq h1₁' h1₁).trans hk₁
                      have hk₂' : ((sigToList (nodeSigAssign sys L R kN fam A₂.ch A₂.p1 A₂.p2 sc.2.1 A₂.hmatch idx)).get ⟨1, h1₂'⟩).1 = k := by
                        have aux : ∀ (a b : Sig18) (hab : a = b) (ha : 1 < (sigToList a).length) (hb : 1 < (sigToList b).length),
                            ((sigToList a).get ⟨1, ha⟩).1 = ((sigToList b).get ⟨1, hb⟩).1 := by rintro _ _ rfl _ _; rfl
                        exact (aux _ _ hsig2_eq h1₂' h1₂).trans hk₂
                      have hns := not_sep_supWord_of_slot_eq (A₁.comp.1.2 idx).1 (A₂.comp.1.2 idx).1
                        (hcopy_nl lp c₁) ⟨1, h1₁'⟩ ⟨1, h1₂'⟩ (hk₁'.trans hk₂'.symm) hsl1
                      apply hns
                      have hcast_eq : ∀ (kA kB : Pool) (hA : kA = k) (hB : kB = k)
                          (u : Word5 (poolWidth kA)) (v : Word5 (poolWidth kB)),
                          PWSeparated (castWord5 hA u) (castWord5 hB v) →
                          PWSeparated (castWord5 (hA.trans hB.symm) u) v := by
                        rintro _ _ rfl rfl u v h; exact h
                      apply hcast_eq _ _ hk₁' hk₂'
                      have hu1 : castWord5 hk₁' (nodeSupW sys L R kN fam A₁.ch A₁.p1 A₁.p2 sc.2.1 A₁.hmatch idx ⟨1, h1₁'⟩).1 = p₁.2 := by
                        rw [← ha1, ← hlf, ← hw₁]
                        have aux : ∀ (lc : Fin L × Fin (batchW sys L R kN rem)) (hlc : lc = (lp, c₁))
                            (ha : 1 < (sigToList (nodeBatchSig sys L R kN fam A₁.ch A₁.p1 A₁.p2 sc.2.1 A₁.hmatch lc.1 lc.2)).length)
                            (hb : 1 < (sigToList (nodeBatchSig sys L R kN fam A₁.ch A₁.p1 A₁.p2 sc.2.1 A₁.hmatch lp c₁)).length)
                            (hka : ((sigToList _).get ⟨1, ha⟩).1 = k) (hkb : ((sigToList _).get ⟨1, hb⟩).1 = k),
                            castWord5 hka (nodeBatchSupW sys L R kN fam A₁.ch A₁.p1 A₁.p2 sc.2.1 A₁.hmatch lc.1 lc.2 ⟨1, ha⟩).1 =
                            castWord5 hkb (nodeBatchSupW sys L R kN fam A₁.ch A₁.p1 A₁.p2 sc.2.1 A₁.hmatch lp c₁ ⟨1, hb⟩).1 := by
                          rintro _ rfl _ _ _ _; rfl
                        exact aux ((copyIdxEquiv sys L R kN rem).symm idx) (by simp [idx]) _ _ _ _
                      have hu2 : castWord5 hk₂' (nodeSupW sys L R kN fam A₂.ch A₂.p1 A₂.p2 sc.2.1 A₂.hmatch idx ⟨1, h1₂'⟩).1 = p₂.2 := by
                        rw [← ha2, ← hlf, ← hw₂]
                        have aux : ∀ (lc : Fin L × Fin (batchW sys L R kN rem))
                            (hlc : lc = (lp, (firstTypEquiv sys L R kN fam A₂.ch A₂.p1 sc.2.1 A₂.hmatch lp s
                              (gsEquiv sys L R kN A₂.p2 l_idx s k x).1).1))
                            (ha : 1 < (sigToList (nodeBatchSig sys L R kN fam A₂.ch A₂.p1 A₂.p2 sc.2.1 A₂.hmatch lc.1 lc.2)).length)
                            (hb : 1 < (sigToList (nodeBatchSig sys L R kN fam A₂.ch A₂.p1 A₂.p2 sc.2.1 A₂.hmatch lp
                              (firstTypEquiv sys L R kN fam A₂.ch A₂.p1 sc.2.1 A₂.hmatch lp s
                                (gsEquiv sys L R kN A₂.p2 l_idx s k x).1).1)).length)
                            (hka : ((sigToList _).get ⟨1, ha⟩).1 = k) (hkb : ((sigToList _).get ⟨1, hb⟩).1 = k),
                            castWord5 hka (nodeBatchSupW sys L R kN fam A₂.ch A₂.p1 A₂.p2 sc.2.1 A₂.hmatch lc.1 lc.2 ⟨1, ha⟩).1 =
                            castWord5 hkb (nodeBatchSupW sys L R kN fam A₂.ch A₂.p1 A₂.p2 sc.2.1 A₂.hmatch lp
                              (firstTypEquiv sys L R kN fam A₂.ch A₂.p1 sc.2.1 A₂.hmatch lp s
                                (gsEquiv sys L R kN A₂.p2 l_idx s k x).1).1 ⟨1, hb⟩).1 := by
                          rintro _ rfl _ _ _ _; rfl
                        exact aux ((copyIdxEquiv sys L R kN rem).symm idx)
                          (by simp only [idx, Equiv.symm_apply_apply]; exact Prod.ext rfl hc_eq) _ _ _ _
                      rw [hu1, hu2]; exact hsep
          have hch_l : ∀ r : Fin R, A₁.ch lF r = A₂.ch lF r := fun r => hch_ind r.val r.isLt
          have hft_l : nodeFirstTyp sys L R kN fam A₁.ch A₁.p1 sc.2.1 A₁.hmatch lF =
              nodeFirstTyp sys L R kN fam A₂.ch A₂.p1 sc.2.1 A₂.hmatch lF := by
            have hch_fun : A₁.ch lF = A₂.ch lF := funext hch_l
            have hp1_l : A₁.p1 lF = A₂.p1 lF := congrFun hp1_eq lF
            funext c
            have aux : ∀ (ch₁ ch₂ : ∀ r : Fin R, fam.Assign (sc.1 lF r))
                (q₁ q₂ : ExactP1 sys L R kN rem)
                (hm₁ : ∀ k, B.stepPermMatches (batchMult L R kN rem) (mStep sys L R kN rem) k
                  (fun rk => ((batchSeqState sys L R kN fam ch₁ k).1.val rk).map Prod.fst) (sc.2.1 lF k))
                (hm₂ : ∀ k, B.stepPermMatches (batchMult L R kN rem) (mStep sys L R kN rem) k
                  (fun rk => ((batchSeqState sys L R kN fam ch₂ k).1.val rk).map Prod.fst) (sc.2.1 lF k)),
                ch₁ = ch₂ → q₁ = q₂ →
                Option.map (fun x : Σ k : Pool, Role × Word5 (poolWidth k) => (x.1, x.2.1))
                  (match h : q₁.1 c with | none => none | some k => some ⟨k, activeVal sys (batchSeqState_counts sys L R kN fam ch₁ k).2.2 (sc.2.1 lF k) (hm₁ k).1 none ((filterEquiv (fun x => q₁.1 x = some k) (q₁.2 (some k))).symm ⟨c, h⟩)⟩) =
                Option.map (fun x : Σ k : Pool, Role × Word5 (poolWidth k) => (x.1, x.2.1))
                  (match h : q₂.1 c with | none => none | some k => some ⟨k, activeVal sys (batchSeqState_counts sys L R kN fam ch₂ k).2.2 (sc.2.1 lF k) (hm₂ k).1 none ((filterEquiv (fun x => q₂.1 x = some k) (q₂.2 (some k))).symm ⟨c, h⟩)⟩) := by
              rintro ch _ q _ hm₁ hm₂ rfl rfl; rfl
            unfold nodeFirstTyp nodeFirstData nodeActVal g0Equiv
            exact aux (A₁.ch lF) (A₂.ch lF) (A₁.p1 lF) (A₂.p1 lF) (A₁.hmatch lF) (A₂.hmatch lF) hch_fun hp1_l
          exact ⟨fun hpos => (hsec_agree hpos).1, hch_l, hft_l⟩
      -- Step 3: Now `ch`, `p1`, `p2` are ALL EQUAL! Destructure `A₁, A₂` and finish with `eq_of_sup_eq`!
      have hch_eq : A₁.ch = A₂.ch := funext fun l => funext fun r => (hbatch_ind l.val l.isLt).2.1 r
      have hp2_eq : A₁.p2 = A₂.p2 := funext fun l => (hbatch_ind (l.val + 1) (by omega)).1 (by omega)
      rcases A₁ with ⟨ch₁, p1₁, p2₁, hm₁, comp₁⟩
      rcases A₂ with ⟨ch₂, p1₂, p2₂, hm₂, comp₂⟩
      dsimp only at hp1_eq hch_eq hp2_eq hcopy_nl hcopy_np
      subst hp1_eq; subst hch_eq; subst hp2_eq
      congr 1
      have hcc : ∀ idx : Fin (nCopy sys L R kN (rem + 1)), (comp₁.1.2 idx).1 = (comp₂.1.2 idx).1 := by
        intro idx
        let lc := (copyIdxEquiv sys L R kN rem).symm idx
        have hidx : copyIdxEquiv sys L R kN rem lc = idx := Equiv.apply_symm_apply _ idx
        have hnl' := hcopy_nl lc.1 lc.2
        have hnp' := hcopy_np lc.1 lc.2
        rw [hidx] at hnl' hnp'
        exact BilateralSystem.CopyChoice.eq_of_sup_eq _ _ (comp₁.2 idx) (comp₂.2 idx) hnl' hnp'
      apply Subtype.ext
      have halt : comp₁.1.1 = comp₂.1.1 := by
        apply Subtype.ext; funext idx
        rw [← (comp₁.1.2 idx).2, ← (comp₂.1.2 idx).2, hcc idx]
      refine Sigma.ext halt ?_
      rcases comp₁ with ⟨⟨alt₁, cc₁⟩, hcm₁⟩
      rcases comp₂ with ⟨⟨alt₂, cc₂⟩, hcm₂⟩
      dsimp only at halt hcc
      subst halt
      apply heq_of_eq; funext idx
      exact Subtype.ext (hcc idx)

/-- Construct the height-`rem + 1` internal subtree family from height `rem`! -/
@[reducible] noncomputable def internalFamily {rem : ℕ} (hL : 0 < L) (_hR : 0 < R) (_hkN : 0 < kN)
    (fam : SubtreeFamily sys L R kN rem) : SubtreeFamily sys L R kN (rem + 1) :=
  { Assign := fun sc => InternalAssign sys L R kN fam sc
    assignFintype := fun sc => internalFamily_assignFintype sys L R kN fam sc
    word := fun A => internalWord sys L R kN hL fam A
    parOut := fun A => compParOut sys A.comp
    parOut_roleCount := fun A k a =>
      compParOut_roleCount sys (nodeSigAssign_card sys L R kN fam A.ch A.p1 A.p2 _ A.hmatch) A.comp k a
    parOut_isSomeCount := fun A k =>
      compParOut_isSome_count sys (nodeSigAssign_card sys L R kN fam A.ch A.p1 A.p2 _ A.hmatch) A.comp k
    parOut_hasRole := fun {_} A {_ _ _ _} h => compParOut_hasRole sys A.comp h
    alignment := fun A₁ A₂ hnl hnp => internalFamily_alignment sys L R kN hL fam A₁ A₂ hnl hnp }

open scoped Classical in
/-- Split a sum over `SubtreeSched (rem + 1)` cleanly without `Fintype` instance `whnf`. -/
lemma sum_subtreeSched_succ {rem : ℕ} (f : SubtreeSched sys L R kN (rem + 1) → ℝ) :
    ∑ sc : SubtreeSched sys L R kN (rem + 1), f sc =
    ∑ cS : Fin L → Fin R → SubtreeSched sys L R kN rem,
    ∑ pS : Fin L → ∀ k : Pool, sys.toBilateralSystem.StepPerm (batchMult L R kN rem) (mStep sys L R kN rem) k,
    ∑ nS : Fin L → Fin (batchW sys L R kN rem) → sys.toBilateralSystem.SingleCopySched,
      f (cS, pS, nS) := by
  have heq : (∑ sc : SubtreeSched sys L R kN (rem + 1), f sc) =
      ∑ sc : (Fin L → Fin R → SubtreeSched sys L R kN rem) ×
             (Fin L → ∀ k : Pool, sys.toBilateralSystem.StepPerm (batchMult L R kN rem) (mStep sys L R kN rem) k) ×
             (Fin L → Fin (batchW sys L R kN rem) → sys.toBilateralSystem.SingleCopySched), f sc :=
    Fintype.sum_equiv (Equiv.refl _) _ _ fun _ => rfl
  rw [heq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _

/-- Step 1 of `expected_weight_internal`: exact `specCount` bound for any `InternalAssign`. -/
lemma internal_spec_le {rem : ℕ} (hL : 0 < L) (hR : 0 < R) (hkN : 0 < kN)
    (fam : SubtreeFamily sys L R kN rem)
    (sc : SubtreeSched sys L R kN (rem + 1)) (A : InternalAssign sys L R kN fam sc) :
    specCount (internalWord sys L R kN hL fam A) +
      parOutSpec sys L R kN (internalFamily sys L R kN hL hR hkN fam) (sc := sc) A ≤
    (∑ idx : Fin (nCopy sys L R kN (rem + 1)), (A.comp.1.2 idx).1.ownAndParSpec) +
    45 * batchW sys L R kN rem +
    ∑ l : Fin L, ∑ r : Fin R, (specCount (fam.word (A.ch l r)) + parOutSpec sys L R kN fam (A.ch l r)) := by
  let n := nCopy sys L R kN (rem + 1)
  let W := batchW sys L R kN rem
  let B := sys.toBilateralSystem
  -- Decompose `specCount (internalWord A)` across the 3 `Sum` summands of `SubtreeCoord (rem + 1)`!
  have hword_sum : specCount (internalWord sys L R kN hL fam A) =
      (∑ idx : Fin n, specCount (A.comp.1.2 idx).1.word) +
      (∑ k : Pool, ∑ s : Typ, ∑ x : Fin (batchMult L R kN rem * B.psPool s (some k)),
        specCount (nodeActVal sys L R kN fam A.ch sc.2.1 A.hmatch ⟨0, hL⟩ k (some s) x).2) +
      (∑ l : Fin L, ∑ r : Fin R, specCount (fam.word (A.ch l r))) := by
    unfold specCount
    rw [Finset.card_filter]
    change (∑ p : (Fin L × Fin W × CopyCoord) ⊕
        ((Σ k : Pool, Σ s : Typ, Fin (batchMult L R kN rem * B.psPool s (some k)) × ExtraCoord) ⊕
         (Fin L × Fin R × SubtreeCoord sys L R kN rem)),
        if (internalWord sys L R kN hL fam A p).isSome then 1 else 0) = _
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · -- Main copies
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hclean : (∑ l : Fin L, ∑ c : Fin W, ∑ x : CopyCoord,
          if (internalWord sys L R kN hL fam A (Sum.inl (l, c, x))).isSome then 1 else 0) =
          ∑ l : Fin L, ∑ c : Fin W, ∑ x : CopyCoord,
            if ((A.comp.1.2 (copyIdxEquiv sys L R kN rem (l, c))).1.word x).isSome then 1 else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => rfl
      have hre : (∑ l : Fin L, ∑ c : Fin W, ∑ x : CopyCoord,
          if ((A.comp.1.2 (copyIdxEquiv sys L R kN rem (l, c))).1.word x).isSome then 1 else 0) =
          ∑ idx : Fin n, ∑ x : CopyCoord,
            if ((A.comp.1.2 idx).1.word x).isSome then 1 else 0 := by
        have h1 := Fintype.sum_equiv (copyIdxEquiv sys L R kN rem)
          (fun lc => ∑ x : CopyCoord,
            if ((A.comp.1.2 (copyIdxEquiv sys L R kN rem lc)).1.word x).isSome then 1 else 0)
          (fun idx => ∑ x : CopyCoord,
            if ((A.comp.1.2 idx).1.word x).isSome then 1 else 0)
          (fun _ => rfl)
        rw [Fintype.sum_prod_type] at h1
        exact h1
      refine hclean.trans (hre.trans ?_)
      refine Finset.sum_congr rfl fun idx _ => by rw [← Finset.card_filter]
    · -- Substitutes
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.card_filter]
      exact specCount_embedExtra (poolWidth_le k) _
    · -- Child subtrees
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => by rw [← Finset.card_filter]; rfl
  have hpar_sum : parOutSpec sys L R kN (internalFamily sys L R kN hL hR hkN fam) (sc := sc) A =
      ∑ idx : Fin n, (A.comp.1.2 idx).1.parSpec :=
    compParOut_spec_sum sys A.comp
  have hcopy_tot : (∑ idx : Fin n, specCount (A.comp.1.2 idx).1.word) +
      (∑ idx : Fin n, (A.comp.1.2 idx).1.parSpec) =
      (∑ idx : Fin n, (A.comp.1.2 idx).1.ownAndParSpec) +
      (∑ l : Fin L, ∑ c : Fin W,
        ∑ i : Fin (sigToList (nodeBatchSig sys L R kN fam A.ch A.p1 A.p2 sc.2.1 A.hmatch l c)).length,
          specCount (nodeBatchSupW sys L R kN fam A.ch A.p1 A.p2 sc.2.1 A.hmatch l c i).1) := by
    rw [← Finset.sum_add_distrib]
    simp_rw [BilateralSystem.CopyChoice.specCount_add_par, Finset.sum_add_distrib]
    refine congrArg ((∑ idx : Fin n, (A.comp.1.2 idx).1.ownAndParSpec) + ·) ?_
    have hre := Fintype.sum_equiv (copyIdxEquiv sys L R kN rem)
      (fun lc : Fin L × Fin W =>
        ∑ i : Fin (sigToList (nodeBatchSig sys L R kN fam A.ch A.p1 A.p2 sc.2.1 A.hmatch lc.1 lc.2)).length,
          specCount (nodeBatchSupW sys L R kN fam A.ch A.p1 A.p2 sc.2.1 A.hmatch lc.1 lc.2 i).1)
      (fun idx : Fin n =>
        ∑ i : Fin (sigToList (nodeSigAssign sys L R kN fam A.ch A.p1 A.p2 sc.2.1 A.hmatch idx)).length,
          specCount (nodeSupW sys L R kN fam A.ch A.p1 A.p2 sc.2.1 A.hmatch idx i).1)
      (fun lc => by
        have aux : ∀ p q : Fin L × Fin W, p = q →
            (∑ i : Fin (sigToList (nodeBatchSig sys L R kN fam A.ch A.p1 A.p2 sc.2.1 A.hmatch p.1 p.2)).length,
              specCount (nodeBatchSupW sys L R kN fam A.ch A.p1 A.p2 sc.2.1 A.hmatch p.1 p.2 i).1) =
            ∑ i : Fin (sigToList (nodeBatchSig sys L R kN fam A.ch A.p1 A.p2 sc.2.1 A.hmatch q.1 q.2)).length,
              specCount (nodeBatchSupW sys L R kN fam A.ch A.p1 A.p2 sc.2.1 A.hmatch q.1 q.2 i).1 := by
          rintro _ _ rfl; rfl
        exact aux lc ((copyIdxEquiv sys L R kN rem).symm (copyIdxEquiv sys L R kN rem lc))
          (Equiv.symm_apply_apply _ lc).symm)
    rw [Fintype.sum_prod_type] at hre
    exact hre.symm
  have htel := node_supply_plus_subst_spec_le sys L R kN fam A.ch A.p1 A.p2 sc.2.1 A.hmatch hL
  have hch_split : (∑ l : Fin L, ∑ r : Fin R, (specCount (fam.word (A.ch l r)) + parOutSpec sys L R kN fam (A.ch l r))) =
      (∑ l : Fin L, ∑ r : Fin R, specCount (fam.word (A.ch l r))) +
      (∑ l : Fin L, ∑ r : Fin R, parOutSpec sys L R kN fam (A.ch l r)) := by
    simp_rw [Finset.sum_add_distrib]
  dsimp only [n, B, W] at hword_sum hpar_sum hcopy_tot ⊢
  rw [hword_sum, hpar_sum, hch_split]
  omega

/-- Step 2 of `expected_weight_internal`: lower bound the inner sum over `(nS, comp)`. -/
lemma internal_inner_nS_ge {rem : ℕ} (hL : 0 < L) (hR : 0 < R) (hkN : 0 < kN)
    (fam : SubtreeFamily sys L R kN rem)
    (cS : Fin L → Fin R → SubtreeSched sys L R kN rem)
    (pS : Fin L → ∀ k : Pool, sys.toBilateralSystem.StepPerm (batchMult L R kN rem) (mStep sys L R kN rem) k)
    (ch : ∀ l r, fam.Assign (cS l r)) (p1 : Fin L → ExactP1 sys L R kN rem)
    (p2 : Fin (L - 1) → ExactP2 sys L R kN rem)
    (hmatch : ∀ l k, sys.toBilateralSystem.stepPermMatches (batchMult L R kN rem) (mStep sys L R kN rem) k
      (fun rk => ((batchSeqState sys L R kN fam (ch l) k).1.val rk).map Prod.fst) (pS l k))
    (hfin : ∀ nS : Fin L → Fin (batchW sys L R kN rem) → sys.toBilateralSystem.SingleCopySched,
      Fintype (LocalComp sys (multAt L R kN (rem + 1))
        (nodeSigAssign sys L R kN fam ch p1 p2 pS hmatch)
        (nodeSupW sys L R kN fam ch p1 p2 pS hmatch)
        (fun idx => let lc := (copyIdxEquiv sys L R kN rem).symm idx; nS lc.1 lc.2))) :
    ((nCopy sys L R kN (rem + 1) + 1 : ℝ) ^ sys.toBilateralSystem.totalAlts) *
      (∑ nS : Fin L → Fin (batchW sys L R kN rem) → sys.toBilateralSystem.SingleCopySched,
        (∏ l : Fin L, ∏ c : Fin (batchW sys L R kN rem), sys.toBilateralSystem.singleCopyProb (nS l c)) *
        ((@Finset.univ _ (hfin nS)).sum fun comp =>
          let A : InternalAssign sys L R kN fam (cS, pS, nS) := ⟨ch, p1, p2, hmatch, comp⟩
          (sys.t⁻¹) ^ (specCount (internalWord sys L R kN hL fam A) +
            parOutSpec sys L R kN (internalFamily sys L R kN hL hR hkN fam) (sc := (cS, pS, nS)) A))) ≥
    (sys.t⁻¹) ^ (45 * batchW sys L R kN rem) *
    (∏ l : Fin L, ∏ r : Fin R,
      (sys.t⁻¹) ^ (specCount (fam.word (ch l r)) + parOutSpec sys L R kN fam (ch l r))) *
    ((∏ σ ∈ sys.activeSigs, ((sys.toBilateralSystem.sigV σ : ℝ) / sys.G6) ^
        (multAt L R kN (rem + 1) * sys.C_sig σ * sys.toBilateralSystem.sigV σ)) /
     (∏ s : Typ, (sys.x s) ^ (multAt L R kN (rem + 1) * sys.B s))) := by
  let n := nCopy sys L R kN (rem + 1)
  let W := batchW sys L R kN rem
  let B := sys.toBilateralSystem
  let A_loc : ℝ :=
    (∏ σ ∈ sys.activeSigs, ((B.sigV σ : ℝ) / sys.G6) ^ (multAt L R kN (rem + 1) * sys.C_sig σ * B.sigV σ)) /
    (∏ s : Typ, (sys.x s) ^ (multAt L R kN (rem + 1) * sys.B s))
  let childWt : ℝ :=
    ∏ l : Fin L, ∏ r : Fin R,
      (sys.t⁻¹) ^ (specCount (fam.word (ch l r)) + parOutSpec sys L R kN fam (ch l r))
  have hm_node : 0 < multAt L R kN (rem + 1) := multAt_pos L R kN hL hR hkN (rem + 1)
  have ht_pos : 0 < sys.t := lt_of_lt_of_le zero_lt_one sys.ht
  have hterm_ge : ∀ (nS : Fin L → Fin W → B.SingleCopySched)
      (comp : LocalComp sys (multAt L R kN (rem + 1))
        (nodeSigAssign sys L R kN fam ch p1 p2 pS hmatch)
        (nodeSupW sys L R kN fam ch p1 p2 pS hmatch)
        (fun idx => let lc := (copyIdxEquiv sys L R kN rem).symm idx; nS lc.1 lc.2)),
      (sys.t⁻¹) ^ (45 * W) * childWt *
        (∏ idx : Fin n, (sys.t⁻¹) ^ (comp.1.2 idx).1.ownAndParSpec) ≤
      let A : InternalAssign sys L R kN fam (cS, pS, nS) := ⟨ch, p1, p2, hmatch, comp⟩
      (sys.t⁻¹) ^ (specCount (internalWord sys L R kN hL fam A) +
        parOutSpec sys L R kN (internalFamily sys L R kN hL hR hkN fam) (sc := (cS, pS, nS)) A) := by
    intro nS comp
    dsimp only
    have hcw : childWt =
        (sys.t⁻¹) ^ (∑ l : Fin L, ∑ r : Fin R,
          (specCount (fam.word (ch l r)) + parOutSpec sys L R kN fam (ch l r))) := by
      dsimp only [childWt]
      simp_rw [Finset.prod_pow_eq_pow_sum]
    rw [hcw, Finset.prod_pow_eq_pow_sum, ← pow_add, ← pow_add]
    have hexp : 45 * W + (∑ l : Fin L, ∑ r : Fin R,
          (specCount (fam.word (ch l r)) + parOutSpec sys L R kN fam (ch l r))) +
        (∑ idx : Fin n, (comp.1.2 idx).1.ownAndParSpec) =
        (∑ idx : Fin n, (comp.1.2 idx).1.ownAndParSpec) + 45 * W +
        (∑ l : Fin L, ∑ r : Fin R,
          (specCount (fam.word (ch l r)) + parOutSpec sys L R kN fam (ch l r))) := by omega
    rw [hexp]
    exact pow_le_pow_of_le_one (inv_nonneg.mpr ht_pos.le) (inv_le_one_of_one_le₀ sys.ht)
      (internal_spec_le sys L R kN hL hR hkN fam (cS, pS, nS) ⟨ch, p1, p2, hmatch, comp⟩)
  let eSched : (Fin n → B.SingleCopySched) ≃ (Fin L → Fin W → B.SingleCopySched) :=
    { toFun := fun f l c => f (copyIdxEquiv sys L R kN rem (l, c))
      invFun := fun g idx => let lc := (copyIdxEquiv sys L R kN rem).symm idx; g lc.1 lc.2
      left_inv := fun f => by funext idx; simp
      right_inv := fun g => by funext l c; simp }
  let hfin_f (f : Fin n → B.SingleCopySched) :
      Fintype (LocalComp sys (multAt L R kN (rem + 1))
        (nodeSigAssign sys L R kN fam ch p1 p2 pS hmatch)
        (nodeSupW sys L R kN fam ch p1 p2 pS hmatch) f) := by
    have heq : (fun idx : Fin n => let lc := (copyIdxEquiv sys L R kN rem).symm idx; eSched f lc.1 lc.2) = f := by
      funext idx; simp [eSched]
    exact heq ▸ hfin (eSched f)
  have hnlc := node_local_completion_bound sys hm_node
    (nodeSigAssign sys L R kN fam ch p1 p2 pS hmatch)
    (nodeSigAssign_card sys L R kN fam ch p1 p2 pS hmatch)
    (nodeSupW sys L R kN fam ch p1 p2 pS hmatch) hfin_f
  have hx_pos : 0 < ∏ s : Typ, (sys.x s) ^ (multAt L R kN (rem + 1) * sys.B s) :=
    Finset.prod_pos fun s _ => pow_pos (sys.hx_pos s) _
  have hre_nS :
      (∑ f : Fin n → B.SingleCopySched,
        (∏ idx : Fin n, B.singleCopyProb (f idx)) *
        ((@Finset.univ _ (hfin_f f)).sum fun comp =>
          ∏ idx : Fin n, (sys.t⁻¹) ^ (comp.1.2 idx).1.ownAndParSpec)) =
      (∑ nS : Fin L → Fin W → B.SingleCopySched,
        (∏ l : Fin L, ∏ c : Fin W, B.singleCopyProb (nS l c)) *
        ((@Finset.univ _ (hfin nS)).sum fun comp =>
          ∏ idx : Fin n, (sys.t⁻¹) ^ (comp.1.2 idx).1.ownAndParSpec)) := by
    refine Fintype.sum_equiv eSched _ _ fun f => ?_
    refine congrArg₂ (· * ·) ?_ ?_
    · have h1 := Fintype.prod_equiv (copyIdxEquiv sys L R kN rem)
        (fun lc => B.singleCopyProb (eSched f lc.1 lc.2))
        (fun idx => B.singleCopyProb (f idx))
        (fun _ => rfl)
      rw [Fintype.prod_prod_type] at h1
      exact h1.symm
    · have heq : (fun idx : Fin n => let lc := (copyIdxEquiv sys L R kN rem).symm idx; eSched f lc.1 lc.2) = f := by
        funext idx; simp [eSched]
      have aux : ∀ (g₁ g₂ : Fin n → B.SingleCopySched) (hg : g₁ = g₂)
          (inst₁ : Fintype (LocalComp sys (multAt L R kN (rem + 1))
            (nodeSigAssign sys L R kN fam ch p1 p2 pS hmatch)
            (nodeSupW sys L R kN fam ch p1 p2 pS hmatch) g₁))
          (inst₂ : Fintype (LocalComp sys (multAt L R kN (rem + 1))
            (nodeSigAssign sys L R kN fam ch p1 p2 pS hmatch)
            (nodeSupW sys L R kN fam ch p1 p2 pS hmatch) g₂)),
          ((@Finset.univ _ inst₁).sum fun comp =>
            ∏ idx : Fin n, (sys.t⁻¹) ^ (comp.1.2 idx).1.ownAndParSpec) =
          ((@Finset.univ _ inst₂).sum fun comp =>
            ∏ idx : Fin n, (sys.t⁻¹) ^ (comp.1.2 idx).1.ownAndParSpec) := by
        rintro g _ rfl inst₁ inst₂
        cases Subsingleton.elim inst₁ inst₂; rfl
      exact (aux _ _ heq (hfin (eSched f)) (hfin_f f)).symm
  have hA_le : A_loc ≤ ((n + 1 : ℝ) ^ B.totalAlts) *
      (∑ nS : Fin L → Fin W → B.SingleCopySched,
        (∏ l : Fin L, ∏ c : Fin W, B.singleCopyProb (nS l c)) *
        ((@Finset.univ _ (hfin nS)).sum fun comp =>
          ∏ idx : Fin n, (sys.t⁻¹) ^ (comp.1.2 idx).1.ownAndParSpec)) := by
    rw [← hre_nS]; dsimp only [A_loc]; rw [div_le_iff₀ hx_pos]; linarith
  have hfactor_nn : 0 ≤ (sys.t⁻¹) ^ (45 * W) * childWt :=
    mul_nonneg (pow_nonneg (inv_nonneg.mpr ht_pos.le) _)
      (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => pow_nonneg (inv_nonneg.mpr ht_pos.le) _)
  change (sys.t⁻¹) ^ (45 * W) * childWt * A_loc ≤ _
  calc (sys.t⁻¹) ^ (45 * W) * childWt * A_loc
      ≤ (sys.t⁻¹) ^ (45 * W) * childWt *
          (((n + 1 : ℝ) ^ B.totalAlts) *
            (∑ nS : Fin L → Fin W → B.SingleCopySched,
              (∏ l : Fin L, ∏ c : Fin W, B.singleCopyProb (nS l c)) *
              ((@Finset.univ _ (hfin nS)).sum fun comp =>
                ∏ idx : Fin n, (sys.t⁻¹) ^ (comp.1.2 idx).1.ownAndParSpec))) :=
        mul_le_mul_of_nonneg_left hA_le hfactor_nn
    _ = ((n + 1 : ℝ) ^ B.totalAlts) *
          (∑ nS : Fin L → Fin W → B.SingleCopySched,
            (∏ l : Fin L, ∏ c : Fin W, B.singleCopyProb (nS l c)) *
            ((@Finset.univ _ (hfin nS)).sum fun comp =>
              (sys.t⁻¹) ^ (45 * W) * childWt *
                ∏ idx : Fin n, (sys.t⁻¹) ^ (comp.1.2 idx).1.ownAndParSpec)) := by
        rw [mul_left_comm, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun nS _ => ?_
        rw [mul_left_comm, Finset.mul_sum]
    _ ≤ ((n + 1 : ℝ) ^ B.totalAlts) *
          (∑ nS : Fin L → Fin W → B.SingleCopySched,
            (∏ l : Fin L, ∏ c : Fin W, B.singleCopyProb (nS l c)) *
            ((@Finset.univ _ (hfin nS)).sum fun comp =>
              let A : InternalAssign sys L R kN fam (cS, pS, nS) := ⟨ch, p1, p2, hmatch, comp⟩
              (sys.t⁻¹) ^ (specCount (internalWord sys L R kN hL fam A) +
                parOutSpec sys L R kN (internalFamily sys L R kN hL hR hkN fam) (sc := (cS, pS, nS)) A))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine Finset.sum_le_sum fun nS _ => ?_
        apply mul_le_mul_of_nonneg_left _
          (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => B.singleCopyProb_nonneg _)
        exact Finset.sum_le_sum fun comp _ => hterm_ge nS comp

open scoped Classical in
/-- **Master Internal Node Expected Weight Recursion (`rem → rem + 1`)**:
    `((n + 1)^J * ((W + 1)^|activeSigs| * spareCost)^L * (19 * t^45)^W) * E(rem + 1) ≥ E(rem)^(L * R) * ρ^n`! -/
theorem expected_weight_internal {rem : ℕ} (hL : 0 < L) (hR : 0 < R) (hkN : 0 < kN)
    (fam : SubtreeFamily sys L R kN rem) :
    let n := nCopy sys L R kN (rem + 1)
    let W := batchW sys L R kN rem
    let spareCost : ℝ :=
      ∏ k : Pool, (Real.exp 1 * (1 + (batchMult L R kN rem * sys.toBilateralSystem.B_pool k : ℝ) /
        (mStep sys L R kN rem : ℝ))) ^ (mStep sys L R kN rem)
    ((n + 1 : ℝ) ^ sys.toBilateralSystem.totalAlts) *
    (((W + 1 : ℝ) ^ sys.activeSigs.card) * spareCost) ^ L *
    ((37 : ℝ) * sys.t ^ 45) ^ W *
      subtreeExpectedWt sys L R kN (internalFamily sys L R kN hL hR hkN fam) ≥
    (subtreeExpectedWt sys L R kN fam) ^ (F L R) * sys.ρ ^ n := by
  intro n W spareCost
  let B := sys.toBilateralSystem
  have hm_batch : 0 < batchMult L R kN rem := batchMult_pos L R kN hL hR hkN rem
  have hm_step : 0 < mStep sys L R kN rem := mStep_pos sys L R kN hL hR hkN rem
  have ht_pos : 0 < sys.t := lt_of_lt_of_le zero_lt_one sys.ht
  let A_loc : ℝ :=
    (∏ σ ∈ sys.activeSigs, ((B.sigV σ : ℝ) / sys.G6) ^ (multAt L R kN (rem + 1) * sys.C_sig σ * B.sigV σ)) /
    (∏ s : Typ, (sys.x s) ^ (multAt L R kN (rem + 1) * sys.B s))
  let stepRatio : ℝ :=
    ∏ k : Pool,
      (∏ g : Option Typ, (Nat.choose (batchMult L R kN rem * B.grpSize k g) (batchMult L R kN rem * B.grpP k g) : ℝ)) /
      ((Nat.choose (batchMult L R kN rem * B.B_pool k + mStep sys L R kN rem) (mStep sys L R kN rem) : ℝ) *
       (Nat.choose (batchMult L R kN rem * B.B_pool k) (batchMult L R kN rem * sys.B (k, false)) : ℝ))
  let childWt (cS : Fin L → Fin R → SubtreeSched sys L R kN rem)
      (ch : ∀ l r, fam.Assign (cS l r)) : ℝ :=
    ∏ l : Fin L, ∏ r : Fin R,
      (sys.t⁻¹) ^ (specCount (fam.word (ch l r)) + parOutSpec sys L R kN fam (ch l r))
  -- Step 3: Now sum over `(cS, pS, ch, p1, p2)`!
  --         Notice `p1, p2` are completely free (contribute `|ExactP1|^L * |ExactP2|^(L-1)`),
  --         `pS` matches `ch` with exact probability `stepRatio^L` (`step_matching_prob`!),
  --         and `(cS, ch)` sums to `E(rem)^(L * R)`!
  have hE_ge :
      ((n + 1 : ℝ) ^ B.totalAlts) * subtreeExpectedWt sys L R kN (internalFamily sys L R kN hL hR hkN fam) ≥
      (sys.t⁻¹) ^ (45 * W) * A_loc *
      ((Fintype.card (ExactP1 sys L R kN rem) : ℝ) ^ L) *
      ((Fintype.card (ExactP2 sys L R kN rem) : ℝ) ^ (L - 1)) *
      (stepRatio ^ L) * (subtreeExpectedWt sys L R kN fam) ^ (F L R) := by
    have := fam.assignFintype
    -- Rewrite `subtreeExpectedWt (internalFamily ...)` by splitting `sc = (cS, pS, nS)` and `A = (ch, p1, p2, hmatch, comp)`:
    have hsplit_E :
        ((n + 1 : ℝ) ^ B.totalAlts) * subtreeExpectedWt sys L R kN (internalFamily sys L R kN hL hR hkN fam) ≥
        ∑ cS : Fin L → Fin R → SubtreeSched sys L R kN rem,
          (∏ l : Fin L, ∏ r : Fin R, schedProb sys L R kN (cS l r)) *
          ∑ ch : (∀ l r, fam.Assign (cS l r)),
            ∑ pS : (Fin L → ∀ k : Pool, B.StepPerm (batchMult L R kN rem) (mStep sys L R kN rem) k),
              (∏ _l : Fin L, ∏ k : Pool,
                (Fintype.card (B.StepPerm (batchMult L R kN rem) (mStep sys L R kN rem) k) : ℝ)⁻¹) *
              if ∀ l k, B.stepPermMatches (batchMult L R kN rem) (mStep sys L R kN rem) k
                (fun rk => ((batchSeqState sys L R kN fam (ch l) k).1.val rk).map Prod.fst) (pS l k)
              then (Fintype.card (ExactP1 sys L R kN rem) : ℝ) ^ L *
                   (Fintype.card (ExactP2 sys L R kN rem) : ℝ) ^ (L - 1) *
                   ((sys.t⁻¹) ^ (45 * W) * childWt cS ch * A_loc)
              else 0 := by
      unfold subtreeExpectedWt
      rw [sum_subtreeSched_succ sys L R kN, Finset.mul_sum]
      refine Finset.sum_le_sum fun cS _ => ?_
      change ((n + 1 : ℝ) ^ B.totalAlts) *
        ∑ pS : Fin L → ∀ k : Pool, B.StepPerm (batchMult L R kN rem) (mStep sys L R kN rem) k,
        ∑ nS : Fin L → Fin W → B.SingleCopySched,
          ((∏ l : Fin L, ∏ r : Fin R, schedProb sys L R kN (cS l r)) *
           (∏ _l : Fin L, ∏ k : Pool,
             (Fintype.card (B.StepPerm (batchMult L R kN rem) (mStep sys L R kN rem) k) : ℝ)⁻¹) *
           (∏ l : Fin L, ∏ c : Fin W, B.singleCopyProb (nS l c))) *
          ((@Finset.univ _ ((internalFamily sys L R kN hL hR hkN fam).assignFintype (cS, pS, nS))).sum fun A =>
            (sys.t⁻¹) ^ (specCount (internalWord sys L R kN hL fam A) +
              parOutSpec sys L R kN (internalFamily sys L R kN hL hR hkN fam) (sc := (cS, pS, nS)) A)) ≥ _
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _
        (Finset.prod_nonneg fun l _ => Finset.prod_nonneg fun r _ => schedProb_nonneg sys L R kN (cS l r))
      conv_lhs => rw [Finset.sum_comm]
      rw [mul_left_comm ((n + 1 : ℝ) ^ B.totalAlts)]
      apply mul_le_mul_of_nonneg_left _
        (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun pS _ => ?_
      -- Inside fixed `(cS, pS)`, expand `A` into `ch × p1 × p2 × comp` (filtered by `hmatch`) and swap `∑ nS` inward!
      let MatchType (ch : ∀ l r, fam.Assign (cS l r)) :=
        ∀ l k, B.stepPermMatches (batchMult L R kN rem) (mStep sys L R kN rem) k
          (fun rk => ((batchSeqState sys L R kN fam (ch l) k).1.val rk).map Prod.fst) (pS l k)
      have hcomp_fin : ∀ (nS : Fin L → Fin W → B.SingleCopySched)
          (ch : ∀ l r, fam.Assign (cS l r)) (hm : MatchType ch)
          (p1 : Fin L → ExactP1 sys L R kN rem) (p2 : Fin (L - 1) → ExactP2 sys L R kN rem),
          Fintype (LocalComp sys (multAt L R kN (rem + 1))
            (nodeSigAssign sys L R kN fam ch p1 p2 pS hm)
            (nodeSupW sys L R kN fam ch p1 p2 pS hm)
            (fun idx => let lc := (copyIdxEquiv sys L R kN rem).symm idx; nS lc.1 lc.2)) := by
        intro nS ch hm p1 p2
        letI := (internalFamily sys L R kN hL hR hkN fam).assignFintype (cS, pS, nS)
        exact Fintype.ofInjective
          (fun comp => (⟨ch, p1, p2, hm, comp⟩ : InternalAssign sys L R kN fam (cS, pS, nS)))
          (fun c₁ c₂ h => by cases h; rfl)
      have hdecomp_nS : ∀ (nS : Fin L → Fin W → B.SingleCopySched),
          ((@Finset.univ _ ((internalFamily sys L R kN hL hR hkN fam).assignFintype (cS, pS, nS))).sum fun A =>
            (sys.t⁻¹) ^ (specCount (internalWord sys L R kN hL fam A) +
              parOutSpec sys L R kN (internalFamily sys L R kN hL hR hkN fam) (sc := (cS, pS, nS)) A)) =
          ∑ ch : (∀ l r, fam.Assign (cS l r)),
            if hm : MatchType ch then
              ∑ p1 : Fin L → ExactP1 sys L R kN rem,
              ∑ p2 : Fin (L - 1) → ExactP2 sys L R kN rem,
                ((@Finset.univ _ (hcomp_fin nS ch hm p1 p2)).sum fun comp =>
                  let A : InternalAssign sys L R kN fam (cS, pS, nS) := ⟨ch, p1, p2, hm, comp⟩
                  (sys.t⁻¹) ^ (specCount (internalWord sys L R kN hL fam A) +
                    parOutSpec sys L R kN (internalFamily sys L R kN hL hR hkN fam) (sc := (cS, pS, nS)) A))
            else 0 := by
        intro nS
        let instComp : ∀ (ch : {ch : (∀ l r, fam.Assign (cS l r)) // MatchType ch})
            (p1 : Fin L → ExactP1 sys L R kN rem) (p2 : Fin (L - 1) → ExactP2 sys L R kN rem),
            Fintype (LocalComp sys (multAt L R kN (rem + 1))
              (nodeSigAssign sys L R kN fam ch.1 p1 p2 pS ch.2)
              (nodeSupW sys L R kN fam ch.1 p1 p2 pS ch.2)
              (fun idx => let lc := (copyIdxEquiv sys L R kN rem).symm idx; nS lc.1 lc.2)) :=
          fun ch p1 p2 => hcomp_fin nS ch.1 ch.2 p1 p2
        let instSub : Fintype {ch : (∀ l r, fam.Assign (cS l r)) // MatchType ch} :=
          @Subtype.fintype _ _ (Classical.decPred _) inferInstance
        let instS : Fintype (Σ ch : {ch : (∀ l r, fam.Assign (cS l r)) // MatchType ch},
            Σ p1 : Fin L → ExactP1 sys L R kN rem,
            Σ p2 : Fin (L - 1) → ExactP2 sys L R kN rem,
              LocalComp sys (multAt L R kN (rem + 1))
                (nodeSigAssign sys L R kN fam ch.1 p1 p2 pS ch.2)
                (nodeSupW sys L R kN fam ch.1 p1 p2 pS ch.2)
                (fun idx => let lc := (copyIdxEquiv sys L R kN rem).symm idx; nS lc.1 lc.2)) :=
          @Sigma.instFintype _ _ (fun ch =>
            @Sigma.instFintype _ _ (fun p1 =>
              @Sigma.instFintype _ _ (fun p2 => instComp ch p1 p2) inferInstance)
              inferInstance) instSub
        have heq_s : ((@Finset.univ _ ((internalFamily sys L R kN hL hR hkN fam).assignFintype (cS, pS, nS))).sum fun A =>
            (sys.t⁻¹) ^ (specCount (internalWord sys L R kN hL fam A) +
              parOutSpec sys L R kN (internalFamily sys L R kN hL hR hkN fam) (sc := (cS, pS, nS)) A)) =
            (@Finset.univ _ instS).sum (fun x =>
              let A : InternalAssign sys L R kN fam (cS, pS, nS) := ⟨x.1.1, x.2.1, x.2.2.1, x.1.2, x.2.2.2⟩
              (sys.t⁻¹) ^ (specCount (internalWord sys L R kN hL fam A) +
                parOutSpec sys L R kN (internalFamily sys L R kN hL hR hkN fam) (sc := (cS, pS, nS)) A)) := by
          exact @Fintype.sum_equiv _ _ ℝ ((internalFamily sys L R kN hL hR hkN fam).assignFintype (cS, pS, nS)) instS inferInstance
            { toFun := fun A => ⟨⟨A.ch, A.hmatch⟩, A.p1, A.p2, A.comp⟩
              invFun := fun x => ⟨x.1.1, x.2.1, x.2.2.1, x.1.2, x.2.2.2⟩
              left_inv := fun ⟨_, _, _, _, _⟩ => rfl
              right_inv := fun ⟨⟨_, _⟩, _, _, _⟩ => rfl } _ _ fun _ => rfl
        rw [heq_s]
        have hsub_sum :
            (@Finset.univ _ instSub).sum (fun ch =>
              ∑ p1 : Fin L → ExactP1 sys L R kN rem,
              ∑ p2 : Fin (L - 1) → ExactP2 sys L R kN rem,
                ((@Finset.univ _ (instComp ch p1 p2)).sum fun comp =>
                  let A : InternalAssign sys L R kN fam (cS, pS, nS) := ⟨ch.1, p1, p2, ch.2, comp⟩
                  (sys.t⁻¹) ^ (specCount (internalWord sys L R kN hL fam A) +
                    parOutSpec sys L R kN (internalFamily sys L R kN hL hR hkN fam) (sc := (cS, pS, nS)) A))) =
            ∑ ch : (∀ l r, fam.Assign (cS l r)),
              if hm : MatchType ch then
                ∑ p1 : Fin L → ExactP1 sys L R kN rem,
                ∑ p2 : Fin (L - 1) → ExactP2 sys L R kN rem,
                  ((@Finset.univ _ (hcomp_fin nS ch hm p1 p2)).sum fun comp =>
                    let A : InternalAssign sys L R kN fam (cS, pS, nS) := ⟨ch, p1, p2, hm, comp⟩
                    (sys.t⁻¹) ^ (specCount (internalWord sys L R kN hL fam A) +
                      parOutSpec sys L R kN (internalFamily sys L R kN hL hR hkN fam) (sc := (cS, pS, nS)) A))
              else 0 := by
          let fSub (ch : {ch : (∀ l r, fam.Assign (cS l r)) // MatchType ch}) : ℝ :=
            ∑ p1 : Fin L → ExactP1 sys L R kN rem,
            ∑ p2 : Fin (L - 1) → ExactP2 sys L R kN rem,
              ((@Finset.univ _ (instComp ch p1 p2)).sum fun comp =>
                let A : InternalAssign sys L R kN fam (cS, pS, nS) := ⟨ch.1, p1, p2, ch.2, comp⟩
                (sys.t⁻¹) ^ (specCount (internalWord sys L R kN hL fam A) +
                  parOutSpec sys L R kN (internalFamily sys L R kN hL hR hkN fam) (sc := (cS, pS, nS)) A))
          have h1 := @Fintype.sum_equiv _ _ ℝ instSub (Finset.univ.filter MatchType).fintypeCoeSort inferInstance
            (Equiv.subtypeEquivRight fun ch => by simp)
            fSub (fun x => fSub ⟨x.1, (Finset.mem_filter.mp x.2).2⟩) (fun _ => rfl)
          refine h1.trans ?_
          have h2 : (∑ x : {ch // ch ∈ Finset.univ.filter MatchType}, fSub ⟨x.1, (Finset.mem_filter.mp x.2).2⟩) =
              ∑ x : {ch // ch ∈ Finset.univ.filter MatchType},
                if hm : MatchType x.1 then fSub ⟨x.1, hm⟩ else 0 :=
            Finset.sum_congr rfl fun x _ => by simp only [(Finset.mem_filter.mp x.2).2, dite_true]
          refine h2.trans ?_
          rw [Finset.sum_coe_sort (Finset.univ.filter MatchType)
            (fun ch => if hm : MatchType ch then fSub ⟨ch, hm⟩ else 0), Finset.sum_filter]
          refine Finset.sum_congr rfl fun ch _ => ?_
          by_cases hm : MatchType ch
          · change (if MatchType ch then _ else 0) = _
            simp only [hm, ite_true, dite_true, fSub, instComp]
          · change (if MatchType ch then _ else 0) = _
            simp only [hm, ite_false, dite_false]
        let instF1 (ch : {ch : (∀ l r, fam.Assign (cS l r)) // MatchType ch}) :=
          @Sigma.instFintype _ _ (fun p1 =>
            @Sigma.instFintype _ _ (fun p2 => instComp ch p1 p2) inferInstance) inferInstance
        let instF2 (ch : {ch : (∀ l r, fam.Assign (cS l r)) // MatchType ch})
            (p1 : Fin L → ExactP1 sys L R kN rem) :=
          @Sigma.instFintype _ _ (fun p2 => instComp ch p1 p2) inferInstance
        refine (Eq.trans (@Fintype.sum_sigma _ _ _ instSub instF1 _ _) ?_).trans hsub_sum
        refine Finset.sum_congr rfl fun ch _ => ?_
        refine Eq.trans (@Fintype.sum_sigma _ _ _ inferInstance (instF2 ch) _ _) ?_
        refine Finset.sum_congr rfl fun p1 _ => ?_
        exact @Fintype.sum_sigma _ _ _ inferInstance (fun p2 => instComp ch p1 p2) _ _
      -- Swap `∑ nS` inside `∑ ch, ∑ p1, ∑ p2` and apply `hinner_nS`!
      have hswap :
          ((n + 1 : ℝ) ^ B.totalAlts) *
          (∑ nS : Fin L → Fin W → B.SingleCopySched,
            (∏ l : Fin L, ∏ c : Fin W, B.singleCopyProb (nS l c)) *
            ((@Finset.univ _ ((internalFamily sys L R kN hL hR hkN fam).assignFintype (cS, pS, nS))).sum fun A =>
              (sys.t⁻¹) ^ (specCount (internalWord sys L R kN hL fam A) +
                parOutSpec sys L R kN (internalFamily sys L R kN hL hR hkN fam) (sc := (cS, pS, nS)) A))) =
          ∑ ch : (∀ l r, fam.Assign (cS l r)),
            if hm : MatchType ch then
              ∑ p1 : Fin L → ExactP1 sys L R kN rem,
              ∑ p2 : Fin (L - 1) → ExactP2 sys L R kN rem,
                ((n + 1 : ℝ) ^ B.totalAlts) *
                (∑ nS : Fin L → Fin W → B.SingleCopySched,
                  (∏ l : Fin L, ∏ c : Fin W, B.singleCopyProb (nS l c)) *
                  ((@Finset.univ _ (hcomp_fin nS ch hm p1 p2)).sum fun comp =>
                    let A : InternalAssign sys L R kN fam (cS, pS, nS) := ⟨ch, p1, p2, hm, comp⟩
                    (sys.t⁻¹) ^ (specCount (internalWord sys L R kN hL fam A) +
                      parOutSpec sys L R kN (internalFamily sys L R kN hL hR hkN fam) (sc := (cS, pS, nS)) A)))
            else 0 := by
        simp_rw [hdecomp_nS, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ch _ => ?_
        by_cases hm : MatchType ch
        · simp only [hm, dite_true, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p1 _ => ?_
          rw [Finset.sum_comm]
        · simp only [hm, dite_false, mul_zero, Finset.sum_const_zero]
      rw [hswap]
      refine Finset.sum_le_sum fun ch _ => ?_
      by_cases hm : MatchType ch
      · change (if MatchType ch then _ else 0) ≤ _
        simp only [hm, dite_true, ite_true]
        have hsum_ge :
            (∑ _p1 : Fin L → ExactP1 sys L R kN rem,
             ∑ _p2 : Fin (L - 1) → ExactP2 sys L R kN rem,
               ((sys.t⁻¹) ^ (45 * W) * childWt cS ch * A_loc)) ≤
            ∑ p1 : Fin L → ExactP1 sys L R kN rem,
            ∑ p2 : Fin (L - 1) → ExactP2 sys L R kN rem,
              ((n + 1 : ℝ) ^ B.totalAlts) *
              (∑ nS : Fin L → Fin W → B.SingleCopySched,
                (∏ l : Fin L, ∏ c : Fin W, B.singleCopyProb (nS l c)) *
                ((@Finset.univ _ (hcomp_fin nS ch hm p1 p2)).sum fun comp =>
                  let A : InternalAssign sys L R kN fam (cS, pS, nS) := ⟨ch, p1, p2, hm, comp⟩
                  (sys.t⁻¹) ^ (specCount (internalWord sys L R kN hL fam A) +
                    parOutSpec sys L R kN (internalFamily sys L R kN hL hR hkN fam) (sc := (cS, pS, nS)) A))) :=
          Finset.sum_le_sum fun p1 _ => Finset.sum_le_sum fun p2 _ =>
            internal_inner_nS_ge sys L R kN hL hR hkN fam cS pS ch p1 p2 hm (fun nS => hcomp_fin nS ch hm p1 p2)
        refine le_trans (le_of_eq ?_) hsum_ge
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
          Fintype.card_fin, Nat.cast_pow]
        ring
      · change (if MatchType ch then _ else 0) ≤ _
        simp only [hm, dite_false, ite_false, le_refl]
    -- Now evaluate the `∑ pS` matching probability = `stepRatio ^ L` via `step_matching_prob`,
    -- and factor `∑ cS, ∑ ch, childWt cS ch = E(rem) ^ (L * R)`!
    refine le_trans (le_of_eq ?_) hsplit_E
    -- For each `(cS, ch)`, evaluate `∑ pS`:
    have hpS_eval : ∀ (cS : Fin L → Fin R → SubtreeSched sys L R kN rem)
        (ch : ∀ l r, fam.Assign (cS l r)),
        (∑ pS : (Fin L → ∀ k : Pool, B.StepPerm (batchMult L R kN rem) (mStep sys L R kN rem) k),
          (∏ _l : Fin L, ∏ k : Pool,
            (Fintype.card (B.StepPerm (batchMult L R kN rem) (mStep sys L R kN rem) k) : ℝ)⁻¹) *
          if ∀ l k, B.stepPermMatches (batchMult L R kN rem) (mStep sys L R kN rem) k
            (fun rk => ((batchSeqState sys L R kN fam (ch l) k).1.val rk).map Prod.fst) (pS l k)
          then (Fintype.card (ExactP1 sys L R kN rem) : ℝ) ^ L *
               (Fintype.card (ExactP2 sys L R kN rem) : ℝ) ^ (L - 1) *
               ((sys.t⁻¹) ^ (45 * W) * childWt cS ch * A_loc)
          else 0) =
        stepRatio ^ L *
        ((Fintype.card (ExactP1 sys L R kN rem) : ℝ) ^ L *
         (Fintype.card (ExactP2 sys L R kN rem) : ℝ) ^ (L - 1) *
         ((sys.t⁻¹) ^ (45 * W) * childWt cS ch * A_loc)) := by
      intro cS ch
      have hpull : ∀ pS : (Fin L → ∀ k : Pool, B.StepPerm (batchMult L R kN rem) (mStep sys L R kN rem) k),
          (∏ _l : Fin L, ∏ k : Pool,
            (Fintype.card (B.StepPerm (batchMult L R kN rem) (mStep sys L R kN rem) k) : ℝ)⁻¹) *
          (if ∀ l k, B.stepPermMatches (batchMult L R kN rem) (mStep sys L R kN rem) k
            (fun rk => ((batchSeqState sys L R kN fam (ch l) k).1.val rk).map Prod.fst) (pS l k)
          then (Fintype.card (ExactP1 sys L R kN rem) : ℝ) ^ L *
               (Fintype.card (ExactP2 sys L R kN rem) : ℝ) ^ (L - 1) *
               ((sys.t⁻¹) ^ (45 * W) * childWt cS ch * A_loc)
          else 0) =
          (∏ l : Fin L, ∏ k : Pool,
            if B.stepPermMatches (batchMult L R kN rem) (mStep sys L R kN rem) k
              (fun rk => ((batchSeqState sys L R kN fam (ch l) k).1.val rk).map Prod.fst) (pS l k)
            then (Fintype.card (B.StepPerm (batchMult L R kN rem) (mStep sys L R kN rem) k) : ℝ)⁻¹
            else 0) *
          ((Fintype.card (ExactP1 sys L R kN rem) : ℝ) ^ L *
           (Fintype.card (ExactP2 sys L R kN rem) : ℝ) ^ (L - 1) *
           ((sys.t⁻¹) ^ (45 * W) * childWt cS ch * A_loc)) := by
        intro pS
        by_cases hall : ∀ l k, B.stepPermMatches (batchMult L R kN rem) (mStep sys L R kN rem) k
            (fun rk => ((batchSeqState sys L R kN fam (ch l) k).1.val rk).map Prod.fst) (pS l k)
        · have h1 : (∏ l : Fin L, ∏ k : Pool,
              if B.stepPermMatches (batchMult L R kN rem) (mStep sys L R kN rem) k
                (fun rk => ((batchSeqState sys L R kN fam (ch l) k).1.val rk).map Prod.fst) (pS l k)
              then (Fintype.card (B.StepPerm (batchMult L R kN rem) (mStep sys L R kN rem) k) : ℝ)⁻¹
              else 0) =
              ∏ _l : Fin L, ∏ k : Pool,
                (Fintype.card (B.StepPerm (batchMult L R kN rem) (mStep sys L R kN rem) k) : ℝ)⁻¹ :=
            Finset.prod_congr rfl fun l _ => Finset.prod_congr rfl fun k _ => by
              have hlk := hall l k; split_ifs; rfl
          rw [h1]; split_ifs; rfl
        · have h0 : (∏ l : Fin L, ∏ k : Pool,
              if B.stepPermMatches (batchMult L R kN rem) (mStep sys L R kN rem) k
                (fun rk => ((batchSeqState sys L R kN fam (ch l) k).1.val rk).map Prod.fst) (pS l k)
              then (Fintype.card (B.StepPerm (batchMult L R kN rem) (mStep sys L R kN rem) k) : ℝ)⁻¹
              else 0) = 0 := by
            push Not at hall; rcases hall with ⟨l₀, k₀, hno⟩
            exact Finset.prod_eq_zero (Finset.mem_univ l₀)
              (Finset.prod_eq_zero (Finset.mem_univ k₀) (by split_ifs; rfl))
          rw [h0, zero_mul]; split_ifs; exact mul_zero _
      simp_rw [hpull, ← Finset.sum_mul]
      congr 1
      have hps_L := (Fintype.prod_sum (fun (l : Fin L) (pSl : ∀ k : Pool, B.StepPerm (batchMult L R kN rem) (mStep sys L R kN rem) k) =>
        ∏ k : Pool,
          if B.stepPermMatches (batchMult L R kN rem) (mStep sys L R kN rem) k
            (fun rk => ((batchSeqState sys L R kN fam (ch l) k).1.val rk).map Prod.fst) (pSl k)
          then (Fintype.card (B.StepPerm (batchMult L R kN rem) (mStep sys L R kN rem) k) : ℝ)⁻¹
          else 0)).symm
      rw [hps_L]
      have hbatch_p : ∀ l : Fin L,
          (∑ pSl : (∀ k : Pool, B.StepPerm (batchMult L R kN rem) (mStep sys L R kN rem) k),
            ∏ k : Pool,
              if B.stepPermMatches (batchMult L R kN rem) (mStep sys L R kN rem) k
                (fun rk => ((batchSeqState sys L R kN fam (ch l) k).1.val rk).map Prod.fst) (pSl k)
              then (Fintype.card (B.StepPerm (batchMult L R kN rem) (mStep sys L R kN rem) k) : ℝ)⁻¹
              else 0) = stepRatio := by
        intro l
        have hps_k := (Fintype.prod_sum (fun (k : Pool) (p : B.StepPerm (batchMult L R kN rem) (mStep sys L R kN rem) k) =>
          if B.stepPermMatches (batchMult L R kN rem) (mStep sys L R kN rem) k
            (fun rk => ((batchSeqState sys L R kN fam (ch l) k).1.val rk).map Prod.fst) p
          then (Fintype.card (B.StepPerm (batchMult L R kN rem) (mStep sys L R kN rem) k) : ℝ)⁻¹
          else 0)).symm
        rw [hps_k]
        refine Finset.prod_congr rfl fun k _ => ?_
        have hcnt := batchSeqState_counts sys L R kN fam (ch l) k
        have hN_map : (Finset.univ.filter fun rk =>
            ((batchSeqState sys L R kN fam (ch l) k).1.val rk).map Prod.fst = none).card =
            mStep sys L R kN rem :=
          (congrArg Finset.card (by ext rk; cases (batchSeqState sys L R kN fam (ch l) k).1.val rk <;> simp)).trans hcnt.2.2
        have hprob := B.step_matching_prob (batchMult L R kN rem) (mStep sys L R kN rem) k
          (fun rk => ((batchSeqState sys L R kN fam (ch l) k).1.val rk).map Prod.fst)
          hcnt.1 hcnt.2.1 hN_map
        rw [← hprob, div_eq_mul_inv, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype]
        exact congrArg₂ (fun m₁ m₂ : ℕ => (m₁ : ℝ) * (m₂ : ℝ)⁻¹)
          (congrArg (@Fintype.card _) (Subsingleton.elim _ _))
          (congrArg (@Fintype.card _) (Subsingleton.elim _ _))
      simp_rw [hbatch_p]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp_rw [hpS_eval]
    -- Factor out constants and recognize `∑ cS, ∑ ch, schedProb * childWt = E(rem)^(L * R)`!
    have hch_factor :
        (∑ cS : Fin L → Fin R → SubtreeSched sys L R kN rem,
          (∏ l : Fin L, ∏ r : Fin R, schedProb sys L R kN (cS l r)) *
          ∑ ch : (∀ l r, fam.Assign (cS l r)), childWt cS ch) =
        (subtreeExpectedWt sys L R kN fam) ^ (F L R) := by
      have hinner_ch : ∀ cS : Fin L → Fin R → SubtreeSched sys L R kN rem,
          (∑ ch : (∀ l r, fam.Assign (cS l r)), childWt cS ch) =
          ∏ l : Fin L, ∏ r : Fin R,
            ∑ A : fam.Assign (cS l r),
              (sys.t⁻¹) ^ (specCount (fam.word A) + parOutSpec sys L R kN fam A) := by
        intro cS
        dsimp only [childWt]
        have h1 := (Fintype.prod_sum (fun (l : Fin L) (chl : ∀ r : Fin R, fam.Assign (cS l r)) =>
          ∏ r : Fin R, (sys.t⁻¹) ^ (specCount (fam.word (chl r)) + parOutSpec sys L R kN fam (chl r)))).symm
        rw [h1]
        refine Finset.prod_congr rfl fun l _ => ?_
        exact (Fintype.prod_sum (fun (r : Fin R) (A : fam.Assign (cS l r)) =>
          (sys.t⁻¹) ^ (specCount (fam.word A) + parOutSpec sys L R kN fam A))).symm
      simp_rw [hinner_ch, ← Finset.prod_mul_distrib]
      have h2 := (Fintype.prod_sum (fun (_ : Fin L) (cSl : Fin R → SubtreeSched sys L R kN rem) =>
        ∏ r : Fin R, schedProb sys L R kN (cSl r) *
          ∑ A : fam.Assign (cSl r),
            (sys.t⁻¹) ^ (specCount (fam.word A) + parOutSpec sys L R kN fam A))).symm
      rw [h2]
      have hrow : ∀ l : Fin L,
          (∑ cSl : Fin R → SubtreeSched sys L R kN rem,
            ∏ r : Fin R, schedProb sys L R kN (cSl r) *
              ∑ A : fam.Assign (cSl r),
                (sys.t⁻¹) ^ (specCount (fam.word A) + parOutSpec sys L R kN fam A)) =
          (subtreeExpectedWt sys L R kN fam) ^ R := by
        intro l
        have h3 := (Fintype.prod_sum (fun (_ : Fin R) (sc : SubtreeSched sys L R kN rem) =>
          schedProb sys L R kN sc *
            ∑ A : fam.Assign sc,
              (sys.t⁻¹) ^ (specCount (fam.word A) + parOutSpec sys L R kN fam A))).symm
        rw [h3, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        unfold subtreeExpectedWt
        exact congrArg (· ^ R) (Finset.sum_congr rfl fun sc _ =>
          congrArg _ (Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun _ _ => rfl))
      rw [Finset.prod_congr rfl fun l _ => hrow l]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm R L]
    have hpulled :
        (∑ cS : Fin L → Fin R → SubtreeSched sys L R kN rem,
          (∏ l : Fin L, ∏ r : Fin R, schedProb sys L R kN (cS l r)) *
          ∑ ch : (∀ l r, fam.Assign (cS l r)),
            stepRatio ^ L *
            ((Fintype.card (ExactP1 sys L R kN rem) : ℝ) ^ L *
             (Fintype.card (ExactP2 sys L R kN rem) : ℝ) ^ (L - 1) *
             ((sys.t⁻¹) ^ (45 * W) * childWt cS ch * A_loc))) =
        ((sys.t⁻¹) ^ (45 * W) * A_loc *
          ((Fintype.card (ExactP1 sys L R kN rem) : ℝ) ^ L) *
          ((Fintype.card (ExactP2 sys L R kN rem) : ℝ) ^ (L - 1)) *
          (stepRatio ^ L)) *
        (∑ cS : Fin L → Fin R → SubtreeSched sys L R kN rem,
          (∏ l : Fin L, ∏ r : Fin R, schedProb sys L R kN (cS l r)) *
          ∑ ch : (∀ l r, fam.Assign (cS l r)), childWt cS ch) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun cS _ => ?_
      rw [mul_left_comm _ (∏ l : Fin L, ∏ r : Fin R, schedProb sys L R kN (cS l r))]
      congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ch _ => by ring
    rw [hpulled, hch_factor]
  -- Step 4: Combine `hE_ge` with `batch_step_weight_bound` and `node_AB_ge_rho_pow`!
  have hbs := B.batch_step_weight_bound hm_batch hm_step
  have hAB := node_AB_ge_rho_pow sys (multAt L R kN (rem + 1))
  have hB_pow : (B.batchB_pow (batchMult L R kN rem)) ^ L = B.batchB_pow (multAt L R kN (rem + 1)) := by
    unfold BilateralSystem.batchB_pow
    rw [mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
    congr 1
    · refine Finset.prod_congr rfl fun σ _ => ?_
      rw [← pow_mul]; congr 1
      calc batchMult L R kN rem * B.Nsig σ * L
          = L * batchMult L R kN rem * B.Nsig σ := by ring
        _ = multAt L R kN (rem + 1) * B.Nsig σ := by rw [L_mul_batchMult]
    · refine Finset.prod_congr rfl fun s _ => ?_
      rw [← pow_mul]; congr 1
      calc batchMult L R kN rem * sys.B s * L
          = L * batchMult L R kN rem * sys.B s := by ring
        _ = multAt L R kN (rem + 1) * sys.B s := by rw [L_mul_batchMult]
  have hP1 := card_exactP1 sys L R kN rem
  have hP2 := card_exactP2 sys L R kN rem
  have hL_split : L = (L - 1) + 1 := by omega
  have hbatch_prod :
      (((W + 1 : ℝ) ^ sys.activeSigs.card) * spareCost) ^ L * ((37 : ℝ) ^ W) *
      (((Fintype.card (ExactP1 sys L R kN rem) : ℝ) ^ L) *
       ((Fintype.card (ExactP2 sys L R kN rem) : ℝ) ^ (L - 1)) *
       (stepRatio ^ L)) ≥ B.batchB_pow (multAt L R kN (rem + 1)) := by
    rw [← hB_pow]
    have hb1 : B.batchB_pow (batchMult L R kN rem) ≤
        ((W + 1 : ℝ) ^ sys.activeSigs.card) * spareCost *
          ((Fintype.card (ExactP1 sys L R kN rem) : ℝ) *
           (Fintype.card (ExactP2 sys L R kN rem) : ℝ) * stepRatio) := by
      dsimp only [B, W, spareCost, stepRatio]
      rw [hP1, hP2, Nat.cast_prod]; exact hbs.1
    have hb0 : B.batchB_pow (batchMult L R kN rem) ≤
        ((W + 1 : ℝ) ^ sys.activeSigs.card) * spareCost * ((37 : ℝ) ^ W) *
          ((Fintype.card (ExactP1 sys L R kN rem) : ℝ) * stepRatio) := by
      dsimp only [B, W, spareCost, stepRatio]
      rw [hP1]; exact hbs.2
    have hB_nn : 0 ≤ B.batchB_pow (batchMult L R kN rem) := by
      unfold BilateralSystem.batchB_pow
      exact mul_nonneg
        (Finset.prod_nonneg fun _ _ => pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)
        (Finset.prod_nonneg fun _ _ => pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)
    have hpow_l1 : (B.batchB_pow (batchMult L R kN rem)) ^ (L - 1) ≤
        (((W + 1 : ℝ) ^ sys.activeSigs.card) * spareCost *
          ((Fintype.card (ExactP1 sys L R kN rem) : ℝ) *
           (Fintype.card (ExactP2 sys L R kN rem) : ℝ) * stepRatio)) ^ (L - 1) :=
      pow_le_pow_left₀ hB_nn hb1 (L - 1)
    have hmul_L := mul_le_mul hpow_l1 hb0 hB_nn
      (pow_nonneg (le_trans hB_nn hb1) (L - 1))
    have hp : ∀ x : ℝ, x ^ (L - 1) * x = x ^ L := fun x => by rw [← pow_succ, ← hL_split]
    rw [hp (B.batchB_pow (batchMult L R kN rem))] at hmul_L
    refine le_trans hmul_L (le_of_eq ?_)
    rw [← hp (((W + 1 : ℝ) ^ sys.activeSigs.card) * spareCost),
        ← hp (Fintype.card (ExactP1 sys L R kN rem) : ℝ),
        ← hp stepRatio]
    simp only [mul_pow]
    ring
  have hE_nn : 0 ≤ (subtreeExpectedWt sys L R kN fam) ^ (F L R) :=
    pow_nonneg (Finset.sum_nonneg fun sc _ =>
      mul_nonneg (schedProb_nonneg sys L R kN sc)
        (Finset.sum_nonneg fun _ _ => pow_nonneg (inv_nonneg.mpr ht_pos.le) _)) _
  have hA_nn : 0 ≤ A_loc :=
    div_nonneg (Finset.prod_nonneg fun _ _ => pow_nonneg (div_nonneg (Nat.cast_nonneg _) sys.hG6_pos.le) _)
      (Finset.prod_nonneg fun s _ => pow_nonneg (sys.hx_pos s).le _)
  have ht45_cancel : (sys.t ^ 45) ^ W * (sys.t⁻¹) ^ (45 * W) = 1 := by
    rw [← pow_mul, ← mul_pow, mul_inv_cancel₀ ht_pos.ne', one_pow]
  have hmult_pref : 0 ≤ (((W + 1 : ℝ) ^ sys.activeSigs.card) * spareCost) ^ L *
      ((37 : ℝ) * sys.t ^ 45) ^ W := by
    apply mul_nonneg (pow_nonneg (mul_nonneg (by positivity) _) _) (pow_nonneg (by positivity) _)
    exact Finset.prod_nonneg fun _ _ => pow_nonneg (by positivity) _
  calc (subtreeExpectedWt sys L R kN fam) ^ (F L R) * sys.ρ ^ n
      ≤ (subtreeExpectedWt sys L R kN fam) ^ (F L R) *
          (A_loc * B.batchB_pow (multAt L R kN (rem + 1))) :=
        mul_le_mul_of_nonneg_left hAB hE_nn
    _ ≤ (subtreeExpectedWt sys L R kN fam) ^ (F L R) *
          (A_loc * ((((W + 1 : ℝ) ^ sys.activeSigs.card) * spareCost) ^ L * ((37 : ℝ) ^ W) *
            (((Fintype.card (ExactP1 sys L R kN rem) : ℝ) ^ L) *
             ((Fintype.card (ExactP2 sys L R kN rem) : ℝ) ^ (L - 1)) *
             (stepRatio ^ L)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbatch_prod hA_nn) hE_nn
    _ = (((W + 1 : ℝ) ^ sys.activeSigs.card) * spareCost) ^ L * ((37 : ℝ) * sys.t ^ 45) ^ W *
          ((sys.t⁻¹) ^ (45 * W) * A_loc *
            ((Fintype.card (ExactP1 sys L R kN rem) : ℝ) ^ L) *
            ((Fintype.card (ExactP2 sys L R kN rem) : ℝ) ^ (L - 1)) *
            (stepRatio ^ L) * (subtreeExpectedWt sys L R kN fam) ^ (F L R)) := by
        rw [mul_pow]
        have h1 : (sys.t ^ 45) ^ W * (sys.t⁻¹) ^ (45 * W) = 1 := ht45_cancel
        linear_combination (subtreeExpectedWt sys L R kN fam) ^ (F L R) * A_loc *
          (((W + 1 : ℝ) ^ sys.activeSigs.card) * spareCost) ^ L * (37 : ℝ) ^ W *
          (Fintype.card (ExactP1 sys L R kN rem) : ℝ) ^ L *
          (Fintype.card (ExactP2 sys L R kN rem) : ℝ) ^ (L - 1) * stepRatio ^ L * (-h1)
    _ ≤ (((W + 1 : ℝ) ^ sys.activeSigs.card) * spareCost) ^ L * ((37 : ℝ) * sys.t ^ 45) ^ W *
          (((n + 1 : ℝ) ^ B.totalAlts) * subtreeExpectedWt sys L R kN (internalFamily sys L R kN hL hR hkN fam)) :=
        mul_le_mul_of_nonneg_left hE_ge hmult_pref
    _ = ((n + 1 : ℝ) ^ B.totalAlts) *
          (((W + 1 : ℝ) ^ sys.activeSigs.card) * spareCost) ^ L *
          ((37 : ℝ) * sys.t ^ 45) ^ W *
          subtreeExpectedWt sys L R kN (internalFamily sys L R kN hL hR hkN fam) := by ring

end TreeParams
end BilateralTree
end C9aShannon

