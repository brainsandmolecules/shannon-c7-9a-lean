module

public import C9a.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic

@[expose] public section

namespace C9aShannon

/-- A partial word on an arbitrary finite coordinate type `ι`: `none` is a free letter (`*`),
`some a` is a specified letter `a ∈ Fin 7`. -/
abbrev PartialWord (ι : Type*) := ι → Option (Fin 7)

/-- Two partial words separate if some coordinate is specified in both and non-confusable. -/
def PWSeparated {ι : Type*} (u v : PartialWord ι) : Prop :=
  ∃ i : ι, ∃ a b : Fin 7, u i = some a ∧ v i = some b ∧ ¬ adjC7 a b

lemma pwSeparated_symm {ι : Type*} {u v : PartialWord ι} (h : PWSeparated u v) :
    PWSeparated v u := by
  rcases h with ⟨i, a, b, hu, hv, hna⟩
  exact ⟨i, b, a, hv, hu, fun hba => hna (adjC7_symm hba)⟩

lemma pwSeparated_ne {ι : Type*} {u v : PartialWord ι} (h : PWSeparated u v) : u ≠ v := by
  rintro rfl
  rcases h with ⟨i, a, b, ha, hb, hna⟩
  rw [ha] at hb
  injection hb with hab
  subst hab
  exact hna (adjC7_refl a)

/-- A partial code is a finite set of pairwise separated partial words. -/
def IsPartialCode {ι : Type*} (C : Finset (PartialWord ι)) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, u ≠ v → PWSeparated u v

/-- Number of specified coordinates in a partial word. -/
def specCount {ι : Type*} [Fintype ι] (u : PartialWord ι) : ℕ :=
  (Finset.univ.filter fun i : ι => (u i).isSome).card

lemma specCount_le_card {ι : Type*} [Fintype ι] (u : PartialWord ι) :
    specCount u ≤ Fintype.card ι := by
  unfold specCount
  exact Finset.card_filter_le _ _

/-- Weight of a partial code at rate `t`: `∑ u ∈ C, (t⁻¹) ^ (specCount u)`. -/
noncomputable def pwWeight {ι : Type*} [Fintype ι] (t : ℝ) (C : Finset (PartialWord ι)) : ℝ :=
  ∑ u ∈ C, (t⁻¹) ^ (specCount u)

/-- Reindexing coordinates by an equivalence `e : ι ≃ κ` preserves partial codes and weights. -/
def reindexPW {ι κ : Type*} (e : ι ≃ κ) (u : PartialWord ι) : PartialWord κ :=
  fun k => u (e.symm k)

lemma reindexPW_injective {ι κ : Type*} (e : ι ≃ κ) : Function.Injective (reindexPW e) := by
  intro u v h
  funext i
  have := congrFun h (e i)
  simpa [reindexPW] using this

lemma pwSeparated_reindex {ι κ : Type*} (e : ι ≃ κ) {u v : PartialWord ι} :
    PWSeparated (reindexPW e u) (reindexPW e v) ↔ PWSeparated u v := by
  constructor
  · rintro ⟨k, a, b, hu, hv, hna⟩
    exact ⟨e.symm k, a, b, hu, hv, hna⟩
  · rintro ⟨i, a, b, hu, hv, hna⟩
    refine ⟨e i, a, b, ?_, ?_, hna⟩ <;> simp [reindexPW, hu, hv]

lemma specCount_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (u : PartialWord ι) :
    specCount (reindexPW e u) = specCount u := by
  unfold specCount
  refine Finset.card_bij (fun k _ => e.symm k) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_univ _, hk.2⟩
  · intro k₁ _ k₂ _ h
    exact e.symm.injective h
  · intro i hi
    rw [Finset.mem_filter] at hi
    refine ⟨e i, ?_, by simp⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa [reindexPW] using hi.2

lemma isPartialCode_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq (PartialWord ι)] [DecidableEq (PartialWord κ)]
    (e : ι ≃ κ) {C : Finset (PartialWord ι)} (hC : IsPartialCode C) :
    IsPartialCode (C.image (reindexPW e)) ∧
    ∀ t : ℝ, pwWeight t (C.image (reindexPW e)) = pwWeight t C := by
  constructor
  · intro u' hu' v' hv' hne
    rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
    have huv : u ≠ v := fun h => hne (congrArg (reindexPW e) h)
    exact (pwSeparated_reindex e).mpr (hC u hu v hv huv)
  · intro t
    unfold pwWeight
    rw [Finset.sum_image (fun x _ y _ h => reindexPW_injective e h)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [specCount_reindex]

/-- Product (concatenation) of partial words on disjoint index types `ι ⊕ κ`. -/
def prodPW {ι κ : Type*} (u : PartialWord ι) (v : PartialWord κ) : PartialWord (ι ⊕ κ) :=
  Sum.elim u v

lemma prodPW_injective {ι κ : Type*} :
    Function.Injective (fun p : PartialWord ι × PartialWord κ => prodPW p.1 p.2) := by
  rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
  apply Prod.ext
  · funext x; exact congrFun h (Sum.inl x)
  · funext x; exact congrFun h (Sum.inr x)

lemma specCount_prodPW {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : PartialWord ι) (v : PartialWord κ) :
    specCount (prodPW u v) = specCount u + specCount v := by
  classical
  unfold specCount prodPW
  have h : (Finset.univ.filter fun x : ι ⊕ κ => (Sum.elim u v x).isSome) =
      (Finset.univ.filter fun i : ι => (u i).isSome).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (Finset.univ.filter fun k : κ => (v k).isSome).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x
    cases x <;> simp
  rw [h, Finset.card_union_of_disjoint]
  · simp
  · rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx hy
    rcases hx with ⟨i, _, rfl⟩
    rcases hy with ⟨k, _, hEq⟩
    cases hEq

lemma isPartialCode_prod {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq (PartialWord ι)] [DecidableEq (PartialWord κ)]
    [DecidableEq (PartialWord (ι ⊕ κ))]
    {C₁ : Finset (PartialWord ι)} {C₂ : Finset (PartialWord κ)}
    (h₁ : IsPartialCode C₁) (h₂ : IsPartialCode C₂) :
    IsPartialCode ((C₁ ×ˢ C₂).image (fun p => prodPW p.1 p.2)) ∧
    ∀ t : ℝ, pwWeight t ((C₁ ×ˢ C₂).image (fun p => prodPW p.1 p.2)) =
      pwWeight t C₁ * pwWeight t C₂ := by
  constructor
  · intro x hx y hy hne
    rcases Finset.mem_image.mp hx with ⟨⟨u₁, v₁⟩, h1, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨⟨u₂, v₂⟩, h2, rfl⟩
    rcases Finset.mem_product.mp h1 with ⟨hu₁, hv₁⟩
    rcases Finset.mem_product.mp h2 with ⟨hu₂, hv₂⟩
    by_cases hu : u₁ = u₂
    · subst hu
      have hv : v₁ ≠ v₂ := fun h => hne (by subst h; rfl)
      rcases h₂ v₁ hv₁ v₂ hv₂ hv with ⟨k, a, b, ha, hb, hna⟩
      exact ⟨Sum.inr k, a, b, ha, hb, hna⟩
    · rcases h₁ u₁ hu₁ u₂ hu₂ hu with ⟨i, a, b, ha, hb, hna⟩
      exact ⟨Sum.inl i, a, b, ha, hb, hna⟩
  · intro t
    unfold pwWeight
    rw [Finset.sum_image (fun p₁ _ p₂ _ h => prodPW_injective h)]
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [specCount_prodPW, pow_add]

lemma isPartialCode_union {ι : Type*} [Fintype ι] [DecidableEq (PartialWord ι)]
    {C₁ C₂ : Finset (PartialWord ι)}
    (h₁ : IsPartialCode C₁) (h₂ : IsPartialCode C₂)
    (hsep : ∀ u ∈ C₁, ∀ v ∈ C₂, PWSeparated u v) :
    Disjoint C₁ C₂ ∧ IsPartialCode (C₁ ∪ C₂) ∧
    ∀ t : ℝ, pwWeight t (C₁ ∪ C₂) = pwWeight t C₁ + pwWeight t C₂ := by
  have hdisj : Disjoint C₁ C₂ := by
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    exact pwSeparated_ne (hsep u hu₁ u hu₂) rfl
  refine ⟨hdisj, ?_, ?_⟩
  · intro u hu v hv hne
    rcases Finset.mem_union.mp hu with hu | hu <;>
    rcases Finset.mem_union.mp hv with hv | hv
    · exact h₁ u hu v hv hne
    · exact hsep u hu v hv
    · exact pwSeparated_symm (hsep v hv u hu)
    · exact h₂ u hu v hv hne
  · intro t
    unfold pwWeight
    exact Finset.sum_union hdisj

/-!
## Lemma `conversion` (Recursive Continuation from Partial Code to Ordinary Code)

If `C` is a partial code on `Fin n` (`n > 0`) with `pwWeight t C > 1` at `t ≥ 1`,
then for every `j : ℕ` there exists an ordinary independent set `S` in `C_7^{\boxtimes j}`
of size `H j`, where `H j = 1` for `j < n` and `H j = ∑ u ∈ C, H (j - specCount u)` for `j ≥ n`,
satisfying `t ^ j * W ^ (j / n) ≤ t ^ n * (H j : ℝ)`. Consequently there exists `d > 0`
and an ordinary independent set `S` in `C_7^{\boxtimes d}` with `t ^ d < S.card`.
-/

lemma specCount_pos_of_weight_gt_one {n : ℕ} {t : ℝ}
    {C : Finset (PartialWord (Fin n))} (hC : IsPartialCode C)
    (hW : 1 < pwWeight t C) :
    ∀ u ∈ C, 0 < specCount u := by
  intro u hu
  by_contra h0
  have hspec0 : specCount u = 0 := Nat.eq_zero_of_not_pos h0
  have hall_none : ∀ i : Fin n, u i = none := by
    intro i
    have hmem : i ∉ Finset.univ.filter (fun k : Fin n => (u k).isSome) := by
      have hempty : (Finset.univ.filter fun k : Fin n => (u k).isSome) = ∅ :=
        Finset.card_eq_zero.mp hspec0
      rw [hempty]
      exact Finset.notMem_empty i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_ne_none,
               not_not] at hmem
    exact hmem
  have hsub : C = {u} := by
    ext v
    constructor
    · intro hv
      rw [Finset.mem_singleton]
      by_contra hne
      rcases hC u hu v hv (Ne.symm hne) with ⟨i, a, b, ha, _, _⟩
      rw [hall_none i] at ha
      cases ha
    · intro hv
      rw [Finset.mem_singleton.mp hv]
      exact hu
  rw [hsub] at hW
  unfold pwWeight at hW
  simp [hspec0] at hW

private lemma div_sub_add_one_ge {j a n : ℕ} (hn : 0 < n) (ha : a ≤ n) (hj : n ≤ j) :
    j / n ≤ (j - a) / n + 1 := by
  have h1 : j ≤ (j - a) + n := by omega
  have h2 : j / n ≤ ((j - a) + n) / n := Nat.div_le_div_right h1
  rwa [Nat.add_div_right (j - a) hn] at h2

/-- Core constructive continuation theorem: a partial code of weight `W > 1` at `t ≥ 1`
yields an explicit finite-dimensional ordinary independent set beating rate `t`. -/
theorem exists_indepSet_of_partialCode {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 1 ≤ t)
    {C : Finset (PartialWord (Fin n))} (hC : IsPartialCode C)
    (hW : 1 < pwWeight t C) :
    ∃ d : ℕ, 0 < d ∧ ∃ S : Finset (Fin d → Fin 7),
      IsIndepSet d S ∧ t ^ d < (S.card : ℝ) := by
  classical
  have hpos_spec : ∀ u ∈ C, 0 < specCount u := specCount_pos_of_weight_gt_one hC hW
  have hle_spec : ∀ u ∈ C, specCount u ≤ n := fun u _ => by
    simpa using specCount_le_card u
  -- Construct by strong induction on j an ordinary independent set S_j of size satisfying the growth bound.
  set W : ℝ := pwWeight t C
  have hW_pos : 0 < W := lt_trans zero_lt_one hW
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have h_ind : ∀ j : ℕ,
      ∃ S : Finset (Fin j → Fin 7),
        IsIndepSet j S ∧ t ^ j * W ^ (j / n) ≤ t ^ n * (S.card : ℝ) := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases hjn : j < n
      · refine ⟨{fun _ => 0}, ?_, ?_⟩
        · intro u hu v hv hadj
          rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv] at hadj
          exact hadj.1 rfl
        · rw [Finset.card_singleton, Nat.cast_one, mul_one, Nat.div_eq_of_lt hjn, pow_zero, mul_one]
          exact pow_le_pow_right₀ ht hjn.le
      · push Not at hjn
        -- For each u ∈ C, pick an independent set T_u of length j - specCount u from IH.
        have hstep : ∀ u : {x // x ∈ C},
            ∃ T : Finset (Fin (j - specCount u.1) → Fin 7),
              IsIndepSet (j - specCount u.1) T ∧
              t ^ (j - specCount u.1) * W ^ ((j - specCount u.1) / n) ≤
                t ^ n * (T.card : ℝ) := by
          intro ⟨u, hu⟩
          have hlt : j - specCount u < j := Nat.sub_lt (lt_of_lt_of_le hn hjn) (hpos_spec u hu)
          exact ih (j - specCount u) hlt
        choose T hT_indep hT_bound using hstep
        -- For each u ∈ C, embed T ⟨u, hu⟩ into Fin j → Fin 7 by filling specified coords of u
        -- and placing the continuation word in the remaining `j - specCount u` coords.
        let remSet (u : PartialWord (Fin n)) : Finset (Fin j) :=
          Finset.univ.filter fun idx : Fin j =>
            if hlt : idx.val < n then (u ⟨idx.val, hlt⟩).isNone else true
        have hrem_card : ∀ u ∈ C, (remSet u).card = j - specCount u := by
          intro u _
          have hcomp : (Finset.univ.filter fun idx : Fin j =>
              ¬ (if hlt : idx.val < n then (u ⟨idx.val, hlt⟩).isNone else true)).card =
              specCount u := by
            unfold specCount
            refine Finset.card_bij (fun idx hidx => ⟨idx.val, ?_⟩) ?_ ?_ ?_
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
              by_contra hge
              simp [hge] at hidx
            · intro idx hidx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
              by_cases hlt : idx.val < n
              · simp [hlt] at hidx
                exact Option.isSome_iff_ne_none.mpr hidx
              · simp [hlt] at hidx
            · intro a _ b _ hab
              exact Fin.ext (by simpa using congrArg Fin.val hab)
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hjn⟩, ?_, by ext; rfl⟩
              simp [i.isLt, Option.isSome_iff_ne_none.mp hi]
          have hsum := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin j)))
            (p := fun idx : Fin j =>
              (if hlt : idx.val < n then (u ⟨idx.val, hlt⟩).isNone else true) = true)
          simp only [Finset.card_univ, Fintype.card_fin] at hsum
          change (remSet u).card + _ = j at hsum
          rw [hcomp] at hsum
          omega
        -- Construct an explicit equivalence `remEquiv u : {idx : Fin j // idx ∈ remSet u} ≃ Fin (j - specCount u)`
        let remEquiv (u : {x // x ∈ C}) : {idx : Fin j // idx ∈ remSet u.1} ≃ Fin (j - specCount u.1) :=
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hrem_card u.1 u.2))
        -- Define fill u w : Fin j → Fin 7
        let fill (u : {x // x ∈ C}) (w : Fin (j - specCount u.1) → Fin 7) : Fin j → Fin 7 :=
          fun idx =>
            if hmem : idx ∈ remSet u.1 then
              w (remEquiv u ⟨idx, hmem⟩)
            else
              if hlt : idx.val < n then
                (u.1 ⟨idx.val, hlt⟩).getD 0
              else 0
        have hfill_spec : ∀ (u : {x // x ∈ C}) (w : Fin (j - specCount u.1) → Fin 7)
            (i : Fin n) (a : Fin 7), u.1 i = some a →
            fill u w ⟨i.val, lt_of_lt_of_le i.isLt hjn⟩ = a := by
          intro u w i a hua
          have hnotmem : (⟨i.val, lt_of_lt_of_le i.isLt hjn⟩ : Fin j) ∉ remSet u.1 := by
            simp [remSet, i.isLt, hua]
          simp [fill, hnotmem, i.isLt, hua]
        have hfill_inj : ∀ (u : {x // x ∈ C}), Function.Injective (fill u) := by
          intro u w₁ w₂ hEq
          funext k
          let r := (remEquiv u).symm k
          have := congrFun hEq r.1
          simp only [fill, r.2, dite_true, Subtype.coe_eta] at this
          simpa [r] using this
        let piece (u : {x // x ∈ C}) : Finset (Fin j → Fin 7) := (T u).image (fill u)
        let S : Finset (Fin j → Fin 7) := Finset.univ.biUnion piece
        have hpiece_sep : ∀ (u₁ u₂ : {x // x ∈ C}), u₁ ≠ u₂ →
            ∀ x ∈ piece u₁, ∀ y ∈ piece u₂, ¬ StrongAdj x y := by
          intro u₁ u₂ hne x hx y hy hadj
          rcases Finset.mem_image.mp hx with ⟨w₁, _, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨w₂, _, rfl⟩
          have hne_val : u₁.1 ≠ u₂.1 := fun h => hne (Subtype.ext h)
          rcases hC u₁.1 u₁.2 u₂.1 u₂.2 hne_val with ⟨i, a, b, ha, hb, hna⟩
          have hi := hadj.2 ⟨i.val, lt_of_lt_of_le i.isLt hjn⟩
          rw [hfill_spec u₁ w₁ i a ha, hfill_spec u₂ w₂ i b hb] at hi
          exact hna hi
        have hS_indep : IsIndepSet j S := by
          intro x hx y hy hadj
          rcases Finset.mem_biUnion.mp hx with ⟨u₁, _, hx₁⟩
          rcases Finset.mem_biUnion.mp hy with ⟨u₂, _, hy₂⟩
          by_cases hu : u₁ = u₂
          · subst hu
            rcases Finset.mem_image.mp hx₁ with ⟨w₁, hw₁, rfl⟩
            rcases Finset.mem_image.mp hy₂ with ⟨w₂, hw₂, rfl⟩
            have hw_ne : w₁ ≠ w₂ := fun h => hadj.1 (congrArg (fill u₁) h)
            apply hT_indep u₁ w₁ hw₁ w₂ hw₂
            refine ⟨hw_ne, fun k => ?_⟩
            let r := (remEquiv u₁).symm k
            have hr := hadj.2 r.1
            simp only [fill, r.2, dite_true, Subtype.coe_eta] at hr
            simpa [r] using hr
          · exact hpiece_sep u₁ u₂ hu x hx₁ y hy₂ hadj
        have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset {x // x ∈ C}) piece := by
          intro u₁ _ u₂ _ hne
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          rcases Finset.mem_image.mp hx₁ with ⟨w₁, _, rfl⟩
          rcases Finset.mem_image.mp hx₂ with ⟨w₂, _, hEq⟩
          have hne_val : u₁.1 ≠ u₂.1 := fun h => hne (Subtype.ext h)
          rcases hC u₁.1 u₁.2 u₂.1 u₂.2 hne_val with ⟨i, a, b, ha, hb, hna⟩
          have hi := congrFun hEq ⟨i.val, lt_of_lt_of_le i.isLt hjn⟩
          rw [hfill_spec u₁ w₁ i a ha, hfill_spec u₂ w₂ i b hb] at hi
          exact hna (hi ▸ adjC7_refl a)
        have hS_card : S.card = ∑ u : {x // x ∈ C}, (T u).card := by
          rw [Finset.card_biUnion hdisj]
          refine Finset.sum_congr rfl fun u _ => ?_
          exact Finset.card_image_of_injective _ (hfill_inj u)
        refine ⟨S, hS_indep, ?_⟩
        rw [hS_card, Nat.cast_sum, Finset.mul_sum]
        have hterm : ∀ u : {x // x ∈ C},
            t ^ j * W ^ (j / n - 1) * (t⁻¹) ^ (specCount u.1) ≤ t ^ n * ((T u).card : ℝ) := by
          intro u
          have ha_le : specCount u.1 ≤ n := hle_spec u.1 u.2
          have ha_j : specCount u.1 ≤ j := le_trans ha_le hjn
          have hdiv : j / n - 1 ≤ (j - specCount u.1) / n :=
            Nat.sub_le_of_le_add (div_sub_add_one_ge hn ha_le hjn)
          have hW_pow : W ^ (j / n - 1) ≤ W ^ ((j - specCount u.1) / n) :=
            pow_le_pow_right₀ hW.le hdiv
          have ht_split : t ^ j * (t⁻¹) ^ (specCount u.1) = t ^ (j - specCount u.1) := by
            have h1 : j = (j - specCount u.1) + specCount u.1 := (Nat.sub_add_cancel ha_j).symm
            conv_lhs => rw [h1, pow_add]
            rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ ht_pos.ne', one_pow, mul_one]
          calc t ^ j * W ^ (j / n - 1) * (t⁻¹) ^ (specCount u.1)
              = (t ^ j * (t⁻¹) ^ (specCount u.1)) * W ^ (j / n - 1) := by ring
            _ = t ^ (j - specCount u.1) * W ^ (j / n - 1) := by rw [ht_split]
            _ ≤ t ^ (j - specCount u.1) * W ^ ((j - specCount u.1) / n) := by
                exact mul_le_mul_of_nonneg_left hW_pow (pow_nonneg ht_pos.le _)
            _ ≤ t ^ n * ((T u).card : ℝ) := hT_bound u
        have hsum_le :
            ∑ u : {x // x ∈ C}, (t ^ j * W ^ (j / n - 1) * (t⁻¹) ^ (specCount u.1)) ≤
            ∑ u : {x // x ∈ C}, (t ^ n * ((T u).card : ℝ)) :=
          Finset.sum_le_sum fun u _ => hterm u
        rw [← Finset.mul_sum] at hsum_le
        have hsum_W : (∑ u : {x // x ∈ C}, (t⁻¹) ^ (specCount u.1)) = W := by
          rw [Finset.sum_coe_sort C (fun u => (t⁻¹) ^ (specCount u))]
          rfl
        rw [hsum_W] at hsum_le
        have hjn_div : 1 ≤ j / n := Nat.div_pos hjn hn
        have hpow_W : W ^ (j / n - 1) * W = W ^ (j / n) := by
          rw [← pow_succ, Nat.sub_add_cancel hjn_div]
        have hlhs : t ^ j * W ^ (j / n - 1) * W = t ^ j * W ^ (j / n) := by
          rw [mul_assoc, hpow_W]
        linarith
  -- Now pick k ≥ 1 with t ^ n < W ^ k and set d = k * n!
  have hex_k : ∃ k : ℕ, t ^ n < W ^ k := by
    have hW1 : 0 < W - 1 := sub_pos.mpr hW
    obtain ⟨k, hk⟩ := exists_nat_gt (t ^ n / (W - 1))
    refine ⟨k, ?_⟩
    have hbern : ∀ m : ℕ, 1 + (m : ℝ) * (W - 1) ≤ W ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ, Nat.cast_succ]
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hstep : 1 + ((m : ℝ) + 1) * (W - 1) ≤ (1 + (m : ℝ) * (W - 1)) * W := by
          nlinarith [mul_nonneg hm_nn (sq_nonneg (W - 1))]
        exact le_trans hstep (mul_le_mul_of_nonneg_right ihm hW_pos.le)
    have hmul : t ^ n < (k : ℝ) * (W - 1) := (div_lt_iff₀ hW1).mp hk
    linarith [hbern k]
  rcases hex_k with ⟨k, hk⟩
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
    rw [hk0, pow_zero] at hk
    have htn_ge : (1 : ℝ) ≤ t ^ n := one_le_pow₀ ht
    linarith
  let d := k * n
  have hd_pos : 0 < d := Nat.mul_pos hk_pos hn
  rcases h_ind d with ⟨S, hS_indep, hS_bound⟩
  have hd_div : d / n = k := Nat.mul_div_cancel k hn
  rw [hd_div] at hS_bound
  have htn_pos : 0 < t ^ n := pow_pos ht_pos n
  have htd_pos : 0 < t ^ d := pow_pos ht_pos d
  have h1 : t ^ d * t ^ n < t ^ d * W ^ k := mul_lt_mul_of_pos_left hk htd_pos
  have h2 : t ^ d * t ^ n < t ^ n * (S.card : ℝ) := lt_of_lt_of_le h1 hS_bound
  refine ⟨d, hd_pos, S, hS_indep, ?_⟩
  nlinarith

end C9aShannon
