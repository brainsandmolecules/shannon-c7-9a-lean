module

public import C9a.JointCodesProof

@[expose] public section

namespace C9aShannon.JointEmbed

open C9aShannon C9aShannon.Factors C9aShannon.Side9 C9aShannon.RefDAG
open C9aShannon.PrivDAGData C9aShannon.PrivateDAG C9aShannon.JointData C9aShannon.JointCodes

instance : Inhabited PolInstr := ⟨⟨0, 0, [], 0⟩⟩
instance : Inhabited CouplingSpec := ⟨⟨0, 0, 0, 0, [], 0, []⟩⟩
instance : Inhabited ModeClassSpec := ⟨⟨0, 0, 0, 0, 1, 0, []⟩⟩

/-!
# Pillar 4c: Embedding Certified Joint, Closed & Mode Codes into `CopyCoord` / `JointWord` (`C9a/JointEmbed.lean`)

Provides the exact geometric realization required by `BilateralSystem` (v2: `Pool := Fin 36`,
72 types, 384 joint shapes with `Option Role` `*`-omission parent demands, 107 policies incl.
44 randomized 2-pool supply offers, 43 coupled 2-slot right requests, and 24 correlated
free-prefix switching mode classes).
-/

/-! ## 1. Legal Role Predicate `c9aHasRole`, `c9aDefaultWord`, & Pool Encoding (`Fin 36`) -/

/-- Role `false` (`P`) accepts any partial word; role `true` (`Q`) requires separation from every
    even-parity word `v ∈ I_w` (`InEvenSet seedEven seedOdd v`). -/
def c9aHasRole (k : Pool) (a : Role) (w : Word5 (poolWidth k)) : Prop :=
  if a then
    ∀ v : Fin (poolWidth k) → Fin 5 → Fin 7,
      InEvenSet seedEven seedOdd v → PWSeparated w (fun p => some (v p.1 p.2))
  else True

lemma c9aHasRole_true_of_mask {k : Pool} {w : Word5 (poolWidth k)}
    (hm : wordContactMask seedEven seedOdd w = ⟨0, by omega⟩ ∨
          wordContactMask seedEven seedOdd w = ⟨2, by omega⟩) :
    c9aHasRole k true w :=
  fun _ hv => wordContactMask_odd_sep seedEven seedOdd hm hv

/-- Concrete default points from `factor_2` (`A ⊆ seedOdd`) and `factor_1` (`N = seedEven`). -/
def defaultOddPt : ℕ := FactorsData.factor_2.head (by decide)
def defaultEvenPt : ℕ := FactorsData.factor_1.head (by decide)

private theorem defaultPts_props :
    defaultOddPt < 16807 ∧ defaultEvenPt < 16807 ∧
    pointMaskNat defaultOddPt = 2 ∧ pointMaskNat defaultEvenPt = 1 := by
  decide +kernel

/-- Concrete width-`w` (`w ≥ 1`) word with odd contact mask `2` (first group odd, rest even). -/
def defaultWordQ (w : ℕ) : Word5 w :=
  fun ⟨g, j⟩ => some (decode5 (if g.val = 0 then defaultOddPt else defaultEvenPt) j)

lemma wordContactMask_defaultWordQ {w : ℕ} (hw : 0 < w) :
    wordContactMask seedEven seedOdd (defaultWordQ w) = ⟨2, by omega⟩ := by
  have hp := defaultPts_props
  have hgm0 : groupMask seedEven seedOdd (fun j => defaultWordQ w (⟨0, hw⟩, j)) = ⟨2, by omega⟩ := by
    apply Fin.ext
    have heq : (fun j => defaultWordQ w (⟨0, hw⟩, j)) = pwOf5 defaultOddPt := by
      funext j; simp [defaultWordQ, pwOf5]
    rw [heq, groupMask_pwOf5 hp.1, hp.2.2.1]
  have hgmPos : ∀ g : Fin w, g.val ≠ 0 →
      groupMask seedEven seedOdd (fun j => defaultWordQ w (g, j)) = ⟨1, by omega⟩ := by
    intro g hg
    apply Fin.ext
    have heq : (fun j => defaultWordQ w (g, j)) = pwOf5 defaultEvenPt := by
      funext j; simp [defaultWordQ, hg, pwOf5]
    rw [heq, groupMask_pwOf5 hp.2.1, hp.2.2.2]
  unfold wordContactMask
  have hfr : List.finRange w = ⟨0, hw⟩ :: (List.finRange (w - 1)).map (fun g => ⟨g.val + 1, by omega⟩) := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      cases i with
      | zero => simp
      | succ k => simp
  rw [hfr, List.foldl_cons, hgm0, combineMask_one_left]
  have hfold1 : ∀ (l : List (Fin w)), (∀ g ∈ l, g.val ≠ 0) →
      l.foldl (fun acc g => combineMask acc (groupMask seedEven seedOdd (fun j => defaultWordQ w (g, j))))
        ⟨2, by omega⟩ = ⟨2, by omega⟩ := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hall
      simp only [List.foldl_cons, hgmPos x (hall x List.mem_cons_self), combineMask_one_right]
      exact ih (fun y hy => hall y (List.mem_cons_of_mem _ hy))
  apply hfold1
  intro g hg
  rw [List.mem_map] at hg
  rcases hg with ⟨x, _, rfl⟩
  dsimp only
  omega

/-- Constructive default legal word for every `(pool, role)` type (all 72 types). -/
def c9aDefaultWord (k : Pool) (a : Role) : {w : Word5 (poolWidth k) // c9aHasRole k a w} :=
  match a with
  | false => ⟨emptyPW _, trivial⟩
  | true =>
    ⟨defaultWordQ (poolWidth k),
      c9aHasRole_true_of_mask (Or.inr (wordContactMask_defaultWordQ (poolWidth_pos k)))⟩

/-- Map a public pool entry (`1..18` → `0..17`, `101..118` → `18..35`) to `Pool := Fin 36`. -/
def poolOfEntry (e : Int) : Pool :=
  let v := if e ≤ 18 then e.toNat - 1 else e.toNat - 83
  if hv : v < 36 then ⟨v, hv⟩ else ⟨0, by omega⟩

/-- Inverse map `Pool := Fin 36` → public pool entry (`0..17` → `1..18`, `18..35` → `101..118`). -/
def entryOfPool (k : Pool) : Int :=
  if k.val < 18 then (k.val + 1 : Int) else (k.val + 83 : Int)

lemma poolWidth_poolOfEntry {e : Int} (he : isPubPoolEntry e = true) :
    poolWidth (poolOfEntry e) = entryWidth e := by
  unfold isPubPoolEntry at he
  rw [decide_eq_true_eq] at he
  unfold poolOfEntry poolWidth entryWidth
  rcases he with ⟨h1, h18⟩ | ⟨h101, h118⟩
  · have hv : e.toNat - 1 < 36 := by omega
    have hn0 : ¬ (e < 0) := by omega
    simp only [h18, ↓reduceIte, hv, ↓reduceDIte, hn0]
    split_ifs with h9
    · have : (e.toNat : Int) = e := Int.toNat_of_nonneg (by omega)
      omega
    · have : (e.toNat : Int) = e := Int.toNat_of_nonneg (by omega)
      have : ((e - 9).toNat : Int) = e - 9 := Int.toNat_of_nonneg (by omega)
      omega
  · have hn18 : ¬ (e ≤ 18) := by omega
    have hn0 : ¬ (e < 0) := by omega
    have hn9 : ¬ (e ≤ 9) := by omega
    have hn48 : ¬ (e ≤ 48) := by omega
    have hv : e.toNat - 83 < 36 := by omega
    simp only [hn18, hn0, hn9, hn48, ↓reduceIte, hv, ↓reduceDIte]
    have htn : (e.toNat : Int) = e := Int.toNat_of_nonneg (by omega)
    have htn101 : ((e - 101).toNat : Int) = e - 101 := Int.toNat_of_nonneg (by omega)
    omega

lemma eq_emptyPW_of_specCount_zero {ι : Type*} [Fintype ι] {u : PartialWord ι}
    (h : specCount u = 0) : u = emptyPW ι := by
  funext i
  unfold specCount at h
  rw [Finset.card_eq_zero] at h
  by_contra hne
  have hsome : (u i).isSome = true := by cases hu : u i <;> simp [hu, emptyPW] at hne ⊢
  have hmem : i ∈ Finset.univ.filter (fun x => (u x).isSome) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsome⟩
  rw [h] at hmem
  exact Finset.notMem_empty i hmem

lemma castWord5_emptyPW {w₁ w₂ : ℕ} (h : w₁ = w₂) :
    castWord5 h (emptyPW (Fin w₁ × Fin 5)) = emptyPW (Fin w₂ × Fin 5) := by
  subst h; rfl

lemma wordContactMask_of_shapeRoles_some_true {sh : List Int} (u : ShapeWord sh)
    (pos : Fin sh.length) (hr : (shapeRoles u)[pos.val]! = some true) :
    wordContactMask seedEven seedOdd (u pos) = ⟨0, by omega⟩ ∨
    wordContactMask seedEven seedOdd (u pos) = ⟨2, by omega⟩ := by
  unfold shapeRoles at hr
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by simp [pos.isLt]), List.getElem_finRange,
      Option.map_some, Option.getD_some] at hr
  simp only [Fin.cast_mk, Fin.eta] at hr
  by_cases h1 : sh.get pos > 18
  · simp only [h1, ↓reduceIte] at hr; cases hr
  · by_cases h2 : sh.get pos < 0
    · simp only [h1, h2, ↓reduceIte] at hr; cases hr
    · by_cases h3 : specCount (u pos) = 0
      · simp only [h1, h2, h3, ↓reduceIte] at hr; cases hr
      · simp only [h1, h2, h3, ↓reduceIte, Option.some.injEq, decide_eq_true_eq] at hr
        exact hr

lemma specCount_zero_of_shapeRoles_none {sh : List Int} (u : ShapeWord sh)
    (pos : Fin sh.length) (h1 : ¬ sh.get pos > 18) (h2 : ¬ sh.get pos < 0)
    (hr : (shapeRoles u)[pos.val]! = none) :
    specCount (u pos) = 0 := by
  unfold shapeRoles at hr
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by simp [pos.isLt]), List.getElem_finRange,
      Option.map_some, Option.getD_some] at hr
  simp only [Fin.cast_mk, Fin.eta, h1, h2, ↓reduceIte] at hr
  by_cases h3 : specCount (u pos) = 0
  · exact h3
  · simp [h3] at hr

/-! ## 2. Disjoint Coordinate Embeddings into `CopyCoord` -/

/-- Embed a `Word5 w` into `CopyCoord.slot side slot` starting at group `offset`. -/
def embedSlotSlice (side : Bool) (slot : Slot) (offset : ℕ) {w : ℕ}
    (_hoff : offset + w ≤ slotWidth slot) (u : Word5 w) : PartialWord CopyCoord :=
  fun
    | .slot b s g j =>
      if h : b = side ∧ s = slot ∧ offset ≤ g.val ∧ g.val < offset + w then
        u (⟨g.val - offset, by omega⟩, j)
      else none
    | _ => none

lemma embedSlotSlice_zero_eq (side : Bool) (slot : Slot) {w : ℕ}
    (hw : w ≤ slotWidth slot) (u : Word5 w) :
    embedSlotSlice side slot 0 (by simpa using hw) u = embedSlotPrefix side slot hw u := by
  funext c
  cases c with
  | slot b s g j =>
    simp only [embedSlotSlice, embedSlotPrefix, Nat.zero_le, Nat.zero_add, Nat.sub_zero, true_and]
  | reqPriv _ _ _ _ _ => rfl
  | closedPriv _ _ _ _ => rfl

lemma specCount_embedSlotSlice (side : Bool) (slot : Slot) (offset : ℕ) {w : ℕ}
    (hoff : offset + w ≤ slotWidth slot) (u : Word5 w) :
    specCount (embedSlotSlice side slot offset hoff u) = specCount u := by
  unfold specCount embedSlotSlice
  refine Finset.card_bij
    (fun c hc =>
      match c with
      | .slot _ _ g j =>
        (⟨g.val - offset, by
          rw [Finset.mem_filter] at hc
          by_contra hge
          have h2 := hc.2
          dsimp only at h2
          have hnot : ¬ (offset ≤ g.val ∧ g.val < offset + w) := by omega
          split_ifs at h2 with hcond
          · exact hnot ⟨hcond.2.2.1, hcond.2.2.2⟩
          · simp at h2⟩, j)
      | .reqPriv _ _ _ _ _ => False.elim (by rw [Finset.mem_filter] at hc; simp at hc)
      | .closedPriv _ _ _ _ => False.elim (by rw [Finset.mem_filter] at hc; simp at hc))
    ?_ ?_ ?_
  · intro c hc
    cases c with
    | slot b s g j =>
      rw [Finset.mem_filter] at hc ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_cases h : b = side ∧ s = slot ∧ offset ≤ g.val ∧ g.val < offset + w
      · simpa [h] using hc.2
      · exfalso; have h2 := hc.2; simp [h] at h2
    | reqPriv _ _ _ _ _ => exfalso; rw [Finset.mem_filter] at hc; simp at hc
    | closedPriv _ _ _ _ => exfalso; rw [Finset.mem_filter] at hc; simp at hc
  · intro c₁ hc₁ c₂ hc₂ hEq
    cases c₁ with
    | reqPriv _ _ _ _ _ => exfalso; rw [Finset.mem_filter] at hc₁; simp at hc₁
    | closedPriv _ _ _ _ => exfalso; rw [Finset.mem_filter] at hc₁; simp at hc₁
    | slot b₁ s₁ g₁ j₁ =>
      cases c₂ with
      | reqPriv _ _ _ _ _ => exfalso; rw [Finset.mem_filter] at hc₂; simp at hc₂
      | closedPriv _ _ _ _ => exfalso; rw [Finset.mem_filter] at hc₂; simp at hc₂
      | slot b₂ s₂ g₂ j₂ =>
        have h1 : b₁ = side ∧ s₁ = slot ∧ offset ≤ g₁.val ∧ g₁.val < offset + w := by
          rw [Finset.mem_filter] at hc₁
          by_contra h; have h2 := hc₁.2; simp [h] at h2
        have h2 : b₂ = side ∧ s₂ = slot ∧ offset ≤ g₂.val ∧ g₂.val < offset + w := by
          rw [Finset.mem_filter] at hc₂
          by_contra h; have h3 := hc₂.2; simp [h] at h3
        rcases h1 with ⟨rfl, rfl, h1lo, _⟩; rcases h2 with ⟨rfl, rfl, h2lo, _⟩
        simp only [Prod.mk.injEq, Fin.mk.injEq] at hEq
        rcases hEq with ⟨hg, rfl⟩
        have hg' : g₁ = g₂ := Fin.ext (by omega)
        subst hg'; rfl
  · rintro ⟨⟨g, hg⟩, j⟩ hp
    rw [Finset.mem_filter] at hp
    refine ⟨.slot side slot ⟨offset + g, by omega⟩ j, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hcond : side = side ∧ slot = slot ∧ offset ≤ offset + g ∧ offset + g < offset + w := by
        refine ⟨rfl, rfl, by omega, by omega⟩
      dsimp only
      have hsub : (⟨offset + g - offset, by omega⟩ : Fin w) = ⟨g, hg⟩ := by ext; dsimp; omega
      rw [dite_eq_left_of_eq_true (eq_true hcond), hsub]; exact hp.2
    · ext <;> simp

lemma pwSeparated_embedSlotSlice (side : Bool) (slot : Slot) (offset : ℕ) {w : ℕ}
    (hoff : offset + w ≤ slotWidth slot) {u v : Word5 w} (h : PWSeparated u v) :
    PWSeparated (embedSlotSlice side slot offset hoff u) (embedSlotSlice side slot offset hoff v) := by
  rcases h with ⟨⟨g, j⟩, a, b, hu, hv, hna⟩
  have hcond : side = side ∧ slot = slot ∧ offset ≤ offset + g.val ∧ offset + g.val < offset + w :=
    ⟨rfl, rfl, by omega, by omega⟩
  have hsub : (⟨offset + g.val - offset, by omega⟩ : Fin w) = g := by ext; dsimp; omega
  refine ⟨.slot side slot ⟨offset + g.val, by omega⟩ j, a, b, ?_, ?_, hna⟩
  · dsimp only [embedSlotSlice]; rw [dite_eq_left_of_eq_true (eq_true hcond), hsub]; exact hu
  · dsimp only [embedSlotSlice]; rw [dite_eq_left_of_eq_true (eq_true hcond), hsub]; exact hv

lemma embedSlotSlice_isSome {side : Bool} {slot : Slot} {offset w : ℕ}
    {hoff : offset + w ≤ slotWidth slot} {u : Word5 w} {c : CopyCoord}
    (h : (embedSlotSlice side slot offset hoff u c).isSome = true) :
    ∃ g j, c = .slot side slot g j ∧ offset ≤ g.val ∧ g.val < offset + w := by
  cases c with
  | slot b s g j =>
    dsimp only [embedSlotSlice] at h
    split_ifs at h with hcond
    · rcases hcond with ⟨rfl, rfl, hlo, hhi⟩
      exact ⟨g, j, rfl, hlo, hhi⟩
    · simp at h
  | reqPriv _ _ _ _ _ => simp [embedSlotSlice] at h
  | closedPriv _ _ _ _ => simp [embedSlotSlice] at h

/-- Embed a private `Word5 w` (`w ≤ 15`) into `CopyCoord.closedPriv side p`. -/
def embedClosedPriv (side : Bool) (p : Fin 3) {w : ℕ} (_hw : w ≤ 15) (u : Word5 w) :
    PartialWord CopyCoord :=
  fun
    | .closedPriv b p' g j =>
      if h : b = side ∧ p' = p ∧ g.val < w then u (⟨g.val, h.2.2⟩, j) else none
    | _ => none

lemma specCount_embedClosedPriv (side : Bool) (p : Fin 3) {w : ℕ} (hw : w ≤ 15) (u : Word5 w) :
    specCount (embedClosedPriv side p hw u) = specCount u := by
  unfold specCount embedClosedPriv
  refine Finset.card_bij
    (fun c hc =>
      match c with
      | .closedPriv _ _ g j =>
        (⟨g.val, by
          rw [Finset.mem_filter] at hc
          by_contra hge; have h2 := hc.2; simp [hge] at h2⟩, j)
      | .slot _ _ _ _ => False.elim (by rw [Finset.mem_filter] at hc; simp at hc)
      | .reqPriv _ _ _ _ _ => False.elim (by rw [Finset.mem_filter] at hc; simp at hc))
    ?_ ?_ ?_
  · intro c hc
    cases c with
    | closedPriv b p' g j =>
      rw [Finset.mem_filter] at hc ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_cases h : b = side ∧ p' = p ∧ g.val < w
      · simpa [h] using hc.2
      · exfalso; have h2 := hc.2; simp [h] at h2
    | slot _ _ _ _ => exfalso; rw [Finset.mem_filter] at hc; simp at hc
    | reqPriv _ _ _ _ _ => exfalso; rw [Finset.mem_filter] at hc; simp at hc
  · intro c₁ hc₁ c₂ hc₂ hEq
    cases c₁ with
    | slot _ _ _ _ => exfalso; rw [Finset.mem_filter] at hc₁; simp at hc₁
    | reqPriv _ _ _ _ _ => exfalso; rw [Finset.mem_filter] at hc₁; simp at hc₁
    | closedPriv b₁ p₁ g₁ j₁ =>
      cases c₂ with
      | slot _ _ _ _ => exfalso; rw [Finset.mem_filter] at hc₂; simp at hc₂
      | reqPriv _ _ _ _ _ => exfalso; rw [Finset.mem_filter] at hc₂; simp at hc₂
      | closedPriv b₂ p₂ g₂ j₂ =>
        have h1 : b₁ = side ∧ p₁ = p ∧ g₁.val < w := by
          rw [Finset.mem_filter] at hc₁; by_contra h; have h2 := hc₁.2; simp [h] at h2
        have h2 : b₂ = side ∧ p₂ = p ∧ g₂.val < w := by
          rw [Finset.mem_filter] at hc₂; by_contra h; have h3 := hc₂.2; simp [h] at h3
        rcases h1 with ⟨rfl, rfl, _⟩; rcases h2 with ⟨rfl, rfl, _⟩
        simp only [Prod.mk.injEq, Fin.mk.injEq] at hEq
        rcases hEq with ⟨hg, rfl⟩
        have hg' : g₁ = g₂ := Fin.ext hg
        subst hg'; rfl
  · rintro ⟨⟨g, hg⟩, j⟩ hp
    rw [Finset.mem_filter] at hp
    refine ⟨.closedPriv side p ⟨g, lt_of_lt_of_le hg hw⟩ j, ?_, by ext <;> rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simpa [hg] using hp.2⟩

lemma pwSeparated_embedClosedPriv (side : Bool) (p : Fin 3) {w : ℕ} (hw : w ≤ 15)
    {u v : Word5 w} (h : PWSeparated u v) :
    PWSeparated (embedClosedPriv side p hw u) (embedClosedPriv side p hw v) := by
  rcases h with ⟨⟨g, j⟩, a, b, hu, hv, hna⟩
  refine ⟨.closedPriv side p ⟨g.val, lt_of_lt_of_le g.isLt hw⟩ j, a, b, ?_, ?_, hna⟩ <;>
    simp [embedClosedPriv, g.isLt, hu, hv]

/-- Embed a private `Word5 w` (`w ≤ 15`) into `CopyCoord.reqPriv side slot p`. -/
def embedReqPriv (side : Bool) (slot : Slot) (p : Fin 3) {w : ℕ} (_hw : w ≤ 15) (u : Word5 w) :
    PartialWord CopyCoord :=
  fun
    | .reqPriv b s p' g j =>
      if h : b = side ∧ s = slot ∧ p' = p ∧ g.val < w then u (⟨g.val, h.2.2.2⟩, j) else none
    | _ => none

lemma specCount_embedReqPriv (side : Bool) (slot : Slot) (p : Fin 3) {w : ℕ} (hw : w ≤ 15)
    (u : Word5 w) :
    specCount (embedReqPriv side slot p hw u) = specCount u := by
  unfold specCount embedReqPriv
  refine Finset.card_bij
    (fun c hc =>
      match c with
      | .reqPriv _ _ _ g j =>
        (⟨g.val, by
          rw [Finset.mem_filter] at hc
          by_contra hge; have h2 := hc.2; simp [hge] at h2⟩, j)
      | .slot _ _ _ _ => False.elim (by rw [Finset.mem_filter] at hc; simp at hc)
      | .closedPriv _ _ _ _ => False.elim (by rw [Finset.mem_filter] at hc; simp at hc))
    ?_ ?_ ?_
  · intro c hc
    cases c with
    | reqPriv b s p' g j =>
      rw [Finset.mem_filter] at hc ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_cases h : b = side ∧ s = slot ∧ p' = p ∧ g.val < w
      · simpa [h] using hc.2
      · exfalso; have h2 := hc.2; simp [h] at h2
    | slot _ _ _ _ => exfalso; rw [Finset.mem_filter] at hc; simp at hc
    | closedPriv _ _ _ _ => exfalso; rw [Finset.mem_filter] at hc; simp at hc
  · intro c₁ hc₁ c₂ hc₂ hEq
    cases c₁ with
    | slot _ _ _ _ => exfalso; rw [Finset.mem_filter] at hc₁; simp at hc₁
    | closedPriv _ _ _ _ => exfalso; rw [Finset.mem_filter] at hc₁; simp at hc₁
    | reqPriv b₁ s₁ p₁ g₁ j₁ =>
      cases c₂ with
      | slot _ _ _ _ => exfalso; rw [Finset.mem_filter] at hc₂; simp at hc₂
      | closedPriv _ _ _ _ => exfalso; rw [Finset.mem_filter] at hc₂; simp at hc₂
      | reqPriv b₂ s₂ p₂ g₂ j₂ =>
        have h1 : b₁ = side ∧ s₁ = slot ∧ p₁ = p ∧ g₁.val < w := by
          rw [Finset.mem_filter] at hc₁; by_contra h; have h2 := hc₁.2; simp [h] at h2
        have h2 : b₂ = side ∧ s₂ = slot ∧ p₂ = p ∧ g₂.val < w := by
          rw [Finset.mem_filter] at hc₂; by_contra h; have h3 := hc₂.2; simp [h] at h3
        rcases h1 with ⟨rfl, rfl, rfl, _⟩; rcases h2 with ⟨rfl, rfl, rfl, _⟩
        simp only [Prod.mk.injEq, Fin.mk.injEq] at hEq
        rcases hEq with ⟨hg, rfl⟩
        have hg' : g₁ = g₂ := Fin.ext hg
        subst hg'; rfl
  · rintro ⟨⟨g, hg⟩, j⟩ hp
    rw [Finset.mem_filter] at hp
    refine ⟨.reqPriv side slot p ⟨g, lt_of_lt_of_le hg hw⟩ j, ?_, by ext <;> rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simpa [hg] using hp.2⟩

lemma pwSeparated_embedReqPriv (side : Bool) (slot : Slot) (p : Fin 3) {w : ℕ} (hw : w ≤ 15)
    {u v : Word5 w} (h : PWSeparated u v) :
    PWSeparated (embedReqPriv side slot p hw u) (embedReqPriv side slot p hw v) := by
  rcases h with ⟨⟨g, j⟩, a, b, hu, hv, hna⟩
  refine ⟨.reqPriv side slot p ⟨g.val, lt_of_lt_of_le g.isLt hw⟩ j, a, b, ?_, ?_, hna⟩ <;>
    simp [embedReqPriv, g.isLt, hu, hv]

/-! ## 3. Certified Closed Internal Codes (`P/Q(2)` and `P/Q(3)`) in `CopyCoord` -/

def closedShapeId (is3 : Bool) : Fin numJointShapes :=
  if is3 then ⟨closedShape3, by decide⟩ else ⟨closedShape2, by decide⟩

def closedWidth (is3 : Bool) : ℕ := if is3 then 3 else 2

private theorem closed_shapes_meta :
    (jointShapes[closedShape2]!).length = 4 ∧
    (jointShapes[closedShape3]!).length = 4 ∧
    entryWidth ((jointShapes[closedShape2]!)[0]!) ≤ 15 ∧
    entryWidth ((jointShapes[closedShape2]!)[1]!) ≤ 15 ∧
    entryWidth ((jointShapes[closedShape2]!)[2]!) = 2 ∧
    entryWidth ((jointShapes[closedShape2]!)[3]!) ≤ 15 ∧
    entryWidth ((jointShapes[closedShape3]!)[0]!) ≤ 15 ∧
    entryWidth ((jointShapes[closedShape3]!)[1]!) ≤ 15 ∧
    entryWidth ((jointShapes[closedShape3]!)[2]!) = 3 ∧
    entryWidth ((jointShapes[closedShape3]!)[3]!) ≤ 15 := by
  decide +kernel

private theorem closedPoly_eq_lookup :
    ∀ is3 isQ : Bool,
      closedPoly is3 isQ = lookupShapePoly (closedShapeId is3).val [none, none, some isQ, none] := by
  decide +kernel

lemma closed_sh_len (is3 : Bool) : (jointShapes[(closedShapeId is3).val]!).length = 4 := by
  cases is3 <;> [exact closed_shapes_meta.1; exact closed_shapes_meta.2.1]

private lemma list_get_eq_getElem! {α : Type*} [Inhabited α] (l : List α) (i : ℕ) (hi : i < l.length) :
    l.get ⟨i, hi⟩ = l[i]! := by
  simp [List.get_eq_getElem, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]

lemma closed_w_eq (is3 : Bool) :
    entryWidth ((jointShapes[(closedShapeId is3).val]!).get ⟨2, by rw [closed_sh_len]; omega⟩) =
      closedWidth is3 := by
  rw [list_get_eq_getElem!]
  cases is3
  · exact closed_shapes_meta.2.2.2.2.1
  · exact closed_shapes_meta.2.2.2.2.2.2.2.2.1

lemma closed_priv_le (is3 : Bool) (i : Fin 4) (hi : i.val ≠ 2) :
    entryWidth ((jointShapes[(closedShapeId is3).val]!).get ⟨i.val, by rw [closed_sh_len]; exact i.isLt⟩) ≤ 15 := by
  rw [list_get_eq_getElem!]
  rcases i with ⟨v, hv⟩
  cases is3 <;> interval_cases v
  · exact closed_shapes_meta.2.2.1
  · exact closed_shapes_meta.2.2.2.1
  · exact absurd rfl hi
  · exact closed_shapes_meta.2.2.2.2.2.1
  · exact closed_shapes_meta.2.2.2.2.2.2.1
  · exact closed_shapes_meta.2.2.2.2.2.2.2.1
  · exact absurd rfl hi
  · exact closed_shapes_meta.2.2.2.2.2.2.2.2.2

/-- Embed a `ShapeWord` of `closedShape2`/`closedShape3` into `CopyCoord` (slot slice + 3 `closedPriv`). -/
def embedClosed (side : Bool) (slot : Slot) (offset : ℕ) (is3 : Bool)
    (hoff : offset + closedWidth is3 ≤ slotWidth slot)
    (u : ShapeWord (jointShapes[(closedShapeId is3).val]!)) : PartialWord CopyCoord :=
  let hlen := closed_sh_len is3
  let w2 : Word5 (closedWidth is3) := castWord5 (closed_w_eq is3) (u ⟨2, by omega⟩)
  mergePWList [
    embedSlotSlice side slot offset hoff w2,
    embedClosedPriv side ⟨0, by omega⟩ (closed_priv_le is3 ⟨0, by omega⟩ (by simp)) (u ⟨0, by omega⟩),
    embedClosedPriv side ⟨1, by omega⟩ (closed_priv_le is3 ⟨1, by omega⟩ (by simp)) (u ⟨1, by omega⟩),
    embedClosedPriv side ⟨2, by omega⟩ (closed_priv_le is3 ⟨3, by omega⟩ (by simp)) (u ⟨3, by omega⟩)
  ]

lemma embedClosed_pieces_disjoint (side : Bool) (slot : Slot) (offset : ℕ) (is3 : Bool)
    (hoff : offset + closedWidth is3 ≤ slotWidth slot)
    (u : ShapeWord (jointShapes[(closedShapeId is3).val]!)) :
    let hlen := closed_sh_len is3
    let w2 : Word5 (closedWidth is3) := castWord5 (closed_w_eq is3) (u ⟨2, by omega⟩)
    ([embedSlotSlice side slot offset hoff w2,
      embedClosedPriv side ⟨0, by omega⟩ (closed_priv_le is3 ⟨0, by omega⟩ (by simp)) (u ⟨0, by omega⟩),
      embedClosedPriv side ⟨1, by omega⟩ (closed_priv_le is3 ⟨1, by omega⟩ (by simp)) (u ⟨1, by omega⟩),
      embedClosedPriv side ⟨2, by omega⟩ (closed_priv_le is3 ⟨3, by omega⟩ (by simp)) (u ⟨3, by omega⟩)]).Pairwise
      SupportDisjoint := by
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ .nil)))
  · intro x hx c
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> cases c <;> simp [embedSlotSlice, embedClosedPriv]
  · intro x hx c
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> cases c with
    | slot _ _ _ _ => left; rfl
    | reqPriv _ _ _ _ _ => left; rfl
    | closedPriv b p g j =>
      by_cases hp : p.val = 0
      · right; have hpeq : p = ⟨0, by decide⟩ := Fin.ext hp; subst hpeq; simp [embedClosedPriv]
      · left; simp only [embedClosedPriv]; split_ifs with hcond
        · exact absurd (congrArg Fin.val hcond.2.1) hp
        · rfl
  · intro x hx c
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    cases c with
    | slot _ _ _ _ => left; rfl
    | reqPriv _ _ _ _ _ => left; rfl
    | closedPriv b p g j =>
      by_cases hp : p.val = 1
      · right; have hpeq : p = ⟨1, by decide⟩ := Fin.ext hp; subst hpeq; simp [embedClosedPriv]
      · left; simp only [embedClosedPriv]; split_ifs with hcond
        · exact absurd (congrArg Fin.val hcond.2.1) hp
        · rfl
  · intro _ h; cases h

lemma specCount_embedClosed (side : Bool) (slot : Slot) (offset : ℕ) (is3 : Bool)
    (hoff : offset + closedWidth is3 ≤ slotWidth slot)
    (u : ShapeWord (jointShapes[(closedShapeId is3).val]!)) :
    specCount (embedClosed side slot offset is3 hoff u) = shapeSpecCount u := by
  unfold embedClosed
  rw [specCount_mergePWList (embedClosed_pieces_disjoint side slot offset is3 hoff u)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    specCount_embedSlotSlice, specCount_castWord5, specCount_embedClosedPriv]
  unfold shapeSpecCount
  have hlen := closed_sh_len is3
  let e : Fin 4 ≃ Fin (jointShapes[(closedShapeId is3).val]!).length := finCongr hlen.symm
  rw [← Equiv.sum_comp e]
  have h0 : e 0 = ⟨0, by omega⟩ := rfl
  have h1 : e 1 = ⟨1, by omega⟩ := rfl
  have h2 : e 2 = ⟨2, by omega⟩ := rfl
  have h3 : e 3 = ⟨3, by omega⟩ := rfl
  rw [Fin.sum_univ_four, h0, h1, h2, h3]
  omega

lemma pwSeparated_embedClosed (side : Bool) (slot : Slot) (offset : ℕ) (is3 : Bool)
    (hoff : offset + closedWidth is3 ≤ slotWidth slot)
    {u v : ShapeWord (jointShapes[(closedShapeId is3).val]!)} (h : ShapeSep u v) :
    PWSeparated (embedClosed side slot offset is3 hoff u)
                (embedClosed side slot offset is3 hoff v) := by
  rcases h with ⟨idx, hsep⟩
  have hlen := closed_sh_len is3
  have hd_u := embedClosed_pieces_disjoint side slot offset is3 hoff u
  have hd_v := embedClosed_pieces_disjoint side slot offset is3 hoff v
  dsimp only at hd_u hd_v
  unfold embedClosed
  dsimp only
  have h_mem : ∀ {us vs : List (PartialWord CopyCoord)} {p q : PartialWord CopyCoord},
      us.Pairwise SupportDisjoint → vs.Pairwise SupportDisjoint →
      p ∈ us → q ∈ vs → PWSeparated p q →
      PWSeparated (mergePWList us) (mergePWList vs) := by
    intro us vs p q hu hv hp hq ⟨c, a, b, ha, hb, hna⟩
    exact ⟨c, a, b, mergePWList_eq_of_mem hu hp ha, mergePWList_eq_of_mem hv hq hb, hna⟩
  have h0 : 0 < (jointShapes[(closedShapeId is3).val]!).length := by rw [hlen]; decide
  have h1 : 1 < (jointShapes[(closedShapeId is3).val]!).length := by rw [hlen]; decide
  have h2 : 2 < (jointShapes[(closedShapeId is3).val]!).length := by rw [hlen]; decide
  have h3 : 3 < (jointShapes[(closedShapeId is3).val]!).length := by rw [hlen]; decide
  have hv_lt : idx.val < 4 := by omega
  interval_cases hv : idx.val
  · have hi : idx = ⟨0, h0⟩ := Fin.ext hv; subst hi
    exact h_mem hd_u hd_v (by simp) (by simp)
      (pwSeparated_embedClosedPriv side ⟨0, by omega⟩ (closed_priv_le is3 ⟨0, by omega⟩ (by simp)) hsep)
  · have hi : idx = ⟨1, h1⟩ := Fin.ext hv; subst hi
    exact h_mem hd_u hd_v (by simp) (by simp)
      (pwSeparated_embedClosedPriv side ⟨1, by omega⟩ (closed_priv_le is3 ⟨1, by omega⟩ (by simp)) hsep)
  · have hi : idx = ⟨2, h2⟩ := Fin.ext hv; subst hi
    exact h_mem hd_u hd_v (by simp) (by simp)
      (pwSeparated_embedSlotSlice side slot offset hoff (pwSeparated_castWord5 (closed_w_eq is3) hsep))
  · have hi : idx = ⟨3, h3⟩ := Fin.ext hv; subst hi
    exact h_mem hd_u hd_v (by simp) (by simp)
      (pwSeparated_embedClosedPriv side ⟨2, by omega⟩ (closed_priv_le is3 ⟨3, by omega⟩ (by simp)) hsep)

lemma embedClosed_support (side : Bool) (slot : Slot) (offset : ℕ) (is3 : Bool)
    (hoff : offset + closedWidth is3 ≤ slotWidth slot)
    (u : ShapeWord (jointShapes[(closedShapeId is3).val]!)) (c : CopyCoord)
    (h : (embedClosed side slot offset is3 hoff u c).isSome = true) :
    (∃ g j, c = .slot side slot g j ∧ offset ≤ g.val ∧ g.val < offset + closedWidth is3) ∨
    (∃ p g j, c = .closedPriv side p g j) := by
  unfold embedClosed at h
  simp only [mergePWList, mergePW_isSome_iff, emptyPW, Option.isSome_none, Bool.false_eq_true, or_false] at h
  rcases h with h1 | h2 | h3 | h4
  · exact Or.inl (embedSlotSlice_isSome h1)
  · right; cases c with
    | closedPriv b p g j =>
      dsimp only [embedClosedPriv] at h2; split_ifs at h2 with hc
      · exact ⟨p, g, j, by rw [hc.1]⟩
      · simp at h2
    | _ => simp [embedClosedPriv] at h2
  · right; cases c with
    | closedPriv b p g j =>
      dsimp only [embedClosedPriv] at h3; split_ifs at h3 with hc
      · exact ⟨p, g, j, by rw [hc.1]⟩
      · simp at h3
    | _ => simp [embedClosedPriv] at h3
  · right; cases c with
    | closedPriv b p g j =>
      dsimp only [embedClosedPriv] at h4; split_ifs at h4 with hc
      · exact ⟨p, g, j, by rw [hc.1]⟩
      · simp at h4
    | _ => simp [embedClosedPriv] at h4

/-- Certified closed internal code `P(2), Q(2), P(3), Q(3)` embedded in `CopyCoord`! -/
noncomputable def closedCode (side : Bool) (slot : Slot) (offset : ℕ) (is3 isQ : Bool)
    (hoff : offset + closedWidth is3 ≤ slotWidth slot) : Finset (PartialWord CopyCoord) :=
  open scoped Classical in
  ((shape_codes_exist (closedShapeId is3)).choose.filter fun u =>
    shapeRoles u = [none, none, some isQ, none]).image
    (embedClosed side slot offset is3 hoff)

lemma closedCode_valid (side : Bool) (slot : Slot) (offset : ℕ) (is3 isQ : Bool)
    (hoff : offset + closedWidth is3 ≤ slotWidth slot) :
    IsPartialCode (closedCode side slot offset is3 isQ hoff) := by
  open scoped Classical in
  intro x hx y hy hne
  simp only [closedCode, Finset.mem_image, Finset.mem_filter] at hx hy
  rcases hx with ⟨u, ⟨hu, _⟩, rfl⟩; rcases hy with ⟨v, ⟨hv, _⟩, rfl⟩
  exact pwSeparated_embedClosed side slot offset is3 hoff
    ((shape_codes_exist (closedShapeId is3)).choose_spec.1 u hu v hv fun e => hne (by subst e; rfl))

lemma closedCode_PQ_sep (side : Bool) (slot : Slot) (offset : ℕ) (is3 : Bool)
    (hoff : offset + closedWidth is3 ≤ slotWidth slot)
    {x y : PartialWord CopyCoord}
    (hx : x ∈ closedCode side slot offset is3 false hoff)
    (hy : y ∈ closedCode side slot offset is3 true hoff) :
    PWSeparated x y := by
  open scoped Classical in
  simp only [closedCode, Finset.mem_image, Finset.mem_filter] at hx hy
  rcases hx with ⟨u, ⟨hu, hru⟩, rfl⟩; rcases hy with ⟨v, ⟨hv, hrv⟩, rfl⟩
  have hne : u ≠ v := fun e => by subst e; rw [hru] at hrv; simp at hrv
  exact pwSeparated_embedClosed side slot offset is3 hoff
    ((shape_codes_exist (closedShapeId is3)).choose_spec.1 u hu v hv hne)

lemma closedCode_Q_sep_even (side : Bool) (slot : Slot) (offset : ℕ) (is3 : Bool)
    (hoff : offset + closedWidth is3 ≤ slotWidth slot)
    {x : PartialWord CopyCoord} (hx : x ∈ closedCode side slot offset is3 true hoff)
    {v : Fin (closedWidth is3) → Fin 5 → Fin 7} (hv : InEvenSet seedEven seedOdd v) :
    PWSeparated x (embedSlotSlice side slot offset hoff (fun p => some (v p.1 p.2))) := by
  open scoped Classical in
  simp only [closedCode, Finset.mem_image, Finset.mem_filter] at hx
  rcases hx with ⟨u, ⟨_, hru⟩, rfl⟩
  have hlen := closed_sh_len is3
  have hget2 : (shapeRoles u)[2]! = some true := by rw [hru]; rfl
  have hmask := wordContactMask_of_shapeRoles_some_true u ⟨2, by omega⟩ hget2
  have hcast_mask : wordContactMask seedEven seedOdd (castWord5 (closed_w_eq is3) (u ⟨2, by omega⟩)) = ⟨0, by omega⟩ ∨
      wordContactMask seedEven seedOdd (castWord5 (closed_w_eq is3) (u ⟨2, by omega⟩)) = ⟨2, by omega⟩ := by
    rw [wordContactMask_castWord5]; exact hmask
  have hsep_w := wordContactMask_odd_sep seedEven seedOdd hcast_mask hv
  rcases pwSeparated_embedSlotSlice side slot offset hoff hsep_w with ⟨c, a, b, ha, hb, hna⟩
  refine ⟨c, a, b, ?_, hb, hna⟩
  unfold embedClosed
  simp only [mergePWList, mergePW, ha]

lemma closedCode_support (side : Bool) (slot : Slot) (offset : ℕ) (is3 isQ : Bool)
    (hoff : offset + closedWidth is3 ≤ slotWidth slot)
    {x : PartialWord CopyCoord} (hx : x ∈ closedCode side slot offset is3 isQ hoff)
    (c : CopyCoord) (hc : (x c).isSome = true) :
    (∃ g j, c = .slot side slot g j ∧ offset ≤ g.val ∧ g.val < offset + closedWidth is3) ∨
    (∃ p g j, c = .closedPriv side p g j) := by
  open scoped Classical in
  simp only [closedCode, Finset.mem_image, Finset.mem_filter] at hx
  rcases hx with ⟨u, _, rfl⟩
  exact embedClosed_support side slot offset is3 hoff u c hc

lemma closedCode_weight (side : Bool) (slot : Slot) (offset : ℕ) (is3 isQ : Bool)
    (hoff : offset + closedWidth is3 ≤ slotWidth slot) {t : ℝ} (ht : 0 < t) :
    pwWeight t (closedCode side slot offset is3 isQ hoff) = polyEval t (closedPoly is3 isQ) := by
  open scoped Classical in
  unfold pwWeight closedCode
  have hinj : Set.InjOn (embedClosed side slot offset is3 hoff)
      (((shape_codes_exist (closedShapeId is3)).choose.filter fun u =>
        shapeRoles u = [none, none, some isQ, none]) : Set _) := by
    intro u hu v hv heq
    by_contra hne
    have hsep := pwSeparated_embedClosed side slot offset is3 hoff
      ((shape_codes_exist (closedShapeId is3)).choose_spec.1 u (Finset.mem_filter.mp hu).1
        v (Finset.mem_filter.mp hv).1 hne)
    exact pwSeparated_ne hsep heq
  rw [Finset.sum_image hinj]
  simp_rw [specCount_embedClosed]
  rw [(shape_codes_exist (closedShapeId is3)).choose_spec.2 t ht [none, none, some isQ, none],
      closedPoly_eq_lookup]

/-! ## 4. All 192 Policies (`0..106` ordinary, `107..149` coupled, `150..191` unused) & `JointWord` Embeddings -/

/-- Policy classification (`0..106` from `JointData.policies`, `107..149` coupled, `150..191` unused). -/
def c9aIsSupPol (g : Pol) : Bool :=
  if h : g.val < policies.size then
    match policies[g.val] with
    | inst :: _ => inst.distPos == -1
    | [] => false
  else false

def c9aSupPolWidth (g : Pol) : ℕ :=
  if h : g.val < policies.size then
    match policies[g.val] with
    | inst :: _ =>
      match inst.entries with
      | e :: _ => entryWidth e
      | [] => 1
    | [] => 1
  else 1

def supProbNum (g : Pol) (k : Pool) : ℕ :=
  if h : g.val < policies.size then
    (policies[g.val]).foldl (fun acc inst =>
      if inst.distPos == -1 && inst.entries == [entryOfPool k] then acc + inst.probNum else acc) 0
  else 0

noncomputable def c9aSupProb (g : Pol) (k : Pool) : ℝ :=
  (supProbNum g k : ℝ) / (c9aPROB : ℝ)

/-- Check all structural invariants of `policies` (107) and `couplings` (43) inside the kernel! -/
def checkPoliciesAndCouplings : Bool :=
  (policies.size == numPolicies) &&
  (couplings.size == numCouplings) &&
  (List.range numPolicies).all (fun h =>
    let pol := policies[h]!
    !pol.isEmpty &&
    let isSup := (pol[0]!).distPos == -1
    let sumProb := pol.foldl (fun acc inst => acc + inst.probNum) 0
    (sumProb == c9aPROB) &&
    pol.all fun inst =>
      if isSup then
        (inst.distPos == -1) &&
        (inst.entries.length == 1) &&
        let e := inst.entries[0]!
        isPubPoolEntry e &&
        (entryWidth e == entryWidth ((pol[0]!).entries[0]!))
      else
        decide (0 ≤ inst.distPos) &&
        let dp := inst.distPos.toNat
        let sh := jointShapes[inst.shapeId]!
        decide (inst.shapeId < numJointShapes) &&
        (inst.entries.length == sh.length) &&
        decide (dp < inst.entries.length) &&
        decide (inst.entries[dp]! ≤ 18) &&
        decide (entryWidth (sh[dp]!) ≤ 9) &&
        ((List.range sh.length).all fun i =>
          let e := inst.entries[i]!
          (entryWidth e == entryWidth (sh[i]!)) &&
          (if isPubPoolEntry e && decide (i ≠ dp) then decide ((1 : Int) ≤ sh[i]! ∧ sh[i]! ≤ 9) else true) &&
          if i == dp then decide (e ≤ 18)
          else (isPubPoolEntry e || decide ((19 : Int) ≤ e ∧ e ≤ 48))) &&
        decide (((List.range sh.length).filter fun i => decide ((19 : Int) ≤ inst.entries[i]! ∧ inst.entries[i]! ≤ 48)).length ≤ 3) &&
        decide (((List.range sh.length).filter fun i => decide (i ≠ dp) && isPubPoolEntry (inst.entries[i]!)).length ≤ 3)) &&
  (List.range numCouplings).all (fun ci =>
    let c := couplings[ci]!
    let sh := jointShapes[c.shapeId]!
    decide (c.shapeId < numJointShapes) &&
    ((c.slotA == 1 && c.slotB == 2) || (c.slotA == 2 && c.slotB == 1)) &&
    (c.entries.length == sh.length) &&
    decide (c.posJ < sh.length) && decide (c.posK < sh.length) && decide (c.posJ ≠ c.posK) &&
    decide ((1 : Int) ≤ c.entries[c.posJ]! ∧ c.entries[c.posJ]! ≤ 18) &&
    decide ((1 : Int) ≤ c.entries[c.posK]! ∧ c.entries[c.posK]! ≤ 18) &&
    decide (entryWidth (sh[c.posJ]!) ≤ 9) &&
    decide (entryWidth (sh[c.posK]!) ≤ 9) &&
    ((List.range sh.length).all fun i =>
      let e := c.entries[i]!
      (entryWidth e == entryWidth (sh[i]!)) &&
      (if isPubPoolEntry e && decide (i ≠ c.posJ ∧ i ≠ c.posK) then decide ((1 : Int) ≤ sh[i]! ∧ sh[i]! ≤ 9) else true) &&
      (isPubPoolEntry e || decide ((19 : Int) ≤ e ∧ e ≤ 48))) &&
    decide (((List.range sh.length).filter fun i => decide ((19 : Int) ≤ c.entries[i]! ∧ c.entries[i]! ≤ 48)).length ≤ 3) &&
    decide (((List.range sh.length).filter fun i => decide (i ≠ c.posJ ∧ i ≠ c.posK) && isPubPoolEntry (c.entries[i]!)).length ≤ 3))

theorem policies_and_couplings_ok : checkPoliciesAndCouplings = true := by decide +kernel

private theorem supProb_sum_num_ok :
    (List.finRange numPolicies).all (fun h =>
      let g : Pol := ⟨h.val, lt_trans h.isLt (by decide)⟩
      if c9aIsSupPol g then
        ((List.finRange 36).map (fun k => supProbNum g k)).sum == c9aPROB
      else true) = true := by
  decide +kernel

private theorem supProb_support_ok :
    (List.finRange numPolicies).all (fun h =>
      let g : Pol := ⟨h.val, lt_trans h.isLt (by decide)⟩
      (List.finRange 36).all fun k =>
        if 0 < supProbNum g k then poolWidth k == c9aSupPolWidth g else true) = true := by
  decide +kernel

lemma c9aSupProb_nonneg (g : Pol) (k : Pool) : 0 ≤ c9aSupProb g k := by
  unfold c9aSupProb; positivity

lemma c9aSupProb_support (g : Pol) (k : Pool) (hpos : 0 < c9aSupProb g k) :
    poolWidth k = c9aSupPolWidth g := by
  unfold c9aSupProb at hpos
  have hnum : 0 < supProbNum g k := by
    by_contra h0
    have hze : supProbNum g k = 0 := by omega
    rw [hze] at hpos; simp at hpos
  have hsz : policies.size = numPolicies := by decide +kernel
  have hg : g.val < numPolicies := by
    by_contra hge
    unfold supProbNum at hnum
    rw [dite_eq_right_of_eq_false (eq_false (by omega))] at hnum; omega
  have hall := List.all_eq_true.mp supProb_support_ok ⟨g.val, hg⟩ (List.mem_finRange _)
  have hk := List.all_eq_true.mp hall k (List.mem_finRange k)
  have hgeq : (⟨g.val, by omega⟩ : Pol) = g := Fin.ext rfl
  rw [hgeq] at hk
  simp only [hnum, ↓reduceIte, beq_iff_eq] at hk
  exact hk

lemma c9aPROB_pos : (0 : ℝ) < (c9aPROB : ℝ) :=
  Nat.cast_pos.mpr (by unfold c9aPROB; decide)

lemma c9aSupProb_sum (g : Pol) (hsup : c9aIsSupPol g = true) :
    ∑ k : Pool, c9aSupProb g k = 1 := by
  have hsz : policies.size = numPolicies := by decide +kernel
  have hg : g.val < numPolicies := by
    unfold c9aIsSupPol at hsup
    split_ifs at hsup with hlt
    omega
  have hsum_nat := List.all_eq_true.mp supProb_sum_num_ok ⟨g.val, hg⟩ (List.mem_finRange _)
  dsimp only at hsum_nat
  have hgeq : (⟨g.val, by omega⟩ : Pol) = g := Fin.ext rfl
  rw [hgeq] at hsum_nat
  simp only [hsup, ↓reduceIte, beq_iff_eq] at hsum_nat
  unfold c9aSupProb
  rw [← Finset.sum_div]
  have hcast : (∑ k : Pool, (supProbNum g k : ℝ)) = (c9aPROB : ℝ) := by
    have hnat : (∑ k : Pool, supProbNum g k) = c9aPROB := by
      rw [Fin.sum_univ_def]; exact hsum_nat
    rw [← Nat.cast_sum, hnat]
  rw [hcast, div_self c9aPROB_pos.ne']

/-! ### Request Instruction Types & Generic Shape-to-`JointWord` Embedding -/

/-- Request instruction index for policy `g : Pol`:
    - `g < 107` & non-supply: `Fin (policies[g.val]!).length`
    - `107 ≤ g < 150` (coupled): `Fin 1`
    - `150 ≤ g` (unused) or supply: `Fin 1` -/
def C9aReqInstr (g : Pol) : Type :=
  if g.val < numPolicies ∧ c9aIsSupPol g = false then Fin (policies[g.val]!).length else Fin 1

instance (g : Pol) : Fintype (C9aReqInstr g) := by
  unfold C9aReqInstr; split_ifs <;> infer_instance

instance (g : Pol) : DecidableEq (C9aReqInstr g) := by
  unfold C9aReqInstr; split_ifs <;> infer_instance

def reqInstrEquiv {g : Pol} (h : g.val < numPolicies ∧ c9aIsSupPol g = false) :
    C9aReqInstr g ≃ Fin (policies[g.val]!).length :=
  Equiv.cast (by unfold C9aReqInstr; simp [h])

/-- Exact rational instruction probability (`sum = 1` for every non-supply policy). -/
noncomputable def c9aReqProb (g : Pol) (inst : C9aReqInstr g) : ℝ :=
  if h : g.val < numPolicies ∧ c9aIsSupPol g = false then
    (((policies[g.val]!).get (reqInstrEquiv h inst)).probNum : ℝ) / (c9aPROB : ℝ)
  else 1

lemma c9aReqProb_nonneg (g : Pol) (inst : C9aReqInstr g) : 0 ≤ c9aReqProb g inst := by
  unfold c9aReqProb; split_ifs <;> positivity

lemma c9aReqProb_sum (g : Pol) (hreq : c9aIsSupPol g = false) :
    ∑ inst : C9aReqInstr g, c9aReqProb g inst = 1 := by
  by_cases hg : g.val < numPolicies
  · have hcond : g.val < numPolicies ∧ c9aIsSupPol g = false := ⟨hg, hreq⟩
    have hpol := policies_and_couplings_ok
    unfold checkPoliciesAndCouplings at hpol
    simp only [Bool.and_eq_true, beq_iff_eq] at hpol
    have hp := List.all_eq_true.mp hpol.1.2 g.val (List.mem_range.mpr hg)
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    have hsum_fold : (policies[g.val]!).foldl (fun acc inst => acc + inst.probNum) 0 = c9aPROB := hp.2.1
    have hfold_sum : ∀ (l : List PolInstr) (acc : ℕ),
        l.foldl (fun a x => a + x.probNum) acc = acc + (l.map PolInstr.probNum).sum := by
      intro l; induction l with
      | nil => intro acc; simp
      | cons x xs ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
    rw [hfold_sum, Nat.zero_add] at hsum_fold
    rw [← Equiv.sum_comp (reqInstrEquiv hcond).symm]
    have hterm : ∀ i : Fin (policies[g.val]!).length,
        c9aReqProb g ((reqInstrEquiv hcond).symm i) = (((policies[g.val]!).get i).probNum : ℝ) / (c9aPROB : ℝ) := by
      intro i; unfold c9aReqProb; rw [dite_eq_left_of_eq_true (eq_true hcond), Equiv.apply_symm_apply]
    simp_rw [hterm, ← Finset.sum_div, ← Nat.cast_sum]
    have hlist_sum : (∑ i : Fin (policies[g.val]!).length, ((policies[g.val]!).get i).probNum) =
        ((policies[g.val]!).map PolInstr.probNum).sum := by
      rw [Fin.sum_univ_def]
      congr 1; apply List.ext_getElem <;> simp
    rw [hlist_sum, hsum_fold, div_self c9aPROB_pos.ne']
  · have hcond : ¬ (g.val < numPolicies ∧ c9aIsSupPol g = false) := fun h => hg h.1
    let e : Fin 1 ≃ C9aReqInstr g := Equiv.cast (by unfold C9aReqInstr; simp [hcond])
    rw [← Equiv.sum_comp e]
    simp [c9aReqProb, hcond]

/-- Unified instruction descriptor for any active request policy (`g < 107` non-supply or `107 ≤ g < 150`). -/
structure ReqDesc where
  shapeId : Fin numJointShapes
  entries : List Int
  isCoupled : Bool
  posJ : ℕ
  posK : ℕ
  slotA : Slot
  slotB : Slot

/-- Extract the `ReqDesc` of any `(g, inst)` (`none` for supply or unused policies `≥ 150`). -/
def reqDescOf (g : Pol) (inst : C9aReqInstr g) : Option ReqDesc :=
  if h1 : g.val < numPolicies ∧ c9aIsSupPol g = false then
    let pi := (policies[g.val]!).get (reqInstrEquiv h1 inst)
    if hsid : pi.shapeId < numJointShapes then
      some ⟨⟨pi.shapeId, hsid⟩, pi.entries, false, pi.distPos.toNat, 0, ⟨0, by omega⟩, ⟨1, by omega⟩⟩
    else none
  else if h2 : numPolicies ≤ g.val ∧ g.val < numActivePols then
    let c := couplings[g.val - numPolicies]!
    if hsid : c.shapeId < numJointShapes then
      let sA : Slot := if c.slotA == 1 then ⟨1, by omega⟩ else ⟨2, by omega⟩
      let sB : Slot := if c.slotB == 1 then ⟨1, by omega⟩ else ⟨2, by omega⟩
      some ⟨⟨c.shapeId, hsid⟩, c.entries, true, c.posJ, c.posK, sA, sB⟩
    else none
  else none

/-- Indices of parent entries in a `ReqDesc` (`i ≠ posJ`, and if coupled `i ≠ posK`, with `isPubPoolEntry`). -/
def descParIndices (d : ReqDesc) : List ℕ :=
  (List.range d.entries.length).filter fun i =>
    decide (i ≠ d.posJ) && (if d.isCoupled then decide (i ≠ d.posK) else true) &&
    isPubPoolEntry (d.entries[i]!)

/-- Indices of private entries in a `ReqDesc` (`19 ≤ entries[i] ≤ 48`). -/
def descPrivIndices (d : ReqDesc) : List ℕ :=
  (List.range d.entries.length).filter fun i => decide (19 ≤ d.entries[i]! ∧ d.entries[i]! ≤ 48)

/-- Parent pools extracted from a `ReqDesc`. -/
def descParPools (d : ReqDesc) : List Pool :=
  (descParIndices d).map fun i => poolOfEntry (d.entries[i]!)

/-- Parent pools list `reqParPools g inst` for `BilateralSystem`. -/
def c9aReqParPools (g : Pol) (inst : C9aReqInstr g) : List Pool :=
  match reqDescOf g inst with
  | none => []
  | some d => descParPools d

/-- Bundle all verified structural properties of any `reqDescOf g inst = some d`. -/
structure ValidReqDesc (d : ReqDesc) : Prop where
  hlen : d.entries.length = (jointShapes[d.shapeId.val]!).length
  hposJ : d.posJ < (jointShapes[d.shapeId.val]!).length
  hposJ_le18 : d.entries[d.posJ]! ≤ 18
  hposJ_w : entryWidth ((jointShapes[d.shapeId.val]!).get ⟨d.posJ, hposJ⟩) ≤ 9
  hposK : d.isCoupled = true → d.posK < (jointShapes[d.shapeId.val]!).length ∧ d.posJ ≠ d.posK
  hposK_le18 : d.isCoupled = true → 1 ≤ d.entries[d.posK]! ∧ d.entries[d.posK]! ≤ 18
  hposK_w : ∀ hc : d.isCoupled = true,
    entryWidth ((jointShapes[d.shapeId.val]!).get ⟨d.posK, (hposK hc).1⟩) ≤ 9
  hslots : d.isCoupled = true →
    (d.slotA = ⟨1, by omega⟩ ∧ d.slotB = ⟨2, by omega⟩) ∨
    (d.slotA = ⟨2, by omega⟩ ∧ d.slotB = ⟨1, by omega⟩)
  hwidths : ∀ i : Fin (jointShapes[d.shapeId.val]!).length,
    entryWidth (d.entries[i.val]!) = entryWidth ((jointShapes[d.shapeId.val]!).get i)
  hentries : ∀ i : Fin (jointShapes[d.shapeId.val]!).length,
    if i.val = d.posJ then d.entries[i.val]! ≤ 18
    else isPubPoolEntry (d.entries[i.val]!) = true ∨ (19 ≤ d.entries[i.val]! ∧ d.entries[i.val]! ≤ 48)
  hpar_shape : ∀ i : Fin (jointShapes[d.shapeId.val]!).length,
    i.val ∈ descParIndices d →
      1 ≤ (jointShapes[d.shapeId.val]!).get i ∧ (jointShapes[d.shapeId.val]!).get i ≤ 9
  hpriv_len : (descPrivIndices d).length ≤ 3
  hpar_len : (descParIndices d).length ≤ 3
  hpriv_w : ∀ (i : ℕ) (hi : i ∈ descPrivIndices d), i < (jointShapes[d.shapeId.val]!).length ∧
    entryWidth ((jointShapes[d.shapeId.val]!).get ⟨i, by
      have : i < d.entries.length := List.mem_range.mp (List.mem_filter.mp hi).1; omega⟩) ≤ 15

lemma reqDescOf_valid {g : Pol} {inst : C9aReqInstr g} {d : ReqDesc}
    (hd : reqDescOf g inst = some d) : ValidReqDesc d := by
  have hpol := policies_and_couplings_ok
  unfold checkPoliciesAndCouplings at hpol
  simp only [Bool.and_eq_true, beq_iff_eq] at hpol
  have hew_all := List.all_eq_true.mp entryWidth_pos_check
  unfold reqDescOf at hd
  by_cases h1 : g.val < numPolicies ∧ c9aIsSupPol g = false
  · rw [dite_eq_left_of_eq_true (eq_true h1)] at hd
    dsimp only at hd
    split_ifs at hd with hsid1
    · injection hd with hd_eq; subst hd_eq
      have hp := List.all_eq_true.mp hpol.1.2 g.val (List.mem_range.mpr h1.1)
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      have hnotSup : ((policies[g.val]!)[0]!).distPos ≠ -1 := by
        have hsz : policies.size = numPolicies := hpol.1.1.1
        have hsupF := h1.2
        unfold c9aIsSupPol at hsupF
        rw [dite_eq_left_of_eq_true (eq_true (by omega))] at hsupF
        have hne : (policies[g.val]!).isEmpty = false := by
          have := hp.1; simpa using this
        cases hpl : policies[g.val] with
        | nil =>
          have : policies[g.val]! = [] := by
            rw [getElem!_pos _ _ (by omega)]; exact hpl
          rw [this] at hne; simp at hne
        | cons x xs =>
          rw [hpl] at hsupF
          have hget0 : (policies[g.val]!)[0]! = x := by
            rw [getElem!_pos policies g.val (by omega), hpl]; rfl
          rw [hget0]; intro heq; simp [heq] at hsupF
      set i : Fin (policies[g.val]!).length := reqInstrEquiv h1 inst
      have hpi := List.all_eq_true.mp hp.2.2 ((policies[g.val]!).get i) (List.get_mem _ _)
      simp only [hnotSup, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpi
      rcases hpi with ⟨hdp0, ⟨⟨⟨⟨⟨⟨⟨hsid_lt, hlen⟩, hdp_lt⟩, hdp_le18⟩, hdp_w⟩, hall_i⟩, hpriv_le⟩, hpar_le⟩⟩
      have hlen_eq : ((policies[g.val]!).get i).entries.length = (jointShapes[((policies[g.val]!).get i).shapeId]!).length := hlen
      change ValidReqDesc (ReqDesc.mk ⟨((policies[g.val]!).get i).shapeId, hsid_lt⟩
        ((policies[g.val]!).get i).entries false
        ((policies[g.val]!).get i).distPos.toNat 0 ⟨0, by omega⟩ ⟨1, by omega⟩)
      refine ⟨hlen_eq, by change ((policies[g.val]!).get i).distPos.toNat < _; rw [← hlen_eq]; exact hdp_lt,
        hdp_le18, ?_, (fun hc => by cases hc), (fun hc => by cases hc),
        (fun hc => by cases hc), (fun hc => by cases hc), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hlt_dp : ((policies[g.val]!).get i).distPos.toNat < (jointShapes[((policies[g.val]!).get i).shapeId]!).length := by
          rw [← hlen_eq]; exact hdp_lt
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt_dp, Option.getD_some] at hdp_w
        exact hdp_w
      · intro k
        have hk := List.all_eq_true.mp hall_i k.val (List.mem_range.mpr k.isLt)
        simp only [Bool.and_eq_true, beq_iff_eq] at hk
        simpa [List.get_eq_getElem, List.getElem!_eq_getElem?_getD,
          List.getElem?_eq_getElem k.isLt] using hk.1.1
      · intro k
        have hk := List.all_eq_true.mp hall_i k.val (List.mem_range.mpr k.isLt)
        simp only [Bool.and_eq_true, beq_iff_eq] at hk
        have h2 := hk.2
        dsimp only
        by_cases hkeq : k.val = ((policies[g.val]!).get i).distPos.toNat
        · simp only [hkeq, ↓reduceIte]
          simp only [hkeq, ↓reduceIte, decide_eq_true_eq] at h2; exact h2
        · simp only [hkeq, ↓reduceIte]
          simp only [hkeq, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at h2; exact h2
      · intro k hkmem
        have hk := List.all_eq_true.mp hall_i k.val (List.mem_range.mpr k.isLt)
        simp only [Bool.and_eq_true] at hk
        have hpar_f := (List.mem_filter.mp hkmem).2
        simp only [Bool.and_eq_true, Bool.false_eq_true, ↓reduceIte, Bool.and_true, decide_eq_true_eq] at hpar_f
        have hmid := hk.1.2
        split_ifs at hmid with hcnd
        · simp only [decide_eq_true_eq] at hmid
          simpa [List.get_eq_getElem, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem k.isLt] using hmid
        · exact absurd ⟨hpar_f.2, hpar_f.1⟩ hcnd
      · unfold descPrivIndices; dsimp only; rw [hlen_eq]; exact hpriv_le
      · unfold descParIndices; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true, hlen_eq]; exact hpar_le
      · intro k hk
        unfold descPrivIndices at hk
        have hlt : k < (jointShapes[((policies[g.val]!).get i).shapeId]!).length := by
          have := List.mem_range.mp (List.mem_filter.mp hk).1; dsimp only at this; omega
        refine ⟨hlt, ?_⟩
        have hsh_ok := hew_all ((policies[g.val]!).get i).shapeId (List.mem_range.mpr hsid_lt)
        have he_ok := List.all_eq_true.mp hsh_ok
          ((jointShapes[((policies[g.val]!).get i).shapeId]!).get ⟨k, hlt⟩) (List.get_mem _ _)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at he_ok
        exact he_ok.2
  · rw [dite_eq_right_of_eq_false (eq_false h1)] at hd
    by_cases h2 : numPolicies ≤ g.val ∧ g.val < numActivePols
    · rw [dite_eq_left_of_eq_true (eq_true h2)] at hd
      dsimp only at hd
      by_cases hsid2 : (couplings[g.val - numPolicies]!).shapeId < numJointShapes
      · rw [dite_eq_left_of_eq_true (eq_true hsid2)] at hd
        injection hd with hd_eq; subst hd_eq
        set c := couplings[g.val - numPolicies]!
        have hc := List.all_eq_true.mp hpol.2 (g.val - numPolicies) (List.mem_range.mpr (by unfold numPolicies at h2 ⊢; unfold numActivePols at h2; unfold numCouplings; omega))
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsid_lt, hslots⟩, hlen⟩, hposJ⟩, hposK⟩, hJKne⟩, hJ18⟩, hK18⟩, hJw⟩, hKw⟩, hall_i⟩, hpriv_le⟩, hpar_le⟩
        refine ⟨hlen, hposJ, hJ18.2, ?_, fun _ => ⟨hposK, hJKne⟩, fun _ => hK18, fun _ => ?_, fun _ => ?_,
          ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [c, List.get_eq_getElem, List.getElem!_eq_getElem?_getD,
            List.getElem?_eq_getElem hposJ] using hJw
        · simpa [c, List.get_eq_getElem, List.getElem!_eq_getElem?_getD,
            List.getElem?_eq_getElem hposK] using hKw
        · rcases hslots with ⟨hA, hB⟩ | ⟨hA, hB⟩
          · left; exact ⟨by dsimp only; simp [hA], by dsimp only; simp [hB]⟩
          · right; exact ⟨by dsimp only; simp [hA], by dsimp only; simp [hB]⟩
        · intro k
          have hk := List.all_eq_true.mp hall_i k.val (List.mem_range.mpr k.isLt)
          simp only [Bool.and_eq_true, beq_iff_eq] at hk
          simpa [c, List.get_eq_getElem, List.getElem!_eq_getElem?_getD,
            List.getElem?_eq_getElem k.isLt] using hk.1.1
        · intro k
          have hk := List.all_eq_true.mp hall_i k.val (List.mem_range.mpr k.isLt)
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hk
          dsimp only
          split_ifs with hkeq
          · rw [hkeq]; exact hJ18.2
          · exact hk.2
        · intro k hkmem
          have hk := List.all_eq_true.mp hall_i k.val (List.mem_range.mpr k.isLt)
          simp only [Bool.and_eq_true] at hk
          have hpar_f := (List.mem_filter.mp hkmem).2
          simp only [Bool.and_eq_true, ↓reduceIte, decide_eq_true_eq] at hpar_f
          have hmid := hk.1.2
          have hdisj : (isPubPoolEntry (c.entries[k.val]!) = false ∨ k.val = c.posJ ∨ k.val = c.posK) ∨
              (1 ≤ (jointShapes[c.shapeId]!)[k.val]! ∧ (jointShapes[c.shapeId]!)[k.val]! ≤ 9) := by
            simpa [c] using hmid
          have hok := hdisj.resolve_left (by
            rintro (h | h | h)
            · rw [hpar_f.2] at h; cases h
            · exact hpar_f.1.1 h
            · exact hpar_f.1.2 h)
          simpa [c, List.get_eq_getElem, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem k.isLt] using hok
        · unfold descPrivIndices; simpa [c, hlen] using hpriv_le
        · unfold descParIndices; dsimp only; simp only [↓reduceIte, hlen]
          have hfeq : (fun k => decide (k ≠ c.posJ) && decide (k ≠ c.posK) && isPubPoolEntry (c.entries[k]!)) =
            (fun k => decide (k ≠ c.posJ ∧ k ≠ c.posK) && isPubPoolEntry (c.entries[k]!)) := by
            funext k; by_cases h1' : k ≠ c.posJ <;> by_cases h2' : k ≠ c.posK <;> simp [h1', h2']
          rw [hfeq]; exact hpar_le
        · intro k hk
          unfold descPrivIndices at hk
          have hlt : k < (jointShapes[c.shapeId]!).length := by
            have := List.mem_range.mp (List.mem_filter.mp hk).1
            rw [← hlen]; exact this
          refine ⟨hlt, ?_⟩
          have hsh_ok := hew_all c.shapeId (List.mem_range.mpr hsid_lt)
          have he_ok := List.all_eq_true.mp hsh_ok ((jointShapes[c.shapeId]!).get ⟨k, hlt⟩) (List.get_mem _ _)
          simp only [Bool.and_eq_true, decide_eq_true_eq] at he_ok
          exact he_ok.2
      · rw [dite_eq_right_of_eq_false (eq_false hsid2)] at hd; cases hd
    · rw [dite_eq_right_of_eq_false (eq_false h2)] at hd; cases hd

lemma c9aReqParPools_len (g : Pol) (inst : C9aReqInstr g) :
    (c9aReqParPools g inst).length ≤ 3 := by
  unfold c9aReqParPools
  cases hd : reqDescOf g inst with
  | none => simp
  | some d =>
    unfold descParPools
    simp only [List.length_map]
    exact (reqDescOf_valid hd).hpar_len

/-- Helper: embed `Word5 w` (`w ≤ 9`) into slot `s` at offset `0` if `w ≤ slotWidth s`,
    falling back to slot `1` (width 13 ≥ 9) for unreachable `(slot 0, width 8/9)` calls. -/
def embedReqSlot (side : Bool) (s : Slot) {w : ℕ} (hw9 : w ≤ 9) (u : Word5 w) :
    PartialWord CopyCoord :=
  if h : w ≤ slotWidth s then embedSlotPrefix side s h u
  else embedSlotPrefix side ⟨1, by omega⟩ (by show w ≤ 13; omega) u

lemma specCount_embedReqSlot (side : Bool) (s : Slot) {w : ℕ} (hw9 : w ≤ 9) (u : Word5 w) :
    specCount (embedReqSlot side s hw9 u) = specCount u := by
  unfold embedReqSlot; split_ifs <;> exact specCount_embedSlotPrefix _ _ _ _

lemma pwSeparated_embedReqSlot (side : Bool) (s : Slot) {w : ℕ} (hw9 : w ≤ 9)
    {u v : Word5 w} (h : PWSeparated u v) :
    PWSeparated (embedReqSlot side s hw9 u) (embedReqSlot side s hw9 v) := by
  unfold embedReqSlot; split_ifs <;> exact pwSeparated_embedSlotPrefix _ _ _ h

/-- Helper: embed all private entries of `d` into `CopyCoord.reqPriv side privSlot (0, 1, 2)`. -/
def embedPrivList (side : Bool) (privSlot : Slot) (d : ReqDesc) (hv : ValidReqDesc d)
    (u : ShapeWord (jointShapes[d.shapeId.val]!)) : List (PartialWord CopyCoord) :=
  (List.finRange (descPrivIndices d).length).map fun p =>
    let i := (descPrivIndices d).get p
    have hi := hv.hpriv_w i (List.get_mem _ _)
    embedReqPriv side privSlot ⟨p.val, lt_of_lt_of_le p.isLt hv.hpriv_len⟩ hi.2 (u ⟨i, hi.1⟩)

/-- Local `CopyCoord` partial word for `ShapeWord` `u` under valid `ReqDesc d`. -/
def embedDescLoc (side : Bool) (slot : Slot) (d : ReqDesc) (hv : ValidReqDesc d)
    (u : ShapeWord (jointShapes[d.shapeId.val]!)) : PartialWord CopyCoord :=
  let privSlot : Slot := if d.isCoupled then d.slotA else slot
  let locParts : List (PartialWord CopyCoord) :=
    if hc : d.isCoupled = true then
      [embedReqSlot side d.slotA hv.hposJ_w (u ⟨d.posJ, hv.hposJ⟩),
       embedReqSlot side d.slotB (hv.hposK_w hc) (u ⟨d.posK, (hv.hposK hc).1⟩)]
    else
      [embedReqSlot side slot hv.hposJ_w (u ⟨d.posJ, hv.hposJ⟩)]
  mergePWList (locParts ++ embedPrivList side privSlot d hv u)

lemma embedDescLoc_pieces_disjoint (side : Bool) (slot : Slot) (d : ReqDesc) (hv : ValidReqDesc d)
    (u : ShapeWord (jointShapes[d.shapeId.val]!)) :
    let privSlot : Slot := if d.isCoupled then d.slotA else slot
    let locParts : List (PartialWord CopyCoord) :=
      if hc : d.isCoupled = true then
        [embedReqSlot side d.slotA hv.hposJ_w (u ⟨d.posJ, hv.hposJ⟩),
         embedReqSlot side d.slotB (hv.hposK_w hc) (u ⟨d.posK, (hv.hposK hc).1⟩)]
      else
        [embedReqSlot side slot hv.hposJ_w (u ⟨d.posJ, hv.hposJ⟩)]
    (locParts ++ embedPrivList side privSlot d hv u).Pairwise SupportDisjoint := by
  intro privSlot locParts
  have hslot_priv : ∀ (s1 s2 : Slot) (w1 : ℕ) (hw1 : w1 ≤ 9) (u1 : Word5 w1)
      (p : Fin 3) (w2 : ℕ) (hw2 : w2 ≤ 15) (u2 : Word5 w2),
      SupportDisjoint (embedReqSlot side s1 hw1 u1) (embedReqPriv side s2 p hw2 u2) := by
    intro s1 s2 w1 hw1 u1 p w2 hw2 u2 c
    cases c with
    | slot _ _ _ _ => right; rfl
    | reqPriv _ _ _ _ _ => left; unfold embedReqSlot; split_ifs <;> rfl
    | closedPriv _ _ _ _ => right; rfl
  have hpriv_pw : (embedPrivList side privSlot d hv u).Pairwise SupportDisjoint := by
    unfold embedPrivList
    rw [List.pairwise_map]
    refine (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange _)).imp ?_
    intro p1 p2 hne c
    cases c with
    | slot _ _ _ _ => left; rfl
    | closedPriv _ _ _ _ => left; rfl
    | reqPriv b s p g j =>
      by_cases hp : p = ⟨p1.val, lt_of_lt_of_le p1.isLt hv.hpriv_len⟩
      · right; subst hp
        have hne' : (⟨p1.val, lt_of_lt_of_le p1.isLt hv.hpriv_len⟩ : Fin 3) ≠
            ⟨p2.val, lt_of_lt_of_le p2.isLt hv.hpriv_len⟩ :=
          fun h => hne (Fin.ext (congrArg (Fin.val (n := 3)) h))
        simp [embedReqPriv, hne']
      · left; simp [embedReqPriv, hp]
  have hloc_pw : locParts.Pairwise SupportDisjoint := by
    unfold locParts
    split_ifs with hc
    · refine List.Pairwise.cons ?_ (List.Pairwise.cons (fun _ h => by cases h) .nil)
      intro x hx c
      simp only [List.mem_singleton] at hx; rw [hx]
      have hsl := hv.hslots hc
      rcases hsl with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
        · have hwA : entryWidth ((jointShapes[d.shapeId.val]!).get ⟨d.posJ, hv.hposJ⟩) ≤ slotWidth d.slotA :=
            le_trans hv.hposJ_w (by rw [hA]; simp [slotWidth])
          have hwB : entryWidth ((jointShapes[d.shapeId.val]!).get ⟨d.posK, (hv.hposK hc).1⟩) ≤ slotWidth d.slotB :=
            le_trans (hv.hposK_w hc) (by rw [hB]; simp [slotWidth])
          have hneAB : d.slotA ≠ d.slotB := by intro e; rw [hA, hB] at e; cases e
          simp only [embedReqSlot, hwA, hwB, ↓reduceDIte]
          cases c with
          | reqPriv _ _ _ _ _ => left; rfl
          | closedPriv _ _ _ _ => left; rfl
          | slot b s g j =>
            by_cases hs : s = d.slotA
            · right; subst hs; simp [embedSlotPrefix, hneAB]
            · left; simp [embedSlotPrefix, hs]
    · exact List.pairwise_singleton _ _
  rw [List.pairwise_append]
  refine ⟨hloc_pw, hpriv_pw, ?_⟩
  intro x hx y hy
  unfold embedPrivList at hy
  rw [List.mem_map] at hy
  rcases hy with ⟨p, _, hy_eq⟩
  rw [← hy_eq]
  unfold locParts at hx
  split_ifs at hx with hc
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx_eq | hx_eq
    · rw [hx_eq]; exact hslot_priv _ _ _ _ _ _ _ _ _
    · rw [hx_eq]; exact hslot_priv _ _ _ _ _ _ _ _ _
  · simp only [List.mem_singleton] at hx
    rw [hx]; exact hslot_priv _ _ _ _ _ _ _ _ _

/-- Embed a `ShapeWord` of `d` into a `JointWord (descParPools d)`. -/
def embedDescJoint (side : Bool) (slot : Slot) (d : ReqDesc) (hv : ValidReqDesc d)
    (u : ShapeWord (jointShapes[d.shapeId.val]!)) :
    JointWord (descParPools d) where
  loc := embedDescLoc side slot d hv u
  par idx :=
    let i := (descParIndices d).get (idx.cast (by simp [descParPools]))
    have hi_mem : i ∈ descParIndices d := List.get_mem _ _
    have hi_lt : i < (jointShapes[d.shapeId.val]!).length := by
      have := List.mem_range.mp (List.mem_filter.mp hi_mem).1; rw [← hv.hlen]; exact this
    have hi_pub : isPubPoolEntry (d.entries[i]!) = true := by
      have hf := (List.mem_filter.mp hi_mem).2
      simp only [Bool.and_eq_true] at hf; exact hf.2
    have hweq : entryWidth ((jointShapes[d.shapeId.val]!).get ⟨i, hi_lt⟩) =
        poolWidth ((descParPools d).get idx) := by
      rw [← hv.hwidths ⟨i, hi_lt⟩, List.get_eq_getElem]
      have hidx_lt : idx.val < (descParIndices d).length := by simpa [descParPools] using idx.isLt
      have hpool_eq_elem : (descParPools d)[idx.val] = poolOfEntry (d.entries[i]!) := by
        change ((descParIndices d).map _)[idx.val]'(by simp [hidx_lt]) = _
        rw [List.getElem_map]; rfl
      rw [hpool_eq_elem, poolWidth_poolOfEntry hi_pub]
    castWord5 hweq (u ⟨i, hi_lt⟩)

/-- Every index `k : Fin sh.length` belongs to EXACTLY ONE of: local (`posJ` / `posK`), private, or parent! -/
lemma desc_indices_partition (d : ReqDesc) (hv : ValidReqDesc d) :
    let locIdx : List ℕ := if d.isCoupled then [d.posJ, d.posK] else [d.posJ]
    (locIdx ++ descPrivIndices d ++ descParIndices d).Perm (List.range (jointShapes[d.shapeId.val]!).length) := by
  intro locIdx
  have hnodup_all : (locIdx ++ descPrivIndices d ++ descParIndices d).Nodup := by
    have hnd_loc : locIdx.Nodup := by
      unfold locIdx; split_ifs with hc
      · simp [(hv.hposK hc).2]
      · simp
    have hnd_priv : (descPrivIndices d).Nodup := (List.nodup_range).filter _
    have hnd_par : (descParIndices d).Nodup := (List.nodup_range).filter _
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hnd_loc, hnd_priv, ?_⟩, hnd_par, ?_⟩
    · intro x hx y hy heq; subst heq
      have hgt : 19 ≤ d.entries[x]! ∧ d.entries[x]! ≤ 48 := of_decide_eq_true (List.mem_filter.mp hy).2
      unfold locIdx at hx; split_ifs at hx with hc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · have := hv.hposJ_le18; omega
        · have := (hv.hposK_le18 hc).2; omega
      · simp only [List.mem_singleton] at hx; subst hx
        have := hv.hposJ_le18; omega
    · intro x hx y hy heq; subst heq
      have hf := (List.mem_filter.mp hy).2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
      rw [List.mem_append] at hx
      rcases hx with hl | hp
      · unfold locIdx at hl; split_ifs at hl with hc
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · exact hf.1.1 rfl
          · simp only [hc, ↓reduceIte, decide_eq_true_eq] at hf; exact hf.1.2 rfl
        · simp only [List.mem_singleton] at hl; exact hf.1.1 hl
      · have hgt : 19 ≤ d.entries[x]! ∧ d.entries[x]! ≤ 48 := of_decide_eq_true (List.mem_filter.mp hp).2
        have hpub := hf.2; unfold isPubPoolEntry at hpub; rw [decide_eq_true_eq] at hpub
        omega
  apply (List.perm_ext_iff_of_nodup hnodup_all List.nodup_range).mpr
  intro k
  simp only [List.mem_append, List.mem_range]
  have hlen := hv.hlen
  constructor
  · rintro ((hl | hp) | hpa)
    · unfold locIdx at hl; split_ifs at hl with hc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl; exact hv.hposJ; exact (hv.hposK hc).1
      · simp only [List.mem_singleton] at hl; subst hl; exact hv.hposJ
    · have := List.mem_range.mp (List.mem_filter.mp hp).1; omega
    · have := List.mem_range.mp (List.mem_filter.mp hpa).1; omega
  · intro hk
    by_cases hJ : k = d.posJ
    · left; left; unfold locIdx; split_ifs <;> simp [hJ]
    · by_cases hK : d.isCoupled = true ∧ k = d.posK
      · left; left; unfold locIdx; simp [hK.1, hK.2]
      · have hent := hv.hentries ⟨k, hk⟩
        simp only [hJ, ↓reduceIte] at hent
        rcases hent with hpub | h19
        · right; unfold descParIndices
          rw [List.mem_filter, List.mem_range]
          refine ⟨by omega, ?_⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨hJ, ?_⟩, hpub⟩
          split_ifs with hc
          · simp only [decide_eq_true_eq]; intro heq; exact hK ⟨hc, heq⟩
          · rfl
        · left; right; unfold descPrivIndices
          rw [List.mem_filter, List.mem_range]
          exact ⟨by omega, decide_eq_true h19⟩

lemma jointSpecCount_embedDescJoint (side : Bool) (slot : Slot) (d : ReqDesc) (hv : ValidReqDesc d)
    (u : ShapeWord (jointShapes[d.shapeId.val]!)) :
    jointSpecCount (embedDescJoint side slot d hv u) = shapeSpecCount u := by
  unfold jointSpecCount embedDescJoint embedDescLoc
  dsimp only
  rw [specCount_mergePWList (embedDescLoc_pieces_disjoint side slot d hv u)]
  let f : ℕ → ℕ := fun i =>
    if hi : i < (jointShapes[d.shapeId.val]!).length then specCount (u ⟨i, hi⟩) else 0
  have hloc_sum :
      ((if hc : d.isCoupled = true then
          [embedReqSlot side d.slotA hv.hposJ_w (u ⟨d.posJ, hv.hposJ⟩),
           embedReqSlot side d.slotB (hv.hposK_w hc) (u ⟨d.posK, (hv.hposK hc).1⟩)]
        else
          [embedReqSlot side slot hv.hposJ_w (u ⟨d.posJ, hv.hposJ⟩)]).map specCount).sum =
      ((if d.isCoupled then [d.posJ, d.posK] else [d.posJ]).map f).sum := by
    split_ifs with hc
    · simp [f, hv.hposJ, (hv.hposK hc).1, specCount_embedReqSlot]
    · simp [f, hv.hposJ, specCount_embedReqSlot]
  have hpriv_sum :
      ((embedPrivList side (if d.isCoupled then d.slotA else slot) d hv u).map specCount).sum =
      ((descPrivIndices d).map f).sum := by
    unfold embedPrivList
    rw [List.map_map]
    have hmap : (List.finRange (descPrivIndices d).length).map
        (specCount ∘ fun p =>
          embedReqPriv side (if d.isCoupled then d.slotA else slot)
            ⟨p.val, lt_of_lt_of_le p.isLt hv.hpriv_len⟩
            (hv.hpriv_w ((descPrivIndices d).get p) (List.get_mem _ _)).2
            (u ⟨(descPrivIndices d).get p, (hv.hpriv_w ((descPrivIndices d).get p) (List.get_mem _ _)).1⟩)) =
        (descPrivIndices d).map f := by
      apply List.ext_getElem
      · simp
      · intro k h1 h2
        simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply,
          specCount_embedReqPriv]
        have hlt : (descPrivIndices d)[k]'(by simp at h2; exact h2) < (jointShapes[d.shapeId.val]!).length :=
          (hv.hpriv_w ((descPrivIndices d)[k]'(by simp at h2; exact h2)) (List.getElem_mem _)).1
        dsimp only [f]
        rw [dite_eq_left_of_eq_true (eq_true hlt)]
        rfl
    rw [hmap]
  have hpar_sum :
      (∑ idx : Fin (descParPools d).length,
        specCount ((embedDescJoint side slot d hv u).par idx)) =
      ((descParIndices d).map f).sum := by
    dsimp only [embedDescJoint]
    simp_rw [specCount_castWord5]
    rw [Fin.sum_univ_def]
    congr 1
    apply List.ext_getElem
    · simp [descParPools]
    · intro k h1 h2
      simp only [List.getElem_map]
      have hlen := hv.hlen
      have hlt : (descParIndices d)[k]'(by simp at h2; exact h2) < (jointShapes[d.shapeId.val]!).length := by
        have hm : (descParIndices d)[k]'(by simp at h2; exact h2) ∈ descParIndices d := List.getElem_mem _
        have := List.mem_range.mp (List.mem_filter.mp hm).1; omega
      dsimp only [f]
      rw [dite_eq_left_of_eq_true (eq_true hlt)]
      exact congrArg (fun x => specCount (u x)) (Fin.ext (by simp [List.get_eq_getElem]))
  dsimp only [embedDescJoint] at hpar_sum
  rw [List.map_append, List.sum_append, hloc_sum, hpriv_sum, hpar_sum]
  rw [← List.sum_append, ← List.map_append, ← List.sum_append, ← List.map_append]
  rw [(desc_indices_partition d hv).map f |>.sum_eq]
  unfold shapeSpecCount
  rw [Fin.sum_univ_def]
  apply congrArg List.sum
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have hlt : k < (jointShapes[d.shapeId.val]!).length := by simp at h1; exact h1
    dsimp only [f]
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    have hidx_eq : (List.finRange (jointShapes[d.shapeId.val]!).length)[k]'(by simp at h2 ⊢; exact h2) = ⟨k, hlt⟩ :=
      Fin.ext (by simp)
    rw [hidx_eq]

lemma jointSeparated_embedDescJoint (side : Bool) (slot : Slot) (d : ReqDesc) (hv : ValidReqDesc d)
    {u v : ShapeWord (jointShapes[d.shapeId.val]!)} (h : ShapeSep u v) :
    JointSeparated (embedDescJoint side slot d hv u) (embedDescJoint side slot d hv v) := by
  rcases h with ⟨idx, hsep⟩
  have hmem : idx.val ∈ (if d.isCoupled then [d.posJ, d.posK] else [d.posJ]) ++
      descPrivIndices d ++ descParIndices d :=
    (desc_indices_partition d hv).mem_iff.mpr (List.mem_range.mpr idx.isLt)
  simp only [List.mem_append] at hmem
  have hloc_lift : ∀ {us vs : List (PartialWord CopyCoord)} {p q : PartialWord CopyCoord},
      us.Pairwise SupportDisjoint → vs.Pairwise SupportDisjoint →
      p ∈ us → q ∈ vs → PWSeparated p q →
      PWSeparated (mergePWList us) (mergePWList vs) := by
    intro us vs p q hu hv' hp hq ⟨c, a, b, ha, hb, hna⟩
    exact ⟨c, a, b, mergePWList_eq_of_mem hu hp ha, mergePWList_eq_of_mem hv' hq hb, hna⟩
  have hd_u := embedDescLoc_pieces_disjoint side slot d hv u
  have hd_v := embedDescLoc_pieces_disjoint side slot d hv v
  dsimp only at hd_u hd_v
  rcases hmem with (hl | hp) | hpa
  · left
    unfold embedDescJoint embedDescLoc
    dsimp only
    split_ifs at hl with hc
    · simp only [hc, ↓reduceDIte] at hd_u hd_v ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with hJ | hK
      · have hi : idx = ⟨d.posJ, hv.hposJ⟩ := Fin.ext hJ; subst hi
        exact hloc_lift hd_u hd_v (by simp) (by simp) (pwSeparated_embedReqSlot side d.slotA hv.hposJ_w hsep)
      · have hi : idx = ⟨d.posK, (hv.hposK hc).1⟩ := Fin.ext hK; subst hi
        exact hloc_lift hd_u hd_v (by simp) (by simp) (pwSeparated_embedReqSlot side d.slotB (hv.hposK_w hc) hsep)
    · simp only [dite_eq_right_of_eq_false (eq_false hc)] at hd_u hd_v ⊢
      simp only [List.mem_singleton] at hl
      have hi : idx = ⟨d.posJ, hv.hposJ⟩ := Fin.ext hl; subst hi
      exact hloc_lift hd_u hd_v (by simp) (by simp) (pwSeparated_embedReqSlot side slot hv.hposJ_w hsep)
  · left
    unfold embedDescJoint embedDescLoc
    dsimp only
    rw [List.mem_iff_get] at hp
    rcases hp with ⟨p, hp_eq⟩
    have hi : idx = ⟨(descPrivIndices d).get p, (hv.hpriv_w ((descPrivIndices d).get p) (List.get_mem _ _)).1⟩ :=
      Fin.ext hp_eq.symm
    subst hi
    have hm_u : embedReqPriv side (if d.isCoupled then d.slotA else slot)
        ⟨p.val, lt_of_lt_of_le p.isLt hv.hpriv_len⟩
        (hv.hpriv_w ((descPrivIndices d).get p) (List.get_mem _ _)).2
        (u ⟨(descPrivIndices d).get p, (hv.hpriv_w ((descPrivIndices d).get p) (List.get_mem _ _)).1⟩) ∈
        embedPrivList side (if d.isCoupled then d.slotA else slot) d hv u := by
      unfold embedPrivList; exact List.mem_map.mpr ⟨p, List.mem_finRange p, rfl⟩
    have hm_v : embedReqPriv side (if d.isCoupled then d.slotA else slot)
        ⟨p.val, lt_of_lt_of_le p.isLt hv.hpriv_len⟩
        (hv.hpriv_w ((descPrivIndices d).get p) (List.get_mem _ _)).2
        (v ⟨(descPrivIndices d).get p, (hv.hpriv_w ((descPrivIndices d).get p) (List.get_mem _ _)).1⟩) ∈
        embedPrivList side (if d.isCoupled then d.slotA else slot) d hv v := by
      unfold embedPrivList; exact List.mem_map.mpr ⟨p, List.mem_finRange p, rfl⟩
    exact hloc_lift hd_u hd_v (List.mem_append_right _ hm_u) (List.mem_append_right _ hm_v)
      (pwSeparated_embedReqPriv _ _ _ _ hsep)
  · right
    rw [List.mem_iff_get] at hpa
    rcases hpa with ⟨p, hp_eq⟩
    refine ⟨p.cast (by simp [descParPools]), ?_⟩
    unfold embedDescJoint
    dsimp only
    have hi : idx = ⟨(descParIndices d).get p, by
        have := List.mem_range.mp (List.mem_filter.mp (List.get_mem _ p)).1; rw [← hv.hlen]; exact this⟩ :=
      Fin.ext hp_eq.symm
    subst hi
    exact pwSeparated_castWord5 _ hsep

/-! ### Defining `c9aJointWords`, `c9aJointKind`, `c9aJointParRoles` (`Option Role`), and `c9aJointClassWt` -/

/-- Kind (`0 = P` / `P*`, `1 = Q` / `QP`, `2 = QQ`) of a `ShapeWord` under `d`. -/
def descKindOfRoles (d : ReqDesc) (roles : List (Option Bool)) : Fin 3 :=
  if d.isCoupled then
    if roles[d.posJ]! != some true then ⟨0, by omega⟩
    else if roles[d.posK]! != some true then ⟨1, by omega⟩
    else ⟨2, by omega⟩
  else
    if roles[d.posJ]! == some true then ⟨1, by omega⟩ else ⟨0, by omega⟩

/-- Parent roles tuple (`Option Role`, with `none` = `*`-omission) extracted from `roles`. -/
def descParRolesOfRoles (d : ReqDesc) (roles : List (Option Bool)) :
    Fin (descParPools d).length → Option Role :=
  fun idx => roles[(descParIndices d).get (idx.cast (by simp [descParPools]))]!

/-- Exact polynomial for `(d, kind, parRoles)` summed over matching role profiles in `allShapeTables`. -/
def descClassPoly (d : ReqDesc) (c : Fin 3)
    (parRoles : Fin (descParPools d).length → Option Role) : Poly :=
  let tbl := allShapeTables[d.shapeId.val]!
  tbl.foldr (fun (rs, p) acc =>
    if descKindOfRoles d rs == c &&
       (List.finRange _).all (fun idx => descParRolesOfRoles d rs idx == parRoles idx) then
      polyAdd p acc
    else acc) []

/-- Exact joint code `c9aJointWords side slot g inst : Finset (JointWord (c9aReqParPools g inst))`. -/
noncomputable def c9aJointWords (side : Bool) (slot : Slot) (g : Pol) (inst : C9aReqInstr g) :
    Finset (JointWord (c9aReqParPools g inst)) :=
  open scoped Classical in
  match hd : reqDescOf g inst with
  | none => ∅
  | some d =>
    have hpool_eq : descParPools d = c9aReqParPools g inst := by
      unfold c9aReqParPools; rw [hd]
    hpool_eq ▸ ((shape_codes_exist d.shapeId).choose.image
      (embedDescJoint side slot d (reqDescOf_valid hd)))

/-- Classification `c9aJointKind` via inverse lookup in `(shape_codes_exist d.shapeId).choose`. -/
noncomputable def c9aJointKind (side : Bool) (slot : Slot) {g : Pol} {inst : C9aReqInstr g}
    (w : JointWord (c9aReqParPools g inst)) : Fin 3 :=
  open scoped Classical in
  match hd : reqDescOf g inst with
  | none => ⟨0, by omega⟩
  | some d =>
    have hpool_eq : descParPools d = c9aReqParPools g inst := by
      unfold c9aReqParPools; rw [hd]
    let w' := hpool_eq.symm ▸ w
    if hex : ∃ u ∈ (shape_codes_exist d.shapeId).choose,
        embedDescJoint side slot d (reqDescOf_valid hd) u = w' then
      descKindOfRoles d (shapeRoles hex.choose)
    else ⟨0, by omega⟩

/-- Parent roles classification `c9aJointParRoles` (`Option Role`). -/
noncomputable def c9aJointParRoles (side : Bool) (slot : Slot) {g : Pol} {inst : C9aReqInstr g}
    (w : JointWord (c9aReqParPools g inst)) : Fin (c9aReqParPools g inst).length → Option Role :=
  open scoped Classical in
  match hd : reqDescOf g inst with
  | none => fun _ => none
  | some d =>
    have hpool_eq : descParPools d = c9aReqParPools g inst := by
      unfold c9aReqParPools; rw [hd]
    let w' := hpool_eq.symm ▸ w
    if hex : ∃ u ∈ (shape_codes_exist d.shapeId).choose,
        embedDescJoint side slot d (reqDescOf_valid hd) u = w' then
      fun idx => descParRolesOfRoles d (shapeRoles hex.choose) (idx.cast (congrArg List.length hpool_eq.symm))
    else fun _ => none

/-- Slot-translation invariant class polynomial & weight `c9aJointClassWt`. -/
def c9aJointClassPoly (g : Pol) (inst : C9aReqInstr g)
    (c : Fin 3) (parRoles : Fin (c9aReqParPools g inst).length → Option Role) : Poly :=
  match hd : reqDescOf g inst with
  | none => []
  | some d =>
    have hpool_eq : descParPools d = c9aReqParPools g inst := by
      unfold c9aReqParPools; rw [hd]
    descClassPoly d c (fun idx => parRoles (idx.cast (congrArg List.length hpool_eq)))

noncomputable def c9aJointClassWt (t : ℝ) (g : Pol) (inst : C9aReqInstr g)
    (c : Fin 3) (parRoles : Fin (c9aReqParPools g inst).length → Option Role) : ℝ :=
  polyEval t (c9aJointClassPoly g inst c parRoles)

/-! ### Dependent-Match Reduction Lemmas -/

lemma c9aJointWords_of_some {side : Bool} {slot : Slot} {g : Pol} {inst : C9aReqInstr g}
    {d : ReqDesc} (hd : reqDescOf g inst = some d) :
    c9aJointWords side slot g inst =
      (show descParPools d = c9aReqParPools g inst by unfold c9aReqParPools; rw [hd]) ▸
      ((shape_codes_exist d.shapeId).choose.image
        (embedDescJoint side slot d (reqDescOf_valid hd))) := by
  open scoped Classical in
  unfold c9aJointWords
  split
  · rename_i hn; rw [hd] at hn; cases hn
  · rename_i d' hd'; rw [hd] at hd'; injection hd' with heq; subst heq; rfl

lemma c9aJointKind_of_some {side : Bool} {slot : Slot} {g : Pol} {inst : C9aReqInstr g}
    {d : ReqDesc} (hd : reqDescOf g inst = some d)
    (w : JointWord (c9aReqParPools g inst)) :
    let hpool_eq : descParPools d = c9aReqParPools g inst := by unfold c9aReqParPools; rw [hd]
    c9aJointKind side slot w =
      (open scoped Classical in
        if hex : ∃ u ∈ (shape_codes_exist d.shapeId).choose,
            embedDescJoint side slot d (reqDescOf_valid hd) u = (hpool_eq.symm ▸ w) then
          descKindOfRoles d (shapeRoles hex.choose)
        else ⟨0, by omega⟩) := by
  open scoped Classical in
  unfold c9aJointKind
  split
  · rename_i hn; rw [hd] at hn; cases hn
  · rename_i d' hd'; rw [hd] at hd'; injection hd' with heq; subst heq; rfl

lemma c9aJointParRoles_of_some {side : Bool} {slot : Slot} {g : Pol} {inst : C9aReqInstr g}
    {d : ReqDesc} (hd : reqDescOf g inst = some d)
    (w : JointWord (c9aReqParPools g inst)) :
    let hpool_eq : descParPools d = c9aReqParPools g inst := by unfold c9aReqParPools; rw [hd]
    c9aJointParRoles side slot w =
      (open scoped Classical in
        if hex : ∃ u ∈ (shape_codes_exist d.shapeId).choose,
            embedDescJoint side slot d (reqDescOf_valid hd) u = (hpool_eq.symm ▸ w) then
          fun idx => descParRolesOfRoles d (shapeRoles hex.choose) (idx.cast (congrArg List.length hpool_eq.symm))
        else fun _ => none) := by
  open scoped Classical in
  unfold c9aJointParRoles
  split
  · rename_i hn; rw [hd] at hn; cases hn
  · rename_i d' hd'; rw [hd] at hd'; injection hd' with heq; subst heq; rfl

/-! ### Verification of ALL `BilateralSystem` Joint-Word Axioms -/

lemma c9aJointWords_sep (side : Bool) (slot : Slot) (g : Pol) (inst : C9aReqInstr g) :
    ∀ u ∈ c9aJointWords side slot g inst, ∀ v ∈ c9aJointWords side slot g inst,
      u ≠ v → JointSeparated u v := by
  open scoped Classical in
  unfold c9aJointWords
  split
  · intro _ h; cases h
  · rename_i d hd
    have hpool_eq : descParPools d = c9aReqParPools g inst := by
      unfold c9aReqParPools; rw [hd]
    have hstep : ∀ (P : List Pool) (heq : descParPools d = P),
        ∀ x ∈ (heq ▸ ((shape_codes_exist d.shapeId).choose.image
            (embedDescJoint side slot d (reqDescOf_valid hd))) : Finset (JointWord P)),
        ∀ y ∈ (heq ▸ ((shape_codes_exist d.shapeId).choose.image
            (embedDescJoint side slot d (reqDescOf_valid hd))) : Finset (JointWord P)),
        x ≠ y → JointSeparated x y := by
      intro P heq; subst heq
      intro x hx y hy hne
      rw [Finset.mem_image] at hx hy
      rcases hx with ⟨u, hu, rfl⟩; rcases hy with ⟨v, hv, rfl⟩
      exact jointSeparated_embedDescJoint side slot d (reqDescOf_valid hd)
        ((shape_codes_exist d.shapeId).choose_spec.1 u hu v hv fun e => hne (by subst e; rfl))
    exact hstep (c9aReqParPools g inst) hpool_eq

lemma c9aJointWords_side (side : Bool) (slot : Slot) (g : Pol) (inst : C9aReqInstr g) :
    ∀ w ∈ c9aJointWords side slot g inst,
      ∀ c : CopyCoord, (w.loc c).isSome → c.side = side := by
  open scoped Classical in
  unfold c9aJointWords
  split
  · intro _ h; cases h
  · rename_i d hd
    have hpool_eq : descParPools d = c9aReqParPools g inst := by
      unfold c9aReqParPools; rw [hd]
    have hreq_side : ∀ (s : Slot) {w : ℕ} (hw : w ≤ 9) (u : Word5 w) (c' : CopyCoord),
        (embedReqSlot side s hw u c').isSome = true → c'.side = side := by
      intro s w hw u c' hc'
      have hpre : ∀ (s0 : Slot) (h0 : w ≤ slotWidth s0),
          (embedSlotPrefix side s0 h0 u c').isSome = true → c'.side = side := by
        intro s0 h0 h1
        cases c' with
        | slot b sl g j =>
          dsimp only [embedSlotPrefix] at h1
          split_ifs at h1 with hcnd
          · exact hcnd.1
          · simp at h1
        | reqPriv _ _ _ _ _ => simp [embedSlotPrefix] at h1
        | closedPriv _ _ _ _ => simp [embedSlotPrefix] at h1
      unfold embedReqSlot at hc'
      split_ifs at hc' with hfit
      · exact hpre s hfit hc'
      · exact hpre ⟨1, by omega⟩ (by show w ≤ 13; omega) hc'
    have hpriv_side : ∀ (s : Slot) (p : Fin 3) {w : ℕ} (hw : w ≤ 15) (u : Word5 w) (c' : CopyCoord),
        (embedReqPriv side s p hw u c').isSome = true → c'.side = side := by
      intro s p w hw u c' hc'
      cases c' with
      | reqPriv b sl p' g j =>
        dsimp only [embedReqPriv] at hc'
        split_ifs at hc' with hcnd
        · exact hcnd.1
        · simp at hc'
      | slot _ _ _ _ => simp [embedReqPriv] at hc'
      | closedPriv _ _ _ _ => simp [embedReqPriv] at hc'
    have hstep : ∀ (P : List Pool) (heq : descParPools d = P),
        ∀ x ∈ (heq ▸ ((shape_codes_exist d.shapeId).choose.image
            (embedDescJoint side slot d (reqDescOf_valid hd))) : Finset (JointWord P)),
        ∀ c : CopyCoord, (x.loc c).isSome → c.side = side := by
      intro P heq; subst heq
      intro x hx c hc
      rw [Finset.mem_image] at hx
      rcases hx with ⟨u, _, rfl⟩
      have hmem : ∀ (ws : List (PartialWord CopyCoord)),
          (∀ w ∈ ws, ∀ c, (w c).isSome = true → c.side = side) →
          (mergePWList ws c).isSome = true → c.side = side := by
        intro ws
        induction ws with
        | nil => intro _ h0; simp [mergePWList, emptyPW] at h0
        | cons w ws ih =>
          intro hall h0
          simp only [mergePWList, mergePW_isSome_iff] at h0
          rcases h0 with h1 | h2
          · exact hall w List.mem_cons_self c h1
          · exact ih (fun y hy => hall y (List.mem_cons_of_mem _ hy)) h2
      apply hmem _ _ hc
      intro w hw c' hc'
      rw [List.mem_append] at hw
      rcases hw with hl | hp
      · split_ifs at hl with hcp
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with hl_eq | hl_eq
          · rw [hl_eq] at hc'; exact hreq_side _ _ _ c' hc'
          · rw [hl_eq] at hc'; exact hreq_side _ _ _ c' hc'
        · simp only [List.mem_singleton] at hl
          rw [hl] at hc'; exact hreq_side _ _ _ c' hc'
      · unfold embedPrivList at hp; rw [List.mem_map] at hp
        rcases hp with ⟨p, _, hp_eq⟩
        rw [← hp_eq] at hc'
        exact hpriv_side _ _ _ _ c' hc'
    exact hstep (c9aReqParPools g inst) hpool_eq

lemma c9aJointWords_parRole (side : Bool) (slot : Slot) (g : Pol) (inst : C9aReqInstr g) :
    ∀ w ∈ c9aJointWords side slot g inst,
      ∀ idx : Fin (c9aReqParPools g inst).length, ∀ a : Role,
        c9aJointParRoles side slot w idx = some a →
        c9aHasRole ((c9aReqParPools g inst).get idx) a (w.par idx) := by
  open scoped Classical in
  unfold c9aJointWords
  split
  · intro _ h; cases h
  · rename_i d hd
    have hv := reqDescOf_valid hd
    have hpool_eq : descParPools d = c9aReqParPools g inst := by
      unfold c9aReqParPools; rw [hd]
    intro w hw idx a ha
    have hstep : ∀ (P : List Pool) (heq : descParPools d = P)
        (w : JointWord P),
        w ∈ (heq ▸ ((shape_codes_exist d.shapeId).choose.image
          (embedDescJoint side slot d hv)) : Finset (JointWord P)) →
        ∀ (idx : Fin P.length),
          let w' := heq.symm ▸ w
          ∃ u ∈ (shape_codes_exist d.shapeId).choose,
            embedDescJoint side slot d hv u = w' ∧
            (∀ u2 ∈ (shape_codes_exist d.shapeId).choose,
              embedDescJoint side slot d hv u2 = w' → u2 = u) ∧
            (descParRolesOfRoles d (shapeRoles u) (idx.cast (congrArg List.length heq.symm)) = some a →
              c9aHasRole (P.get idx) a (w.par idx)) := by
      intro P heq w hw' idx'
      subst heq
      rw [Finset.mem_image] at hw'
      rcases hw' with ⟨u, hu, rfl⟩
      refine ⟨u, hu, rfl, ?_, ?_⟩
      · intro u2 hu2 heq2
        by_contra hne
        exact jointSeparated_ne
          (jointSeparated_embedDescJoint side slot d hv
            ((shape_codes_exist d.shapeId).choose_spec.1 u2 hu2 u hu hne)) heq2
      · intro hr
        cases a with
        | false => trivial
        | true =>
          unfold descParRolesOfRoles at hr
          dsimp only [embedDescJoint]
          set i := (descParIndices d).get (idx'.cast (by simp [descParPools]))
          have hi_mem : i ∈ descParIndices d := List.get_mem _ _
          have hi_lt : i < (jointShapes[d.shapeId.val]!).length := by
            have := List.mem_range.mp (List.mem_filter.mp hi_mem).1; rw [← hv.hlen]; exact this
          simp only [Fin.cast_refl, id_eq] at hr
          apply c9aHasRole_true_of_mask
          rw [wordContactMask_castWord5]
          exact wordContactMask_of_shapeRoles_some_true u ⟨i, hi_lt⟩ hr
    obtain ⟨u, hu, hequ, huniq, hrole⟩ := hstep (c9aReqParPools g inst) hpool_eq w hw idx
    rw [c9aJointParRoles_of_some hd w] at ha
    have hex : ∃ u ∈ (shape_codes_exist d.shapeId).choose,
        embedDescJoint side slot d (reqDescOf_valid hd) u = (hpool_eq.symm ▸ w) := ⟨u, hu, hequ⟩
    rw [dite_eq_left_of_eq_true (eq_true hex)] at ha
    have hch : hex.choose = u := huniq hex.choose hex.choose_spec.1 hex.choose_spec.2
    rw [hch] at ha
    exact hrole ha

lemma c9aJointWords_parNone (side : Bool) (slot : Slot) (g : Pol) (inst : C9aReqInstr g) :
    ∀ w ∈ c9aJointWords side slot g inst,
      ∀ idx : Fin (c9aReqParPools g inst).length,
        c9aJointParRoles side slot w idx = none →
        w.par idx = emptyPW _ := by
  open scoped Classical in
  unfold c9aJointWords
  split
  · intro _ h; cases h
  · rename_i d hd
    have hv := reqDescOf_valid hd
    have hpool_eq : descParPools d = c9aReqParPools g inst := by
      unfold c9aReqParPools; rw [hd]
    intro w hw idx hnone
    have hstep : ∀ (P : List Pool) (heq : descParPools d = P)
        (w : JointWord P),
        w ∈ (heq ▸ ((shape_codes_exist d.shapeId).choose.image
          (embedDescJoint side slot d hv)) : Finset (JointWord P)) →
        ∀ (idx : Fin P.length),
          let w' := heq.symm ▸ w
          ∃ u ∈ (shape_codes_exist d.shapeId).choose,
            embedDescJoint side slot d hv u = w' ∧
            (∀ u2 ∈ (shape_codes_exist d.shapeId).choose,
              embedDescJoint side slot d hv u2 = w' → u2 = u) ∧
            (descParRolesOfRoles d (shapeRoles u) (idx.cast (congrArg List.length heq.symm)) = none →
              w.par idx = emptyPW _) := by
      intro P heq w hw' idx'
      subst heq
      rw [Finset.mem_image] at hw'
      rcases hw' with ⟨u, hu, rfl⟩
      refine ⟨u, hu, rfl, ?_, ?_⟩
      · intro u2 hu2 heq2
        by_contra hne
        exact jointSeparated_ne
          (jointSeparated_embedDescJoint side slot d hv
            ((shape_codes_exist d.shapeId).choose_spec.1 u2 hu2 u hu hne)) heq2
      · intro hr
        unfold descParRolesOfRoles at hr
        dsimp only [embedDescJoint]
        set i := (descParIndices d).get (idx'.cast (by simp [descParPools]))
        have hi_mem : i ∈ descParIndices d := List.get_mem _ _
        have hi_lt : i < (jointShapes[d.shapeId.val]!).length := by
          have := List.mem_range.mp (List.mem_filter.mp hi_mem).1; rw [← hv.hlen]; exact this
        have hsh_rng := hv.hpar_shape ⟨i, hi_lt⟩ hi_mem
        have hn18 : ¬ ((jointShapes[d.shapeId.val]!).get ⟨i, hi_lt⟩ > 18) := by omega
        have hn0 : ¬ ((jointShapes[d.shapeId.val]!).get ⟨i, hi_lt⟩ < 0) := by omega
        simp only [Fin.cast_refl, id_eq] at hr
        have hsc0 := specCount_zero_of_shapeRoles_none u ⟨i, hi_lt⟩ hn18 hn0 hr
        rw [eq_emptyPW_of_specCount_zero hsc0, castWord5_emptyPW]
    obtain ⟨u, hu, hequ, huniq, hemp⟩ := hstep (c9aReqParPools g inst) hpool_eq w hw idx
    rw [c9aJointParRoles_of_some hd w] at hnone
    have hex : ∃ u ∈ (shape_codes_exist d.shapeId).choose,
        embedDescJoint side slot d (reqDescOf_valid hd) u = (hpool_eq.symm ▸ w) := ⟨u, hu, hequ⟩
    rw [dite_eq_left_of_eq_true (eq_true hex)] at hnone
    have hch : hex.choose = u := huniq hex.choose hex.choose_spec.1 hex.choose_spec.2
    rw [hch] at hnone
    exact hemp hnone

lemma c9aJointClassWt_eq (t : ℝ) (ht : 0 < t) (side : Bool) (slot : Slot)
    (g : Pol) (inst : C9aReqInstr g) (c : Fin 3)
    (parRoles : Fin (c9aReqParPools g inst).length → Option Role) :
    c9aJointClassWt t g inst c parRoles =
      (open scoped Classical in
        ∑ w ∈ (c9aJointWords side slot g inst).filter
          (fun w => c9aJointKind side slot w = c ∧ c9aJointParRoles side slot w = parRoles),
          (t⁻¹) ^ (jointSpecCount w)) := by
  open scoped Classical in
  unfold c9aJointClassWt c9aJointClassPoly c9aJointWords
  split
  · simp [polyEval]
  · rename_i d hd
    have hv := reqDescOf_valid hd
    have hpool_eq : descParPools d = c9aReqParPools g inst := by
      unfold c9aReqParPools; rw [hd]
    let W := (shape_codes_exist d.shapeId).choose
    have hWsep := (shape_codes_exist d.shapeId).choose_spec.1
    have hWwt := (shape_codes_exist d.shapeId).choose_spec.2 t ht
    have hnodup_tbl : ((allShapeTables[d.shapeId.val]!).map Prod.fst).Nodup :=
      allShapeTables_nodup d.shapeId
    let predRoles (rs : List (Option Bool)) : Prop :=
      descKindOfRoles d rs = c ∧
      (∀ idx : Fin (descParPools d).length,
        descParRolesOfRoles d rs idx = parRoles (idx.cast (congrArg List.length hpool_eq)))
    have hcast_back_fn : ∀ (P : List Pool) (heq : descParPools d = P) (x : JointWord (descParPools d)),
        (heq.symm ▸ (heq ▸ x : JointWord P)) = x := fun _ heq _ => by subst heq; rfl
    have hcast_sc_fn : ∀ (P : List Pool) (heq : descParPools d = P) (x : JointWord (descParPools d)),
        jointSpecCount (heq ▸ x : JointWord P) = jointSpecCount x := fun _ heq _ => by subst heq; rfl
    have hcast_inj_fn : ∀ (P : List Pool) (heq : descParPools d = P) (x y : JointWord (descParPools d)),
        (heq ▸ x : JointWord P) = (heq ▸ y : JointWord P) → x = y := fun _ heq _ _ h => by subst heq; exact h
    have hcast_mem_fn : ∀ (P : List Pool) (heq : descParPools d = P) (S : Finset (JointWord (descParPools d)))
        (w : JointWord P),
        w ∈ (heq ▸ S : Finset (JointWord P)) ↔ ∃ x ∈ S, (heq ▸ x : JointWord P) = w := by
      intro P heq S w; subst heq; simp
    have hrhs_pull :
        (∑ w ∈ (hpool_eq ▸ (W.image (embedDescJoint side slot d hv))).filter
          (fun w => c9aJointKind side slot w = c ∧ c9aJointParRoles side slot w = parRoles),
          (t⁻¹) ^ (jointSpecCount w)) =
        ∑ u ∈ W.filter (fun u => predRoles (shapeRoles u)), (t⁻¹) ^ (shapeSpecCount u) := by
      have hinj : ∀ u ∈ W, ∀ v ∈ W,
          embedDescJoint side slot d hv u = embedDescJoint side slot d hv v → u = v := by
        intro u hu v hv' heq
        by_contra hne
        exact jointSeparated_ne (jointSeparated_embedDescJoint side slot d hv (hWsep u hu v hv' hne)) heq
      have hkind_u : ∀ u ∈ W,
          c9aJointKind side slot (hpool_eq ▸ embedDescJoint side slot d hv u) =
            descKindOfRoles d (shapeRoles u) := by
        intro u hu
        rw [c9aJointKind_of_some hd]
        have hcb := hcast_back_fn _ hpool_eq (embedDescJoint side slot d hv u)
        have hex : ∃ u' ∈ W, embedDescJoint side slot d hv u' =
            (hpool_eq.symm ▸ (hpool_eq ▸ embedDescJoint side slot d hv u)) := ⟨u, hu, hcb.symm⟩
        rw [dite_eq_left_of_eq_true (eq_true hex)]
        have hch : hex.choose = u := hinj hex.choose hex.choose_spec.1 u hu
          (hex.choose_spec.2.trans hcb)
        rw [hch]
      have hpar_u : ∀ u ∈ W,
          c9aJointParRoles side slot (hpool_eq ▸ embedDescJoint side slot d hv u) =
            fun idx => descParRolesOfRoles d (shapeRoles u) (idx.cast (congrArg List.length hpool_eq.symm)) := by
        intro u hu
        rw [c9aJointParRoles_of_some hd]
        have hcb := hcast_back_fn _ hpool_eq (embedDescJoint side slot d hv u)
        have hex : ∃ u' ∈ W, embedDescJoint side slot d hv u' =
            (hpool_eq.symm ▸ (hpool_eq ▸ embedDescJoint side slot d hv u)) := ⟨u, hu, hcb.symm⟩
        rw [dite_eq_left_of_eq_true (eq_true hex)]
        have hch : hex.choose = u := hinj hex.choose hex.choose_spec.1 u hu
          (hex.choose_spec.2.trans hcb)
        rw [hch]
      have hsc_u : ∀ u : ShapeWord (jointShapes[d.shapeId.val]!),
          jointSpecCount (hpool_eq ▸ embedDescJoint side slot d hv u) = shapeSpecCount u := by
        intro u
        rw [hcast_sc_fn _ hpool_eq, jointSpecCount_embedDescJoint]
      refine (Finset.sum_bij (fun u _ => (hpool_eq ▸ embedDescJoint side slot d hv u : JointWord (c9aReqParPools g inst)))
        ?_ ?_ ?_ ?_).symm
      · intro u hu
        rw [Finset.mem_filter] at hu ⊢
        refine ⟨?_, ?_, ?_⟩
        · exact (hcast_mem_fn _ hpool_eq _ _).mpr ⟨_, Finset.mem_image_of_mem _ hu.1, rfl⟩
        · rw [hkind_u u hu.1]; exact hu.2.1
        · rw [hpar_u u hu.1]; funext idx
          have h2 := hu.2.2 (idx.cast (congrArg List.length hpool_eq.symm))
          simpa using h2
      · intro u hu v hv' heq
        exact hinj u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv').1
          (hcast_inj_fn _ hpool_eq _ _ heq)
      · intro w hw
        rw [Finset.mem_filter] at hw
        rcases (hcast_mem_fn _ hpool_eq _ w).mp hw.1 with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        refine ⟨u, Finset.mem_filter.mpr ⟨hu, ?_, ?_⟩, rfl⟩
        · rw [← hkind_u u hu]; exact hw.2.1
        · intro idx
          have h2 := congrFun hw.2.2 (idx.cast (congrArg List.length hpool_eq))
          rw [hpar_u u hu] at h2
          simpa using h2
      · intro u _; rw [hsc_u]
    rw [hrhs_pull]
    have hmem_tbl_aux : ∀ {α : Type} (S : Finset α) (sr : α → List (Option Bool)) (sc : α → ℕ),
        (∀ roles, (open scoped Classical in ∑ u ∈ S.filter (fun u => sr u = roles), (t⁻¹) ^ sc u) =
          polyEval t (lookupShapePoly d.shapeId.val roles)) →
        ∀ u ∈ S, sr u ∈ (allShapeTables[d.shapeId.val]!).map Prod.fst := by
      intro α S sr sc hSwt u hu
      by_contra hnot
      have hfind : (allShapeTables[d.shapeId.val]!).find? (fun p => p.1 == sr u) = none := by
        rw [List.find?_eq_none]
        intro p hp hbeq
        exact hnot (List.mem_map.mpr ⟨p, hp, beq_iff_eq.mp hbeq⟩)
      have hzero := hSwt (sr u)
      unfold lookupShapePoly at hzero
      rw [hfind] at hzero
      simp only [polyEval] at hzero
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => pow_nonneg (inv_nonneg.mpr ht.le) _)).mp hzero
        u (Finset.mem_filter.mpr ⟨hu, rfl⟩)
      exact (pow_pos (inv_pos.mpr ht) (sc u)).ne' h0
    have hmem_tbl : ∀ u ∈ W, shapeRoles u ∈ (allShapeTables[d.shapeId.val]!).map Prod.fst :=
      hmem_tbl_aux W shapeRoles shapeSpecCount hWwt
    have hfold_eval : ∀ (l : List (List (Option Bool) × Poly)),
        (l.map Prod.fst).Nodup →
        (∀ p ∈ l, lookupShapePoly d.shapeId.val p.1 = p.2) →
        polyEval t (l.foldr (fun (rs, p) acc =>
          if descKindOfRoles d rs == c &&
             (List.finRange _).all (fun idx => descParRolesOfRoles d rs idx == parRoles (idx.cast (congrArg List.length hpool_eq))) then
            polyAdd p acc
          else acc) []) =
        ∑ rs ∈ (l.map Prod.fst).toFinset.filter predRoles,
          ∑ u ∈ W.filter (fun u => shapeRoles u = rs), (t⁻¹) ^ (shapeSpecCount u) := by
      intro l
      induction l with
      | nil => intro _ _; simp [polyEval]
      | cons hd_p tl ih =>
        rcases hd_p with ⟨rs, p⟩
        intro hnd hlook
        simp only [List.map_cons, List.nodup_cons] at hnd
        have htl := ih hnd.2 (fun q hq => hlook q (List.mem_cons_of_mem _ hq))
        simp only [List.foldr_cons]
        have hiff : (descKindOfRoles d rs == c &&
            (List.finRange _).all (fun idx => descParRolesOfRoles d rs idx ==
              parRoles (idx.cast (congrArg List.length hpool_eq)))) = true ↔ predRoles rs := by
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange,
            forall_true_left, predRoles]
        have hnotmem : rs ∉ (tl.map Prod.fst).toFinset := by
          rw [List.mem_toFinset]; exact hnd.1
        by_cases hpr : predRoles rs
        · simp only [hiff.mpr hpr, ↓reduceIte, polyEval_add, htl, List.map_cons,
            List.toFinset_cons, Finset.filter_insert, hpr]
          rw [Finset.sum_insert (fun hm => hnotmem (Finset.mem_filter.mp hm).1)]
          apply congrArg (· + _)
          have hp_eq : lookupShapePoly d.shapeId.val rs = p := hlook (rs, p) List.mem_cons_self
          rw [← hp_eq, ← hWwt rs]
        · have hf : (descKindOfRoles d rs == c &&
              (List.finRange _).all (fun idx => descParRolesOfRoles d rs idx ==
                parRoles (idx.cast (congrArg List.length hpool_eq)))) = false :=
            Bool.eq_false_iff.mpr fun h => hpr (hiff.mp h)
          simp only [hf, Bool.false_eq_true, ↓reduceIte, htl, List.map_cons,
            List.toFinset_cons, Finset.filter_insert, hpr]
    unfold descClassPoly
    rw [hfold_eval (allShapeTables[d.shapeId.val]!) hnodup_tbl]
    · rw [← Finset.sum_biUnion]
      · apply Finset.sum_congr _ (fun _ _ => rfl)
        ext u
        simp only [Finset.mem_biUnion, Finset.mem_filter, List.mem_toFinset]
        constructor
        · rintro ⟨rs, ⟨_, hpr⟩, hu, rfl⟩; exact ⟨hu, hpr⟩
        · rintro ⟨hu, hpr⟩; exact ⟨shapeRoles u, ⟨hmem_tbl u hu, hpr⟩, hu, rfl⟩
      · intro r1 _ r2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro u h1 h2
        rw [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    · intro p hp
      unfold lookupShapePoly
      have hfind : (allShapeTables[d.shapeId.val]!).find? (fun q => q.1 == p.1) = some p := by
        have aux : ∀ (l : List (List (Option Bool) × Poly)), (l.map Prod.fst).Nodup → p ∈ l →
            l.find? (fun q => q.1 == p.1) = some p := by
          intro l; induction l with
          | nil => intro _ hm; cases hm
          | cons q qs ihq =>
            intro hnd' hm
            simp only [List.map_cons, List.nodup_cons] at hnd'
            cases hm with
            | head => simp
            | tail _ hmem =>
              have hne : q.1 ≠ p.1 := fun e => hnd'.1 (e ▸ List.mem_map.mpr ⟨p, hmem, rfl⟩)
              simp [beq_false_of_ne hne, ihq hnd'.2 hmem]
        exact aux _ hnodup_tbl hp
      rw [hfind]

/-! ### Support & Q-Separation Lemmas for `BlocksProof.lean` -/

lemma c9aJointWords_ord_support {side : Bool} {slot : Slot} {g : Pol} {inst : C9aReqInstr g}
    {d : ReqDesc} (hd : reqDescOf g inst = some d) (hord : d.isCoupled = false)
    (hw_fit : entryWidth ((jointShapes[d.shapeId.val]!).get ⟨d.posJ, (reqDescOf_valid hd).hposJ⟩) ≤ slotWidth slot)
    {w : JointWord (c9aReqParPools g inst)} (hw : w ∈ c9aJointWords side slot g inst)
    {c : CopyCoord} (hc : (w.loc c).isSome = true) :
    (∃ g' j, c = .slot side slot g' j ∧
      g'.val < entryWidth ((jointShapes[d.shapeId.val]!).get ⟨d.posJ, (reqDescOf_valid hd).hposJ⟩)) ∨
    (∃ p g' j, c = .reqPriv side slot p g' j) := by
  open scoped Classical in
  rw [c9aJointWords_of_some hd] at hw
  have hv := reqDescOf_valid hd
  have hpool_eq : descParPools d = c9aReqParPools g inst := by
    unfold c9aReqParPools; rw [hd]
  have hu_ex : ∃ u ∈ (shape_codes_exist d.shapeId).choose,
      w.loc = embedDescLoc side slot d hv u := by
    have hstep : ∀ (P : List Pool) (heq : descParPools d = P) (w : JointWord P),
        w ∈ (heq ▸ ((shape_codes_exist d.shapeId).choose.image (embedDescJoint side slot d hv)) : Finset (JointWord P)) →
        ∃ u ∈ (shape_codes_exist d.shapeId).choose, w.loc = embedDescLoc side slot d hv u := by
      intro P heq w' hw'
      subst heq
      rcases Finset.mem_image.mp hw' with ⟨u, hu, rfl⟩
      exact ⟨u, hu, rfl⟩
    exact hstep _ hpool_eq w hw
  rcases hu_ex with ⟨u, _, hloc_eq⟩
  rw [hloc_eq] at hc
  unfold embedDescLoc at hc
  simp only [hord, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, List.cons_append, List.nil_append,
    mergePWList, mergePW_isSome_iff] at hc
  rcases hc with h1 | h2
  · left
    unfold embedReqSlot at h1
    rw [dite_eq_left_of_eq_true (eq_true hw_fit)] at h1
    cases c with
    | slot b s g' j =>
      dsimp only [embedSlotPrefix] at h1
      split_ifs at h1 with hcond
      · rcases hcond with ⟨rfl, rfl, hlt⟩
        exact ⟨g', j, rfl, hlt⟩
      · simp at h1
    | _ => simp [embedSlotPrefix] at h1
  · right
    have hpriv_sup : ∀ (ws : List (PartialWord CopyCoord)),
        (∀ x ∈ ws, (x c).isSome = true → ∃ p g' j, c = .reqPriv side slot p g' j) →
        (mergePWList ws c).isSome = true → ∃ p g' j, c = .reqPriv side slot p g' j := by
      intro ws; induction ws with
      | nil => intro _ h0; simp [mergePWList, emptyPW] at h0
      | cons x xs ih =>
        intro hall h0
        simp only [mergePWList, mergePW_isSome_iff] at h0
        rcases h0 with hx | hxs
        · exact hall x List.mem_cons_self hx
        · exact ih (fun y hy => hall y (List.mem_cons_of_mem _ hy)) hxs
    apply hpriv_sup _ _ h2
    intro x hx hxc
    unfold embedPrivList at hx
    rw [List.mem_map] at hx
    rcases hx with ⟨p, _, rfl⟩
    cases c with
    | reqPriv b s p' g' j =>
      dsimp only [embedReqPriv] at hxc
      split_ifs at hxc with hcond
      · exact ⟨p', g', j, by rw [hcond.1, hcond.2.1]⟩
      · simp at hxc
    | _ => simp [embedReqPriv] at hxc

lemma c9aJointWords_cpl_support {side : Bool} {slot : Slot} {g : Pol} {inst : C9aReqInstr g}
    {d : ReqDesc} (hd : reqDescOf g inst = some d) (hcpl : d.isCoupled = true)
    {w : JointWord (c9aReqParPools g inst)} (hw : w ∈ c9aJointWords side slot g inst)
    {c : CopyCoord} (hc : (w.loc c).isSome = true) :
    (∃ g' j, c = .slot side d.slotA g' j ∧
      g'.val < entryWidth ((jointShapes[d.shapeId.val]!).get ⟨d.posJ, (reqDescOf_valid hd).hposJ⟩)) ∨
    (∃ g' j, c = .slot side d.slotB g' j ∧
      g'.val < entryWidth ((jointShapes[d.shapeId.val]!).get ⟨d.posK, ((reqDescOf_valid hd).hposK hcpl).1⟩)) ∨
    (∃ p g' j, c = .reqPriv side d.slotA p g' j) := by
  open scoped Classical in
  rw [c9aJointWords_of_some hd] at hw
  have hv := reqDescOf_valid hd
  have hpool_eq : descParPools d = c9aReqParPools g inst := by
    unfold c9aReqParPools; rw [hd]
  have hu_ex : ∃ u ∈ (shape_codes_exist d.shapeId).choose,
      w.loc = embedDescLoc side slot d hv u := by
    have hstep : ∀ (P : List Pool) (heq : descParPools d = P) (w : JointWord P),
        w ∈ (heq ▸ ((shape_codes_exist d.shapeId).choose.image (embedDescJoint side slot d hv)) : Finset (JointWord P)) →
        ∃ u ∈ (shape_codes_exist d.shapeId).choose, w.loc = embedDescLoc side slot d hv u := by
      intro P heq w' hw'; subst heq
      rcases Finset.mem_image.mp hw' with ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩
    exact hstep _ hpool_eq w hw
  rcases hu_ex with ⟨u, _, hloc_eq⟩
  rw [hloc_eq] at hc
  have hwA : entryWidth ((jointShapes[d.shapeId.val]!).get ⟨d.posJ, hv.hposJ⟩) ≤ slotWidth d.slotA := by
    rcases hv.hslots hcpl with ⟨hA, _⟩ | ⟨hA, _⟩ <;>
      · rw [hA]; have := hv.hposJ_w; show _ ≤ _; first | (change _ ≤ 13; omega) | (change _ ≤ 10; omega)
  have hwB : entryWidth ((jointShapes[d.shapeId.val]!).get ⟨d.posK, (hv.hposK hcpl).1⟩) ≤ slotWidth d.slotB := by
    rcases hv.hslots hcpl with ⟨_, hB⟩ | ⟨_, hB⟩ <;>
      · rw [hB]; have := hv.hposK_w hcpl; show _ ≤ _; first | (change _ ≤ 13; omega) | (change _ ≤ 10; omega)
  unfold embedDescLoc at hc
  simp only [hcpl, ↓reduceDIte, ↓reduceIte, List.cons_append, List.nil_append,
    mergePWList, mergePW_isSome_iff] at hc
  rcases hc with h1 | h2 | h3
  · left; unfold embedReqSlot at h1; rw [dite_eq_left_of_eq_true (eq_true hwA)] at h1
    cases c with
    | slot b s g' j =>
      dsimp only [embedSlotPrefix] at h1; split_ifs at h1 with hcond
      · rcases hcond with ⟨rfl, rfl, hlt⟩
        exact ⟨g', j, rfl, hlt⟩
      · simp at h1
    | _ => simp [embedSlotPrefix] at h1
  · right; left; unfold embedReqSlot at h2; rw [dite_eq_left_of_eq_true (eq_true hwB)] at h2
    cases c with
    | slot b s g' j =>
      dsimp only [embedSlotPrefix] at h2; split_ifs at h2 with hcond
      · rcases hcond with ⟨rfl, rfl, hlt⟩
        exact ⟨g', j, rfl, hlt⟩
      · simp at h2
    | _ => simp [embedSlotPrefix] at h2
  · right; right
    have hpriv_sup : ∀ (ws : List (PartialWord CopyCoord)),
        (∀ x ∈ ws, (x c).isSome = true → ∃ p g' j, c = .reqPriv side d.slotA p g' j) →
        (mergePWList ws c).isSome = true → ∃ p g' j, c = .reqPriv side d.slotA p g' j := by
      intro ws; induction ws with
      | nil => intro _ h0; simp [mergePWList, emptyPW] at h0
      | cons x xs ih =>
        intro hall h0
        simp only [mergePWList, mergePW_isSome_iff] at h0
        rcases h0 with hx | hxs
        · exact hall x List.mem_cons_self hx
        · exact ih (fun y hy => hall y (List.mem_cons_of_mem _ hy)) hxs
    apply hpriv_sup _ _ h3
    intro x hx hxc
    unfold embedPrivList at hx; rw [List.mem_map] at hx
    rcases hx with ⟨p, _, rfl⟩
    cases c with
    | reqPriv b s p' g' j =>
      dsimp only [embedReqPriv] at hxc; split_ifs at hxc with hcond
      · exact ⟨p', g', j, by rw [hcond.1, hcond.2.1]⟩
      · simp at hxc
    | _ => simp [embedReqPriv] at hxc

lemma c9aJointWords_Q_sep_even {side : Bool} {slot : Slot} {g : Pol} {inst : C9aReqInstr g}
    {d : ReqDesc} (hd : reqDescOf g inst = some d)
    {w : JointWord (c9aReqParPools g inst)} (hw : w ∈ c9aJointWords side slot g inst)
    {s : Slot} {w_s : ℕ} (hfit : w_s ≤ slotWidth s)
    (hQ : (d.isCoupled = false ∧ s = slot ∧
            w_s = entryWidth ((jointShapes[d.shapeId.val]!).get ⟨d.posJ, (reqDescOf_valid hd).hposJ⟩) ∧
            c9aJointKind side slot w = ⟨1, by omega⟩) ∨
          (d.isCoupled = true ∧ s = d.slotA ∧
            w_s = entryWidth ((jointShapes[d.shapeId.val]!).get ⟨d.posJ, (reqDescOf_valid hd).hposJ⟩) ∧
            (c9aJointKind side slot w = ⟨1, by omega⟩ ∨ c9aJointKind side slot w = ⟨2, by omega⟩)) ∨
          (∃ hcpl : d.isCoupled = true, s = d.slotB ∧
            w_s = entryWidth ((jointShapes[d.shapeId.val]!).get ⟨d.posK, ((reqDescOf_valid hd).hposK hcpl).1⟩) ∧
            c9aJointKind side slot w = ⟨2, by omega⟩))
    {v : Fin w_s → Fin 5 → Fin 7} (hv_even : InEvenSet seedEven seedOdd v) :
    PWSeparated w.loc (embedSlotPrefix side s hfit (fun p => some (v p.1 p.2))) := by
  open scoped Classical in
  have hv := reqDescOf_valid hd
  have hpool_eq : descParPools d = c9aReqParPools g inst := by
    unfold c9aReqParPools; rw [hd]
  let W := (shape_codes_exist d.shapeId).choose
  have hWsep := (shape_codes_exist d.shapeId).choose_spec.1
  have hu_ex : ∃ u ∈ W, w.loc = embedDescLoc side slot d hv u ∧
      c9aJointKind side slot w = descKindOfRoles d (shapeRoles u) := by
    have hstep : ∀ (P : List Pool) (heq : descParPools d = P) (w : JointWord P),
        w ∈ (heq ▸ (W.image (embedDescJoint side slot d hv)) : Finset (JointWord P)) →
        ∃ u ∈ W, w.loc = embedDescLoc side slot d hv u ∧
          (∀ u2 ∈ W, embedDescJoint side slot d hv u2 = (heq.symm ▸ w) → u2 = u) ∧
          embedDescJoint side slot d hv u = (heq.symm ▸ w) := by
      intro P heq w' hw'; subst heq
      rcases Finset.mem_image.mp hw' with ⟨u, hu, rfl⟩
      refine ⟨u, hu, rfl, ?_, rfl⟩
      intro u2 hu2 heq2
      by_contra hne
      exact jointSeparated_ne (jointSeparated_embedDescJoint side slot d hv (hWsep u2 hu2 u hu hne)) heq2
    rw [c9aJointWords_of_some hd] at hw
    obtain ⟨u, hu, hloc, huniq, hequ⟩ := hstep _ hpool_eq w hw
    refine ⟨u, hu, hloc, ?_⟩
    rw [c9aJointKind_of_some hd w]
    have hex : ∃ u' ∈ W, embedDescJoint side slot d hv u' = (hpool_eq.symm ▸ w) := ⟨u, hu, hequ⟩
    rw [dite_eq_left_of_eq_true (eq_true hex), huniq hex.choose hex.choose_spec.1 hex.choose_spec.2]
  rcases hu_ex with ⟨u, _, hloc_eq, hkind_eq⟩
  rw [hloc_eq]
  have hmask_of_role : ∀ (pos : Fin (jointShapes[d.shapeId.val]!).length),
      (shapeRoles u)[pos.val]! = some true →
      wordContactMask seedEven seedOdd (u pos) = ⟨0, by omega⟩ ∨
      wordContactMask seedEven seedOdd (u pos) = ⟨2, by omega⟩ :=
    fun pos hr => wordContactMask_of_shapeRoles_some_true u pos hr
  have hsep_cast : ∀ (s0 : Slot) {w1 w2 : ℕ} (heq : w1 = w2) (h1 : w1 ≤ slotWidth s0)
      (h2 : w2 ≤ slotWidth s0) (u2 : Word5 w2) (v1 : Fin w1 → Fin 5 → Fin 7),
      InEvenSet seedEven seedOdd v1 →
      (wordContactMask seedEven seedOdd u2 = ⟨0, by omega⟩ ∨
       wordContactMask seedEven seedOdd u2 = ⟨2, by omega⟩) →
      PWSeparated (embedSlotPrefix side s0 h2 u2) (embedSlotPrefix side s0 h1 (fun p => some (v1 p.1 p.2))) := by
    intro s0 w1 w2 heq; subst heq; intro h1 h2 u2 v1 hv1 hmask
    exact pwSeparated_embedSlotPrefix side s0 h1 (wordContactMask_odd_sep seedEven seedOdd hmask hv1)
  rcases hQ with ⟨hord, rfl, hweq, hkind1⟩ | ⟨hcpl, rfl, hweq, hkind12⟩ | ⟨hcpl, rfl, hweq, hkind2⟩
  · have hrJ : (shapeRoles u)[d.posJ]! = some true := by
      rw [hkind_eq] at hkind1
      unfold descKindOfRoles at hkind1
      simp only [hord, Bool.false_eq_true, ↓reduceIte] at hkind1
      split_ifs at hkind1 with h; exact beq_iff_eq.mp h; cases hkind1
    have hfit2 : entryWidth ((jointShapes[d.shapeId.val]!).get ⟨d.posJ, hv.hposJ⟩) ≤ slotWidth s :=
      hweq ▸ hfit
    have hsep := hsep_cast s hweq hfit hfit2 (u ⟨d.posJ, hv.hposJ⟩) v hv_even
      (hmask_of_role ⟨d.posJ, hv.hposJ⟩ hrJ)
    unfold embedDescLoc
    simp only [hord, Bool.false_eq_true, ↓reduceDIte, List.cons_append, List.nil_append, mergePWList]
    rcases hsep with ⟨c, a, b, ha, hb, hna⟩
    refine ⟨c, a, b, ?_, hb, hna⟩
    simp only [mergePW]
    unfold embedReqSlot; rw [dite_eq_left_of_eq_true (eq_true hfit2), ha]
  · have hrJ : (shapeRoles u)[d.posJ]! = some true := by
      rw [hkind_eq] at hkind12
      unfold descKindOfRoles at hkind12
      simp only [hcpl, ↓reduceIte] at hkind12
      rw [List.getElem!_eq_getElem?_getD]
      by_cases hb : (shapeRoles u)[d.posJ]?.getD default = some true
      · exact hb
      · simp [hb] at hkind12
    have hfit2 : entryWidth ((jointShapes[d.shapeId.val]!).get ⟨d.posJ, hv.hposJ⟩) ≤ slotWidth d.slotA :=
      hweq ▸ hfit
    have hsep := hsep_cast d.slotA hweq hfit hfit2 (u ⟨d.posJ, hv.hposJ⟩) v hv_even
      (hmask_of_role ⟨d.posJ, hv.hposJ⟩ hrJ)
    unfold embedDescLoc
    simp only [hcpl, ↓reduceDIte, List.cons_append, List.nil_append, mergePWList]
    rcases hsep with ⟨c, a, b, ha, hb, hna⟩
    refine ⟨c, a, b, ?_, hb, hna⟩
    simp only [mergePW]
    unfold embedReqSlot; rw [dite_eq_left_of_eq_true (eq_true hfit2), ha]
  · have hrK : (shapeRoles u)[d.posK]! = some true := by
      rw [hkind_eq] at hkind2
      unfold descKindOfRoles at hkind2
      simp only [hcpl, ↓reduceIte] at hkind2
      rw [List.getElem!_eq_getElem?_getD]
      by_cases h1 : (shapeRoles u)[d.posJ]?.getD default = some true
      · by_cases h2 : (shapeRoles u)[d.posK]?.getD default = some true
        · exact h2
        · simp [h1, h2] at hkind2
      · simp [h1] at hkind2
    have hfit2 : entryWidth ((jointShapes[d.shapeId.val]!).get ⟨d.posK, (hv.hposK hcpl).1⟩) ≤ slotWidth d.slotB :=
      hweq ▸ hfit
    have hsep := hsep_cast d.slotB hweq hfit hfit2 (u ⟨d.posK, (hv.hposK hcpl).1⟩) v hv_even
      (hmask_of_role ⟨d.posK, (hv.hposK hcpl).1⟩ hrK)
    have hdj := embedDescLoc_pieces_disjoint side slot d hv u
    unfold embedDescLoc
    simp only [hcpl, ↓reduceDIte, List.cons_append, List.nil_append]
    rcases hsep with ⟨c, a, b, ha, hb, hna⟩
    have hm2 : embedReqSlot side d.slotB (hv.hposK_w hcpl) (u ⟨d.posK, (hv.hposK hcpl).1⟩) ∈
        [embedReqSlot side d.slotA hv.hposJ_w (u ⟨d.posJ, hv.hposJ⟩),
         embedReqSlot side d.slotB (hv.hposK_w hcpl) (u ⟨d.posK, (hv.hposK hcpl).1⟩)] ++
          embedPrivList side d.slotA d hv u := by simp
    have hdj' : ([embedReqSlot side d.slotA hv.hposJ_w (u ⟨d.posJ, hv.hposJ⟩),
         embedReqSlot side d.slotB (hv.hposK_w hcpl) (u ⟨d.posK, (hv.hposK hcpl).1⟩)] ++
          embedPrivList side d.slotA d hv u).Pairwise SupportDisjoint := by
      simpa [hcpl] using hdj
    have ha' : embedReqSlot side d.slotB (hv.hposK_w hcpl) (u ⟨d.posK, (hv.hposK hcpl).1⟩) c = some a := by
      unfold embedReqSlot; rw [dite_eq_left_of_eq_true (eq_true hfit2)]; exact ha
    exact ⟨c, a, b, mergePWList_eq_of_mem hdj' hm2 ha', hb, hna⟩

/-! ## 5. 24 Correlated Switching Mode Classes (`C9aModeClass := Fin 24`) -/

abbrev C9aModeClass := Fin numModeClasses

def c9aModeSlot (c : C9aModeClass) : Slot :=
  let s := (modeClasses[c.val]!).partnerSlot
  if hs : s < 3 then ⟨s, hs⟩ else ⟨0, by omega⟩

def c9aModePartner (c : C9aModeClass) : Pol :=
  let h := (modeClasses[c.val]!).partnerPol
  if hh : h < 192 then ⟨h, hh⟩ else ⟨0, by omega⟩

def c9aModeWidth (c : C9aModeClass) : ℕ :=
  (modeClasses[c.val]!).modeWidth

def modeProbNum (c : C9aModeClass) (k l : Pool) : ℕ :=
  (modeClasses[c.val]!).pairs.foldl (fun acc (pk, pl, n) =>
    if pk == k.val && pl == l.val then acc + n else acc) 0

noncomputable def c9aModeProb (c : C9aModeClass) (k l : Pool) : ℝ :=
  (modeProbNum c k l : ℝ) / (c9aPROB : ℝ)

private def modeRowSumNum (c : C9aModeClass) (k : Pool) : ℕ :=
  (modeClasses[c.val]!).pairs.foldl (fun acc (pk, _, n) =>
    if pk == k.val then acc + n else acc) 0

private theorem modeClasses_ok :
    (modeClasses.size == numModeClasses) &&
    (List.finRange numModeClasses).all (fun c =>
      let mc := modeClasses[c.val]!
      decide (mc.partnerSlot < 3) && decide (mc.partnerPol < numPolicies) &&
      c9aIsSupPol (c9aModePartner c) &&
      decide (1 ≤ mc.modeWidth ∧ mc.modeWidth ≤ 9) &&
      mc.pairs.all (fun (pk, pl, _) =>
        decide (pk < 36) && decide (pl < 36) &&
        (pk % 9 + 1 == c9aSupPolWidth (c9aModePartner c)) &&
        (pl % 9 + 1 == mc.modeWidth)) &&
      (List.finRange 36).all (fun k =>
        decide (modeRowSumNum c k ≤ supProbNum (c9aModePartner c) k))) = true := by
  decide +kernel

lemma c9aModePartner_isSup (c : C9aModeClass) : c9aIsSupPol (c9aModePartner c) = true := by
  have hm := modeClasses_ok
  simp only [Bool.and_eq_true] at hm
  have hc := List.all_eq_true.mp hm.2 c (List.mem_finRange c)
  simp only [Bool.and_eq_true] at hc
  exact hc.1.1.1.2

lemma c9aModeProb_nonneg (c : C9aModeClass) (k l : Pool) : 0 ≤ c9aModeProb c k l := by
  unfold c9aModeProb; positivity

lemma c9aModeProb_support (c : C9aModeClass) (k l : Pool) (hpos : 0 < c9aModeProb c k l) :
    poolWidth k = c9aSupPolWidth (c9aModePartner c) ∧ poolWidth l = c9aModeWidth c := by
  unfold c9aModeProb at hpos
  have hnum : 0 < modeProbNum c k l := by
    by_contra h0; have hz : modeProbNum c k l = 0 := by omega
    rw [hz] at hpos; simp at hpos
  have hm := modeClasses_ok
  simp only [Bool.and_eq_true] at hm
  have hc := List.all_eq_true.mp hm.2 c (List.mem_finRange c)
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  have hpair_ex : ∀ (ps : List (ℕ × ℕ × ℕ)) (acc : ℕ),
      acc < ps.foldl (fun a (pk, pl, n) => if pk == k.val && pl == l.val then a + n else a) acc →
      ∃ n, (k.val, l.val, n) ∈ ps := by
    intro ps
    induction ps with
    | nil => intro acc h; simp at h
    | cons x xs ih =>
      intro acc h
      rcases x with ⟨pk, pl, n⟩
      simp only [List.foldl_cons] at h
      by_cases heq : pk == k.val && pl == l.val
      · simp only [Bool.and_eq_true, beq_iff_eq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact ⟨n, List.mem_cons_self⟩
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
        rcases ih acc h with ⟨n', hn'⟩
        exact ⟨n', List.mem_cons_of_mem _ hn'⟩
  rcases hpair_ex _ 0 hnum with ⟨n, hn⟩
  have hp := hc.1.2 (k.val, l.val, n) hn
  exact ⟨hp.1.2, hp.2⟩

private lemma modePairs_sum_eq (k : Pool) (ps : List (ℕ × ℕ × ℕ)) (hps : ∀ p ∈ ps, p.2.1 < 36) :
    (∑ l : Pool, ps.foldl (fun acc (pk, pl, n) => if pk == k.val && pl == l.val then acc + n else acc) 0) =
    ps.foldl (fun acc (pk, _, n) => if pk == k.val then acc + n else acc) 0 := by
  have hlhs : ∀ l : Pool,
      ps.foldl (fun acc (pk, pl, n) => if pk == k.val && pl == l.val then acc + n else acc) 0 =
      (ps.map fun x => if x.1 == k.val && x.2.1 == l.val then x.2.2 else 0).sum := by
    intro l
    have hstep : ∀ (qs : List (ℕ × ℕ × ℕ)) (a : ℕ),
        qs.foldl (fun acc (pk, pl, n) => if pk == k.val && pl == l.val then acc + n else acc) a =
        a + (qs.map fun x => if x.1 == k.val && x.2.1 == l.val then x.2.2 else 0).sum := by
      intro qs; induction qs with
      | nil => intro a; simp
      | cons q qs ih =>
        intro a; rcases q with ⟨pk, pl, n⟩
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        split_ifs <;> rw [ih] <;> omega
    simpa using hstep ps 0
  have hrhs :
      ps.foldl (fun acc (pk, _, n) => if pk == k.val then acc + n else acc) 0 =
      (ps.map fun x => if x.1 == k.val then x.2.2 else 0).sum := by
    have hstep : ∀ (qs : List (ℕ × ℕ × ℕ)) (a : ℕ),
        qs.foldl (fun acc (pk, _, n) => if pk == k.val then acc + n else acc) a =
        a + (qs.map fun x => if x.1 == k.val then x.2.2 else 0).sum := by
      intro qs; induction qs with
      | nil => intro a; simp
      | cons q qs ih =>
        intro a; rcases q with ⟨pk, pl, n⟩
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        split_ifs <;> rw [ih] <;> omega
    simpa using hstep ps 0
  simp_rw [hlhs]; rw [hrhs]
  clear hlhs hrhs
  induction ps with
  | nil => simp
  | cons q qs ih =>
    rcases q with ⟨pk, pl, n⟩
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    rw [ih (fun p hp => hps p (List.mem_cons_of_mem _ hp)), Nat.add_right_cancel_iff]
    have hpl : pl < 36 := hps (pk, pl, n) List.mem_cons_self
    by_cases hpk : (pk == k.val) = true
    · simp only [hpk, Bool.true_and, ↓reduceIte]
      rw [Finset.sum_eq_single (⟨pl, hpl⟩ : Pool)]
      · simp
      · intro l _ hne
        have hne' : (pl == l.val) = false := beq_false_of_ne fun e => hne (Fin.ext e.symm)
        simp only [hne', Bool.false_eq_true, ↓reduceIte]
      · intro hni; exact absurd (Finset.mem_univ _) hni
    · simp only [Bool.eq_false_iff.mpr hpk, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Finset.sum_const_zero]

lemma c9aModeProb_le (c : C9aModeClass) (k : Pool) :
    ∑ l : Pool, c9aModeProb c k l ≤ c9aSupProb (c9aModePartner c) k := by
  have hm := modeClasses_ok
  simp only [Bool.and_eq_true] at hm
  have hc := List.all_eq_true.mp hm.2 c (List.mem_finRange c)
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  have hle_nat : modeRowSumNum c k ≤ supProbNum (c9aModePartner c) k := hc.2 k (List.mem_finRange k)
  have hsum_eq : (∑ l : Pool, modeProbNum c k l) = modeRowSumNum c k := by
    unfold modeProbNum modeRowSumNum
    exact modePairs_sum_eq k (modeClasses[c.val]!).pairs fun p hp => (hc.1.2 p hp).1.1.2
  unfold c9aModeProb c9aSupProb
  rw [← Finset.sum_div, ← Nat.cast_sum, hsum_eq]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle_nat) c9aPROB_pos.le

end C9aShannon.JointEmbed
