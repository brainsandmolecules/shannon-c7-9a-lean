module

public import C9a.PartialCode
public import C9a.Combinatorics

@[expose] public section

namespace C9aShannon

/-!
# Abstract Bilateral Matching System Specification (`C9a/BilateralSpec.lean`)

Defines the exact coordinate geometry (`CopyCoord` with `|CopyCoord| = 2100`, `ExtraCoord`
with `|ExtraCoord| = 45`), support-disjoint partial-word overlaying (`mergePW`), unified
ordinary + coupled 2-slot request instructions (`JointWord`, `JointSeparated`), left/right
row tables with fixed/request/supply comparison witnesses, and the exact integer equilibrium
+ gain-floor contract (`BilateralSystem`) from `matching_geometry.tex`–`matching_coupled.tex`.
-/

/-- 36 pools of supply places (`1..18` and `101..118`) having widths `1..9` (in 5-letter groups). -/
abbrev Pool := Fin 36

/-- Width of pool `k` in 5-letter groups (`1 ≤ poolWidth k ≤ 9`). -/
def poolWidth (k : Pool) : ℕ := k.val % 9 + 1

lemma poolWidth_pos (k : Pool) : 0 < poolWidth k := by unfold poolWidth; omega
lemma poolWidth_le (k : Pool) : poolWidth k ≤ 9 := by unfold poolWidth; omega

/-- Mark role: `false = P`, `true = Q`. -/
abbrev Role := Bool

/-- Type of a supply place or parent demand: `(pool, role)` (`36` types total). -/
abbrev Typ := Pool × Role

/-- Policy index (`≤ 192` policies, covering ordinary supply/request and coupled group policies). -/
abbrev Pol := Fin 192

/-- Supply source in a left row: either an ordinary supply policy `Pol` or a switched mode class `M`. -/
abbrev SupSrc (M : Type) := Pol ⊕ M

/-- Correlated free-prefix switching condition on a left row (`always`, `off c`, or `on c`). -/
inductive ModeCond (M : Type) where
  | always : ModeCond M
  | off (c : M) : ModeCond M
  | on (c : M) : ModeCond M
  deriving DecidableEq

/-- Two mode conditions can co-occur in the same schedule unless one is `off c` and the other `on c`. -/
def modeCompatible {M : Type} (mc₁ mc₂ : ModeCond M) : Prop :=
  ¬ ∃ c : M, (mc₁ = .off c ∧ mc₂ = .on c) ∨ (mc₁ = .on c ∧ mc₂ = .off c)

lemma modeCompatible_symm {M : Type} {mc₁ mc₂ : ModeCond M}
    (h : modeCompatible mc₁ mc₂) : modeCompatible mc₂ mc₁ := by
  rintro ⟨c, h1 | h2⟩
  · exact h ⟨c, Or.inr h1.symm⟩
  · exact h ⟨c, Or.inl h2.symm⟩

/-- Physical slot index within a 30-group (150-letter) block (`widths 7, 13, 10`). -/
abbrev Slot := Fin 3

/-- Width of each physical slot in 5-letter groups. -/
def slotWidth : Slot → ℕ
  | ⟨0, _⟩ => 7
  | ⟨1, _⟩ => 13
  | ⟨2, _⟩ => 10

/-- Signatures of length `≤ 2` over the 18 pools (`36` types). -/
abbrev Sig18 := Sig Pool

/-- A partial word of width `w` in 5-letter groups (`5 * w` coordinates). -/
abbrev Word5 (w : ℕ) := PartialWord (Fin w × Fin 5)

/-- The 5 outer block-index pairs `R = {(0,0), (1,2), (2,3), (3,4), (4,1)}`. -/
def leftBlock (bp : Fin 5) : Fin 5 := bp

def rightBlock : Fin 5 → Fin 5
  | ⟨0, _⟩ => ⟨0, by omega⟩
  | ⟨1, _⟩ => ⟨2, by omega⟩
  | ⟨2, _⟩ => ⟨3, by omega⟩
  | ⟨3, _⟩ => ⟨4, by omega⟩
  | ⟨4, _⟩ => ⟨1, by omega⟩

/-- The 5 undirected comparison edges `{01, 03, 14, 23, 24}` between block indices. -/
def blockEdge (a b : Fin 5) : Bool :=
  (a.val == 0 && b.val == 1) || (a.val == 1 && b.val == 0) ||
  (a.val == 0 && b.val == 3) || (a.val == 3 && b.val == 0) ||
  (a.val == 1 && b.val == 4) || (a.val == 4 && b.val == 1) ||
  (a.val == 2 && b.val == 3) || (a.val == 3 && b.val == 2) ||
  (a.val == 2 && b.val == 4) || (a.val == 4 && b.val == 2)

/-- Every two distinct outer pairs in `R` disagree along a comparison edge on at least one side. -/
lemma blockPair_edge (p q : Fin 5) (h : p ≠ q) :
    blockEdge (leftBlock p) (leftBlock q) = true ∨
    blockEdge (rightBlock p) (rightBlock q) = true := by
  revert p q h
  decide

/-! ## Copy Coordinate Geometry (`|CopyCoord| = 2100`, `|ExtraCoord| = 45`) -/

/-- The `2100` coordinates of one main copy:
  - `slot`: left/right blocks (`2 × (7+13+10) × 5 = 300` letters),
  - `reqPriv`: 3 private 75-letter intervals per `(side, slot)` (`6 × 3 × 75 = 1350` letters),
  - `closedPriv`: 3 private 75-letter intervals per `side` for `closed` internal codes (`2 × 3 × 75 = 450` letters). -/
inductive CopyCoord where
  | slot (side : Bool) (s : Slot) (g : Fin (slotWidth s)) (j : Fin 5) : CopyCoord
  | reqPriv (side : Bool) (s : Slot) (p : Fin 3) (g : Fin 15) (j : Fin 5) : CopyCoord
  | closedPriv (side : Bool) (p : Fin 3) (g : Fin 15) (j : Fin 5) : CopyCoord
  deriving DecidableEq

/-- Explicit equivalence witnessing `Fintype CopyCoord` with cardinality `2100`. -/
def copyCoordEquiv :
    CopyCoord ≃
      ((Bool × (Σ s : Slot, Fin (slotWidth s) × Fin 5)) ⊕
       (Bool × Slot × Fin 3 × Fin 15 × Fin 5)) ⊕
      (Bool × Fin 3 × Fin 15 × Fin 5) where
  toFun
    | .slot side s g j => Sum.inl (Sum.inl (side, ⟨s, g, j⟩))
    | .reqPriv side s p g j => Sum.inl (Sum.inr (side, s, p, g, j))
    | .closedPriv side p g j => Sum.inr (side, p, g, j)
  invFun
    | Sum.inl (Sum.inl (side, ⟨s, g, j⟩)) => .slot side s g j
    | Sum.inl (Sum.inr (side, s, p, g, j)) => .reqPriv side s p g j
    | Sum.inr (side, p, g, j) => .closedPriv side p g j
  left_inv c := by cases c <;> rfl
  right_inv x := by rcases x with (⟨side, ⟨s, g, j⟩⟩ | ⟨side, s, p, g, j⟩) | ⟨side, p, g, j⟩ <;> rfl

instance : Fintype CopyCoord := Fintype.ofEquiv _ copyCoordEquiv.symm

lemma card_copyCoord : Fintype.card CopyCoord = 2100 := by
  rw [Fintype.card_congr copyCoordEquiv]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma,
    Fintype.card_bool, Fintype.card_fin]
  decide

/-- Which side (`false = left`, `true = right`) a `CopyCoord` belongs to. -/
def CopyCoord.side : CopyCoord → Bool
  | .slot b _ _ _ => b
  | .reqPriv b _ _ _ _ => b
  | .closedPriv b _ _ _ => b

/-- Coordinates of a single extra/root supply copy (`45` letters, max width `9 × 5`). -/
abbrev ExtraCoord := Fin 9 × Fin 5

lemma card_extraCoord : Fintype.card ExtraCoord = 45 := by simp

/-- Embed a `Word5 w` (`w ≤ 9`) into an `ExtraCoord` partial word (remaining coords free). -/
def embedExtra {w : ℕ} (_hw : w ≤ 9) (u : Word5 w) : PartialWord ExtraCoord :=
  fun ⟨g, j⟩ => if h : g.val < w then u (⟨g.val, h⟩, j) else none

lemma specCount_embedExtra {w : ℕ} (hw : w ≤ 9) (u : Word5 w) :
    specCount (embedExtra hw u) = specCount u := by
  unfold specCount embedExtra
  refine Finset.card_bij (fun p hp => (⟨p.1.val, ?_⟩, p.2)) ?_ ?_ ?_
  · rw [Finset.mem_filter] at hp
    by_contra hge
    have hnone := hp.2
    simp [hge] at hnone
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    by_cases hlt : p.1.val < w
    · simpa [hlt] using hp.2
    · exfalso; have h2 := hp.2; simp [hlt] at h2
  · intro a _ b _ h
    rcases a with ⟨⟨a1, ha1⟩, a2⟩; rcases b with ⟨⟨b1, hb1⟩, b2⟩
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  · rintro ⟨⟨g, hg⟩, j⟩ hp
    rw [Finset.mem_filter] at hp
    refine ⟨(⟨g, lt_of_lt_of_le hg hw⟩, j), ?_, by ext <;> rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa [hg] using hp.2

lemma pwSeparated_embedExtra {w : ℕ} (hw : w ≤ 9) {u v : Word5 w}
    (h : PWSeparated u v) : PWSeparated (embedExtra hw u) (embedExtra hw v) := by
  rcases h with ⟨⟨g, j⟩, a, b, hu, hv, hna⟩
  refine ⟨(⟨g.val, lt_of_lt_of_le g.isLt hw⟩, j), a, b, ?_, ?_, hna⟩ <;>
    simp [embedExtra, g.isLt, hu, hv]

/-- Embed a supply `Word5 w` (`w ≤ slotWidth s`) at the beginning of slot `(side, s)` in `CopyCoord`. -/
def embedSlotPrefix (side : Bool) (s : Slot) {w : ℕ} (_hw : w ≤ slotWidth s)
    (u : Word5 w) : PartialWord CopyCoord :=
  fun
    | .slot b s' g j =>
      if h : b = side ∧ s' = s ∧ g.val < w then
        u (⟨g.val, h.2.2⟩, j)
      else none
    | _ => none

lemma specCount_embedSlotPrefix (side : Bool) (s : Slot) {w : ℕ} (hw : w ≤ slotWidth s)
    (u : Word5 w) :
    specCount (embedSlotPrefix side s hw u) = specCount u := by
  unfold specCount embedSlotPrefix
  refine Finset.card_bij
    (fun c hc =>
      match c with
      | .slot _ _ g j =>
        (⟨g.val, by
          rw [Finset.mem_filter] at hc
          by_contra hge
          have h2 := hc.2
          simp [hge] at h2⟩, j)
      | .reqPriv _ _ _ _ _ => False.elim (by rw [Finset.mem_filter] at hc; simp at hc)
      | .closedPriv _ _ _ _ => False.elim (by rw [Finset.mem_filter] at hc; simp at hc))
    ?_ ?_ ?_
  · intro c hc
    cases c with
    | slot b s' g j =>
      rw [Finset.mem_filter] at hc ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_cases h : b = side ∧ s' = s ∧ g.val < w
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
        have h1 : b₁ = side ∧ s₁ = s ∧ g₁.val < w := by
          rw [Finset.mem_filter] at hc₁
          by_contra h; have h2 := hc₁.2; simp [h] at h2
        have h2 : b₂ = side ∧ s₂ = s ∧ g₂.val < w := by
          rw [Finset.mem_filter] at hc₂
          by_contra h; have h3 := hc₂.2; simp [h] at h3
        rcases h1 with ⟨rfl, rfl, _⟩; rcases h2 with ⟨rfl, rfl, _⟩
        simp only [Prod.mk.injEq, Fin.mk.injEq] at hEq
        rcases hEq with ⟨hg, rfl⟩
        have hg' : g₁ = g₂ := Fin.ext hg
        subst hg'; rfl
  · rintro ⟨⟨g, hg⟩, j⟩ hp
    rw [Finset.mem_filter] at hp
    refine ⟨.slot side s ⟨g, lt_of_lt_of_le hg hw⟩ j, ?_, by ext <;> rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa [hg] using hp.2

lemma pwSeparated_embedSlotPrefix (side : Bool) (s : Slot) {w : ℕ} (hw : w ≤ slotWidth s)
    {u v : Word5 w} (h : PWSeparated u v) :
    PWSeparated (embedSlotPrefix side s hw u) (embedSlotPrefix side s hw v) := by
  rcases h with ⟨⟨g, j⟩, a, b, hu, hv, hna⟩
  refine ⟨.slot side s ⟨g.val, lt_of_lt_of_le g.isLt hw⟩ j, a, b, ?_, ?_, hna⟩ <;>
    simp [embedSlotPrefix, g.isLt, hu, hv]

/-! ## Support-Disjoint Partial-Word Overlay (`mergePW`) -/

/-- Two partial words on `ι` are support-disjoint if no coordinate is specified in both. -/
def SupportDisjoint {ι : Type*} (u v : PartialWord ι) : Prop :=
  ∀ i : ι, u i = none ∨ v i = none

lemma supportDisjoint_symm {ι : Type*} {u v : PartialWord ι}
    (h : SupportDisjoint u v) : SupportDisjoint v u :=
  fun i => (h i).symm

/-- Overlay two partial words (preferring `u` when specified; commutative on support-disjoint words). -/
def mergePW {ι : Type*} (u v : PartialWord ι) : PartialWord ι :=
  fun i => match u i with
    | some a => some a
    | none => v i

lemma mergePW_eq_left {ι : Type*} {u v : PartialWord ι} {i : ι} {a : Fin 7}
    (hu : u i = some a) : mergePW u v i = some a := by
  simp [mergePW, hu]

lemma mergePW_eq_right {ι : Type*} {u v : PartialWord ι} (hd : SupportDisjoint u v)
    {i : ι} {a : Fin 7} (hv : v i = some a) : mergePW u v i = some a := by
  rcases hd i with hu | hv0
  · simp [mergePW, hu, hv]
  · rw [hv] at hv0; cases hv0

lemma mergePW_isSome_iff {ι : Type*} (u v : PartialWord ι) (i : ι) :
    (mergePW u v i).isSome = true ↔ (u i).isSome = true ∨ (v i).isSome = true := by
  unfold mergePW
  cases hu : u i <;> cases hv : v i <;> simp

lemma specCount_mergePW {ι : Type*} [Fintype ι] {u v : PartialWord ι}
    (hd : SupportDisjoint u v) :
    specCount (mergePW u v) = specCount u + specCount v := by
  classical
  unfold specCount
  have hunion : (Finset.univ.filter fun i : ι => (mergePW u v i).isSome) =
      (Finset.univ.filter fun i : ι => (u i).isSome) ∪
      (Finset.univ.filter fun i : ι => (v i).isSome) := by
    ext i
    simp [Finset.mem_union, mergePW_isSome_iff]
  have hdisj : Disjoint
      (Finset.univ.filter fun i : ι => (u i).isSome)
      (Finset.univ.filter fun i : ι => (v i).isSome) := by
    rw [Finset.disjoint_left]
    intro i hu hv
    rw [Finset.mem_filter] at hu hv
    rcases hd i with h0 | h0 <;> simp [h0] at hu hv
  rw [hunion, Finset.card_union_of_disjoint hdisj]

lemma pwSeparated_mergePW_left {ι : Type*} {u₁ u₂ v₁ v₂ : PartialWord ι}
    (h : PWSeparated u₁ u₂) : PWSeparated (mergePW u₁ v₁) (mergePW u₂ v₂) := by
  rcases h with ⟨i, a, b, h1, h2, hna⟩
  exact ⟨i, a, b, mergePW_eq_left h1, mergePW_eq_left h2, hna⟩

lemma pwSeparated_mergePW_right {ι : Type*} {u₁ u₂ v₁ v₂ : PartialWord ι}
    (hd₁ : SupportDisjoint u₁ v₁) (hd₂ : SupportDisjoint u₂ v₂)
    (h : PWSeparated v₁ v₂) : PWSeparated (mergePW u₁ v₁) (mergePW u₂ v₂) := by
  rcases h with ⟨i, a, b, h1, h2, hna⟩
  exact ⟨i, a, b, mergePW_eq_right hd₁ h1, mergePW_eq_right hd₂ h2, hna⟩

/-- Empty (all-free) partial word on `ι`. -/
def emptyPW (ι : Type*) : PartialWord ι := fun _ => none

lemma specCount_emptyPW {ι : Type*} [Fintype ι] : specCount (emptyPW ι) = 0 := by
  simp [specCount, emptyPW]

lemma not_pwSeparated_emptyPW_left {ι : Type*} (v : PartialWord ι) :
    ¬ PWSeparated (emptyPW ι) v := by
  rintro ⟨i, a, _, ha, _, _⟩
  cases ha

lemma not_pwSeparated_emptyPW_right {ι : Type*} (u : PartialWord ι) :
    ¬ PWSeparated u (emptyPW ι) := by
  rintro ⟨i, _, b, _, hb, _⟩
  cases hb

/-- Fold `mergePW` over a list of partial words. -/
def mergePWList {ι : Type*} : List (PartialWord ι) → PartialWord ι
  | [] => emptyPW ι
  | w :: ws => mergePW w (mergePWList ws)

lemma supportDisjoint_mergePWList {ι : Type*} {u : PartialWord ι} {ws : List (PartialWord ι)}
    (h : ∀ w ∈ ws, SupportDisjoint u w) : SupportDisjoint u (mergePWList ws) := by
  induction ws with
  | nil => intro i; right; rfl
  | cons w ws ih =>
    intro i
    rcases h w (List.Mem.head _) i with hu | hw
    · exact Or.inl hu
    · rcases ih (fun x hx => h x (List.Mem.tail _ hx)) i with hu | hws
      · exact Or.inl hu
      · right; simp [mergePWList, mergePW, hw, hws]

lemma mergePWList_eq_of_mem {ι : Type*} {ws : List (PartialWord ι)}
    (hpw : ws.Pairwise SupportDisjoint) {w : PartialWord ι} (hw : w ∈ ws)
    {i : ι} {a : Fin 7} (ha : w i = some a) : mergePWList ws i = some a := by
  induction hpw with
  | nil => cases hw
  | @cons x xs hx hxs ih =>
    cases hw with
    | head => exact mergePW_eq_left ha
    | tail _ hmem =>
      have hd : SupportDisjoint x (mergePWList xs) := supportDisjoint_mergePWList hx
      exact mergePW_eq_right hd (ih hmem)

lemma specCount_mergePWList {ι : Type*} [Fintype ι] {ws : List (PartialWord ι)}
    (hpw : ws.Pairwise SupportDisjoint) :
    specCount (mergePWList ws) = (ws.map specCount).sum := by
  induction hpw with
  | nil => simp [mergePWList, specCount_emptyPW]
  | @cons x xs hx _ ih =>
    simp only [mergePWList, List.map_cons, List.sum_cons]
    rw [specCount_mergePW (supportDisjoint_mergePWList hx), ih]

lemma supportDisjoint_of_side {u v : PartialWord CopyCoord}
    (hu : ∀ c, (u c).isSome → c.side = false)
    (hv : ∀ c, (v c).isSome → c.side = true) :
    SupportDisjoint u v := by
  intro c
  cases h1 : u c with
  | none => exact Or.inl rfl
  | some a =>
    cases h2 : v c with
    | none => exact Or.inr rfl
    | some b =>
      have hs1 := hu c (by simp [h1])
      have hs2 := hv c (by simp [h2])
      rw [hs1] at hs2; cases hs2

/-! ## Unified Joint Words & Signature Helpers -/

/-- A joint word for a request instruction with parent-pool list `pools`:
    - `loc` writes local slot(s) + request private intervals in `CopyCoord`,
    - `par idx` writes the parent entry of width `poolWidth (pools.get idx)` into the parent. -/
structure JointWord (pools : List Pool) where
  loc : PartialWord CopyCoord
  par : ∀ idx : Fin pools.length, Word5 (poolWidth (pools.get idx))
  deriving DecidableEq

/-- Two joint words of the same instruction separate iff either their local parts separate
    or one of their parent entries separates. -/
def JointSeparated {pools : List Pool} (u v : JointWord pools) : Prop :=
  PWSeparated u.loc v.loc ∨ ∃ idx : Fin pools.length, PWSeparated (u.par idx) (v.par idx)

lemma jointSeparated_ne {pools : List Pool} {u v : JointWord pools}
    (h : JointSeparated u v) : u ≠ v := by
  rintro rfl
  rcases h with hl | ⟨idx, hp⟩
  · exact pwSeparated_ne hl rfl
  · exact pwSeparated_ne hp rfl

/-- Total specified letters of a joint word (local + private + all parent entries). -/
def jointSpecCount {pools : List Pool} (w : JointWord pools) : ℕ :=
  specCount w.loc + ∑ idx : Fin pools.length, specCount (w.par idx)

/-- Convert a `Sig18` signature to its ordered list of `≤ 2` types. -/
def sigToList : Sig18 → List Typ
  | none => []
  | some (s, none) => [s]
  | some (s₁, some s₂) => [s₁, s₂]

/-- Multiplicity of type `s` in signature `σ` (`0, 1, 2`). -/
def sigMult (σ : Sig18) (s : Typ) : ℕ :=
  (sigToList σ).count s

/-- Whether a left row's supply source-role list `S` matches signature `σ` in length and roles. -/
def sigCompat {M : Type} (σ : Sig18) (S : List (SupSrc M × Role)) : Prop :=
  (sigToList σ).map Prod.snd = S.map Prod.snd

/-- A supply mark tag inside a left row: `(slot, supSrc, role)`. -/
abbrev SupTag (M : Type) := Slot × SupSrc M × Role

/-- A unified request call inside a left or right row:
    `(primarySlot, policy, kind)` where `kind ∈ {0, 1}` for ordinary `P/Q`
    and `kind ∈ {0, 1, 2}` for coupled 2-slot `P*/QP/QQ`. -/
abbrev ReqCall := Slot × Pol × Fin 3

/-- Helper to extract the `n`-th element of a list (if in bounds). -/
def supTagAt {M : Type} (tags : List (SupTag M)) (idx : ℕ) : Option (SupTag M) :=
  tags[idx]?

/-- Two left rows have a **supply witness** if at some index `idx` their preceding supply tags
    all agree, and at `idx` their slot & supply source agree while their roles are opposite. -/
def HasSupplyWitness {M : Type} (tags₁ tags₂ : List (SupTag M)) : Prop :=
  ∃ idx : ℕ, ∃ s : Slot, ∃ g : SupSrc M, ∃ a₁ a₂ : Role,
    (∀ k < idx, supTagAt tags₁ k = supTagAt tags₂ k) ∧
    supTagAt tags₁ idx = some (s, g, a₁) ∧
    supTagAt tags₂ idx = some (s, g, a₂) ∧
    a₁ ≠ a₂

/-- Two rows on the same side have a **request witness** if both have a request call at the same
    `(primarySlot, policy)` with distinct kinds `c₁ ≠ c₂`. -/
def HasRequestWitness (reqs₁ reqs₂ : List ReqCall) : Prop :=
  ∃ s : Slot, ∃ g : Pol, ∃ c₁ c₂ : Fin 3,
    (s, g, c₁) ∈ reqs₁ ∧ (s, g, c₂) ∈ reqs₂ ∧ c₁ ≠ c₂

/-- Key structural consequence of a supply witness: the FIRST supply `(slot, supSrc)` (or absence)
    always agrees! And if the first supply role ALSO agrees, the SECOND supply `(slot, supSrc)`
    (or absence) agrees too! -/
lemma first_sup_agree_of_witness {M : Type} {tags₁ tags₂ : List (SupTag M)}
    (h : HasSupplyWitness tags₁ tags₂) :
    (tags₁[0]?.map fun t => (t.1, t.2.1)) = (tags₂[0]?.map fun t => (t.1, t.2.1)) := by
  rcases h with ⟨idx, s, g, a₁, a₂, hpre, h1, h2, _⟩
  cases idx with
  | zero =>
    simp [supTagAt] at h1 h2
    simp [h1, h2]
  | succ k =>
    have h0 := hpre 0 (Nat.zero_lt_succ k)
    simp [supTagAt] at h0
    rw [h0]

lemma second_sup_agree_of_witness {M : Type} {tags₁ tags₂ : List (SupTag M)}
    (h : HasSupplyWitness tags₁ tags₂)
    (hfirst : tags₁[0]? = tags₂[0]?) :
    (tags₁[1]?.map fun t => (t.1, t.2.1)) = (tags₂[1]?.map fun t => (t.1, t.2.1)) := by
  rcases h with ⟨idx, s, g, a₁, a₂, hpre, h1, h2, hne⟩
  cases idx with
  | zero =>
    simp [supTagAt] at h1 h2
    rw [h1, h2] at hfirst
    injection hfirst with heq
    have := congrArg (fun t : SupTag M => t.2.2) heq
    exact absurd this hne
  | succ k =>
    cases k with
    | zero =>
      simp [supTagAt] at h1 h2
      simp [h1, h2]
    | succ m =>
      have h1' := hpre 1 (by omega)
      simp [supTagAt] at h1'
      rw [h1']

lemma not_supplyWitness_of_eq_prefix {M : Type} {tags₁ tags₂ : List (SupTag M)}
    (hlen₁ : tags₁.length ≤ 2) (_hlen₂ : tags₂.length ≤ 2)
    (h0 : tags₁[0]? = tags₂[0]?) (h1 : tags₁[1]? = tags₂[1]?) :
    ¬ HasSupplyWitness tags₁ tags₂ := by
  rintro ⟨idx, s, g, a₁, a₂, _, ht1, ht2, hne⟩
  match idx with
  | 0 =>
    simp [supTagAt] at ht1 ht2
    rw [ht1, ht2] at h0
    injection h0 with heq
    exact hne (congrArg (fun t : SupTag M => t.2.2) heq)
  | 1 =>
    simp [supTagAt] at ht1 ht2
    rw [ht1, ht2] at h1
    injection h1 with heq
    exact hne (congrArg (fun t : SupTag M => t.2.2) heq)
  | k + 2 =>
    simp [supTagAt] at ht1
    have hlt : k + 2 < tags₁.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at ht1
      cases ht1
    omega

/-! ## Abstract `BilateralSystem` Contract -/

/-- Complete abstract bilateral matching system satisfying the geometric, scheduling,
    weight-lower-bound, equilibrium-balance, and gain-floor hypotheses of
    `matching_geometry.tex`–`matching_coupled.tex`. -/
structure BilateralSystem where
  /-- Target capacity rate `t ≥ 1`. -/
  t : ℝ
  ht : 1 ≤ t

  /-- Legal-role predicate on width-`ν(k)` words, with at least one fixed legal word per type. -/
  HasRole : ∀ k : Pool, Role → Word5 (poolWidth k) → Prop
  defaultWord : ∀ k : Pool, ∀ a : Role, {w : Word5 (poolWidth k) // HasRole k a w}

  /-- Partition of policies into supply (`true`) and request (`false`) policies. -/
  isSupPol : Pol → Bool
  supPolWidth : Pol → ℕ
  supProb : Pol → Pool → ℝ
  supProb_nonneg : ∀ g k, 0 ≤ supProb g k
  supProb_support : ∀ g k, 0 < supProb g k → poolWidth k = supPolWidth g
  supProb_sum : ∀ g, isSupPol g = true → ∑ k : Pool, supProb g k = 1

  /-- Correlated free-prefix switching classes (`modes`): each class `c` is partnered with a
      supply offer `(modeSlot c, modePartner c)` and draws an optional second pool `l` of width
      `modeWidth c` conditioned on the partner's drawn pool `k`. -/
  ModeClass : Type
  modeClassFintype : Fintype ModeClass
  modeClassDecEq : DecidableEq ModeClass
  modeSlot : ModeClass → Slot
  modePartner : ModeClass → Pol
  modePartner_isSup : ∀ c, isSupPol (modePartner c) = true
  modeWidth : ModeClass → ℕ
  modeProb : ModeClass → Pool → Pool → ℝ
  modeProb_nonneg : ∀ c k l, 0 ≤ modeProb c k l
  modeProb_support : ∀ c k l, 0 < modeProb c k l →
    poolWidth k = supPolWidth (modePartner c) ∧ poolWidth l = modeWidth c
  modeProb_le : ∀ c k, ∑ l : Pool, modeProb c k l ≤ supProb (modePartner c) k

  /-- Request instructions and their rational probabilities (`∑ inst, reqProb g inst = 1`). -/
  ReqInstr : Pol → Type
  reqInstrFintype : ∀ g, Fintype (ReqInstr g)
  reqInstrDecEq : ∀ g, DecidableEq (ReqInstr g)
  reqProb : ∀ g, ReqInstr g → ℝ
  reqProb_nonneg : ∀ g inst, 0 ≤ reqProb g inst
  reqProb_sum : ∀ g, isSupPol g = false → ∑ inst : ReqInstr g, reqProb g inst = 1
  reqParPools : ∀ g, ReqInstr g → List Pool
  reqParPools_len : ∀ g inst, (reqParPools g inst).length ≤ 3

  /-- Joint partial code `jointWords side slot g inst`, classified by `(kind, parRoles)`
      where `parRoles idx = none` denotes a `*`-omitted parent entry (`par idx = emptyPW _`),
      whose class weight depends only on `(g, inst, kind, parRoles)` (slot-translation invariant). -/
  jointWords : ∀ (_side : Bool) (_slot : Slot) (g : Pol) (inst : ReqInstr g),
    Finset (JointWord (reqParPools g inst))
  jointKind : ∀ (_side : Bool) (_slot : Slot) {g : Pol} {inst : ReqInstr g},
    JointWord (reqParPools g inst) → Fin 3
  jointParRoles : ∀ (_side : Bool) (_slot : Slot) {g : Pol} {inst : ReqInstr g},
    JointWord (reqParPools g inst) → (Fin (reqParPools g inst).length → Option Role)
  jointWords_sep : ∀ side slot g inst,
    ∀ u ∈ jointWords side slot g inst, ∀ v ∈ jointWords side slot g inst,
      u ≠ v → JointSeparated u v
  jointWords_parRole : ∀ side slot g inst, ∀ w ∈ jointWords side slot g inst,
    ∀ idx : Fin (reqParPools g inst).length, ∀ a : Role,
      jointParRoles side slot w idx = some a →
      HasRole ((reqParPools g inst).get idx) a (w.par idx)
  jointWords_parNone : ∀ side slot g inst, ∀ w ∈ jointWords side slot g inst,
    ∀ idx : Fin (reqParPools g inst).length,
      jointParRoles side slot w idx = none →
      w.par idx = emptyPW _
  jointWords_side : ∀ side slot g inst, ∀ w ∈ jointWords side slot g inst,
    ∀ c : CopyCoord, (w.loc c).isSome → c.side = side
  jointClassWt : ∀ (g : Pol) (inst : ReqInstr g),
    Fin 3 → (Fin (reqParPools g inst).length → Option Role) → ℝ
  jointClassWt_eq : ∀ side slot g inst c parRoles,
    jointClassWt g inst c parRoles =
      ∑ w ∈ (jointWords side slot g inst).filter
        (fun w => jointKind side slot w = c ∧ jointParRoles side slot w = parRoles),
        (t⁻¹) ^ (jointSpecCount w)

  /-- Left and right block rows (`5` blocks per side). -/
  LeftRow : Fin 5 → Type
  leftRowFintype : ∀ i, Fintype (LeftRow i)
  leftRowDecEq : ∀ i, DecidableEq (LeftRow i)
  leftModeCond : ∀ {i}, LeftRow i → ModeCond ModeClass
  leftSupMarks : ∀ {i}, LeftRow i → List (SupTag ModeClass)
  leftSupMarks_len : ∀ {i} (r : LeftRow i), (leftSupMarks r).length ≤ 2
  leftSupMarks_nodup_slot : ∀ {i} (r : LeftRow i), ((leftSupMarks r).map Prod.fst).Nodup
  leftSupMarks_pol : ∀ {i} (r : LeftRow i), ∀ tag ∈ leftSupMarks r,
    (match tag.2.1 with
     | .inl g => isSupPol g = true ∧ supPolWidth g ≤ slotWidth tag.1
     | .inr c => modeWidth c ≤ slotWidth tag.1)
  leftModeCond_shape : ∀ {i} (r : LeftRow i),
    match leftModeCond r with
    | .always => ∀ tag ∈ leftSupMarks r, ∃ g, tag.2.1 = .inl g
    | .off c => leftSupMarks r = [] ∨ ∃ a0, leftSupMarks r = [(modeSlot c, .inl (modePartner c), a0)]
    | .on c =>
      leftSupMarks r = [(modeSlot c, .inl (modePartner c), false)] ∨
      ∃ s a1, leftSupMarks r = [(modeSlot c, .inl (modePartner c), true), (s, .inr c, a1)]
  leftReqCalls : ∀ {i}, LeftRow i → List ReqCall
  leftReqCalls_len : ∀ {i} (r : LeftRow i), (leftReqCalls r).length ≤ 2
  leftReqCalls_pol : ∀ {i} (r : LeftRow i), ∀ rc ∈ leftReqCalls r,
    isSupPol rc.2.1 = false
  leftReqCalls_nodup_slot : ∀ {i} (r : LeftRow i),
    ((leftReqCalls r).map Prod.fst).Nodup
  leftRemCode : ∀ {i}, LeftRow i → Finset (PartialWord CopyCoord)
  leftRemCode_valid : ∀ {i} (r : LeftRow i), IsPartialCode (leftRemCode r)
  leftRemCode_side : ∀ {i} (r : LeftRow i), ∀ w ∈ leftRemCode r,
    ∀ c : CopyCoord, (w c).isSome → c.side = false

  RightRow : Fin 5 → Type
  rightRowFintype : ∀ j, Fintype (RightRow j)
  rightRowDecEq : ∀ j, DecidableEq (RightRow j)
  rightReqCalls : ∀ {j}, RightRow j → List ReqCall
  rightReqCalls_len : ∀ {j} (r : RightRow j), (rightReqCalls r).length ≤ 2
  rightReqCalls_pol : ∀ {j} (r : RightRow j), ∀ rc ∈ rightReqCalls r,
    isSupPol rc.2.1 = false
  rightReqCalls_nodup_slot : ∀ {j} (r : RightRow j),
    ((rightReqCalls r).map Prod.fst).Nodup
  rightRemCode : ∀ {j}, RightRow j → Finset (PartialWord CopyCoord)
  rightRemCode_valid : ∀ {j} (r : RightRow j), IsPartialCode (rightRemCode r)
  rightRemCode_side : ∀ {j} (r : RightRow j), ∀ w ∈ rightRemCode r,
    ∀ c : CopyCoord, (w c).isSome → c.side = true

  /-- Within every left row, the remaining word, supply mark words, and request local words
      have pairwise disjoint supports in `CopyCoord`. -/
  left_pieces_disjoint : ∀ {i} (r : LeftRow i)
    (rem : PartialWord CopyCoord) (_hrem : rem ∈ leftRemCode r)
    (supPools : Fin (leftSupMarks r).length → Pool)
    (hsupW : ∀ idx, poolWidth (supPools idx) =
      Sum.elim supPolWidth modeWidth ((leftSupMarks r).get idx).2.1)
    (supWords : ∀ idx : Fin (leftSupMarks r).length, Word5 (poolWidth (supPools idx)))
    (reqInsts : ∀ idx : Fin (leftReqCalls r).length, ReqInstr ((leftReqCalls r).get idx).2.1)
    (reqWords : ∀ idx : Fin (leftReqCalls r).length,
      JointWord (reqParPools ((leftReqCalls r).get idx).2.1 (reqInsts idx)))
    (_hreq : ∀ idx, reqWords idx ∈ jointWords false ((leftReqCalls r).get idx).1
      ((leftReqCalls r).get idx).2.1 (reqInsts idx)),
    let supEmbedded : List (PartialWord CopyCoord) :=
      List.ofFn fun idx : Fin (leftSupMarks r).length =>
        embedSlotPrefix false ((leftSupMarks r).get idx).1
          (by
            rw [hsupW idx]
            have hp := leftSupMarks_pol r _ (List.get_mem _ idx)
            cases hsrc : ((leftSupMarks r).get idx).2.1 with
            | inl g => rw [hsrc] at hp; exact hp.2
            | inr c => rw [hsrc] at hp; exact hp)
          (supWords idx)
    let reqEmbedded : List (PartialWord CopyCoord) :=
      List.ofFn fun idx : Fin (leftReqCalls r).length => (reqWords idx).loc
    (rem :: (supEmbedded ++ reqEmbedded)).Pairwise SupportDisjoint

  /-- Within every right row, the remaining word and request local words have pairwise disjoint
      supports in `CopyCoord`. -/
  right_pieces_disjoint : ∀ {j} (r : RightRow j)
    (rem : PartialWord CopyCoord) (_hrem : rem ∈ rightRemCode r)
    (reqInsts : ∀ idx : Fin (rightReqCalls r).length, ReqInstr ((rightReqCalls r).get idx).2.1)
    (reqWords : ∀ idx : Fin (rightReqCalls r).length,
      JointWord (reqParPools ((rightReqCalls r).get idx).2.1 (reqInsts idx)))
    (_hreq : ∀ idx, reqWords idx ∈ jointWords true ((rightReqCalls r).get idx).1
      ((rightReqCalls r).get idx).2.1 (reqInsts idx)),
    let reqEmbedded : List (PartialWord CopyCoord) :=
      List.ofFn fun idx : Fin (rightReqCalls r).length => (reqWords idx).loc
    (rem :: reqEmbedded).Pairwise SupportDisjoint

  /-- Left side comparison witnesses (fixed, request, or supply witness) across every distinct,
      mode-compatible pair of rows in the same block or across a comparison edge `blockEdge i₁ i₂`. -/
  left_comparison : ∀ {i₁ i₂ : Fin 5} (r₁ : LeftRow i₁) (r₂ : LeftRow i₂),
    ((i₁ = i₂ ∧ HEq r₁ r₂ → False) ∧ (i₁ = i₂ ∨ blockEdge i₁ i₂ = true) ∧
     modeCompatible (leftModeCond r₁) (leftModeCond r₂)) →
    HasRequestWitness (leftReqCalls r₁) (leftReqCalls r₂) ∨
    HasSupplyWitness (leftSupMarks r₁) (leftSupMarks r₂) ∨
    (∀ (rem₁ : PartialWord CopyCoord), rem₁ ∈ leftRemCode r₁ →
     ∀ (rem₂ : PartialWord CopyCoord), rem₂ ∈ leftRemCode r₂ →
     ∀ (sp₁ : Fin (leftSupMarks r₁).length → Pool)
       (hsw₁ : ∀ idx, poolWidth (sp₁ idx) =
         Sum.elim supPolWidth modeWidth ((leftSupMarks r₁).get idx).2.1)
       (sw₁ : ∀ idx, Word5 (poolWidth (sp₁ idx))),
       (∀ idx, HasRole (sp₁ idx) ((leftSupMarks r₁).get idx).2.2 (sw₁ idx)) →
     ∀ (sp₂ : Fin (leftSupMarks r₂).length → Pool)
       (hsw₂ : ∀ idx, poolWidth (sp₂ idx) =
         Sum.elim supPolWidth modeWidth ((leftSupMarks r₂).get idx).2.1)
       (sw₂ : ∀ idx, Word5 (poolWidth (sp₂ idx))),
       (∀ idx, HasRole (sp₂ idx) ((leftSupMarks r₂).get idx).2.2 (sw₂ idx)) →
     ∀ (ri₁ : ∀ idx : Fin (leftReqCalls r₁).length, ReqInstr ((leftReqCalls r₁).get idx).2.1)
       (rw₁ : ∀ idx, JointWord (reqParPools _ (ri₁ idx))),
       (∀ idx, rw₁ idx ∈ jointWords false ((leftReqCalls r₁).get idx).1 _ (ri₁ idx) ∧
               jointKind false ((leftReqCalls r₁).get idx).1 (rw₁ idx) = ((leftReqCalls r₁).get idx).2.2) →
     ∀ (ri₂ : ∀ idx : Fin (leftReqCalls r₂).length, ReqInstr ((leftReqCalls r₂).get idx).2.1)
       (rw₂ : ∀ idx, JointWord (reqParPools _ (ri₂ idx))),
       (∀ idx, rw₂ idx ∈ jointWords false ((leftReqCalls r₂).get idx).1 _ (ri₂ idx) ∧
               jointKind false ((leftReqCalls r₂).get idx).1 (rw₂ idx) = ((leftReqCalls r₂).get idx).2.2) →
     PWSeparated
       (mergePWList (rem₁ ::
         (List.ofFn fun idx => embedSlotPrefix false ((leftSupMarks r₁).get idx).1
           (by
             rw [hsw₁ idx]; have hp := leftSupMarks_pol r₁ _ (List.get_mem _ idx)
             cases hsrc : ((leftSupMarks r₁).get idx).2.1 with
             | inl _ => rw [hsrc] at hp; exact hp.2
             | inr _ => rw [hsrc] at hp; exact hp)
           (sw₁ idx)) ++
         (List.ofFn fun idx => (rw₁ idx).loc)))
       (mergePWList (rem₂ ::
         (List.ofFn fun idx => embedSlotPrefix false ((leftSupMarks r₂).get idx).1
           (by
             rw [hsw₂ idx]; have hp := leftSupMarks_pol r₂ _ (List.get_mem _ idx)
             cases hsrc : ((leftSupMarks r₂).get idx).2.1 with
             | inl _ => rw [hsrc] at hp; exact hp.2
             | inr _ => rw [hsrc] at hp; exact hp)
           (sw₂ idx)) ++
         (List.ofFn fun idx => (rw₂ idx).loc))))

  /-- Right side comparison witnesses (fixed or request witness) across every distinct pair
      of rows in the same block or across a comparison edge `blockEdge j₁ j₂`. -/
  right_comparison : ∀ {j₁ j₂ : Fin 5} (r₁ : RightRow j₁) (r₂ : RightRow j₂),
    ((j₁ = j₂ ∧ HEq r₁ r₂ → False) ∧ (j₁ = j₂ ∨ blockEdge j₁ j₂ = true)) →
    HasRequestWitness (rightReqCalls r₁) (rightReqCalls r₂) ∨
    (∀ (rem₁ : PartialWord CopyCoord), rem₁ ∈ rightRemCode r₁ →
     ∀ (rem₂ : PartialWord CopyCoord), rem₂ ∈ rightRemCode r₂ →
     ∀ (ri₁ : ∀ idx : Fin (rightReqCalls r₁).length, ReqInstr ((rightReqCalls r₁).get idx).2.1)
       (rw₁ : ∀ idx, JointWord (reqParPools _ (ri₁ idx))),
       (∀ idx, rw₁ idx ∈ jointWords true ((rightReqCalls r₁).get idx).1 _ (ri₁ idx) ∧
               jointKind true ((rightReqCalls r₁).get idx).1 (rw₁ idx) = ((rightReqCalls r₁).get idx).2.2) →
     ∀ (ri₂ : ∀ idx : Fin (rightReqCalls r₂).length, ReqInstr ((rightReqCalls r₂).get idx).2.1)
       (rw₂ : ∀ idx, JointWord (reqParPools _ (ri₂ idx))),
       (∀ idx, rw₂ idx ∈ jointWords true ((rightReqCalls r₂).get idx).1 _ (ri₂ idx) ∧
               jointKind true ((rightReqCalls r₂).get idx).1 (rw₂ idx) = ((rightReqCalls r₂).get idx).2.2) →
     PWSeparated
       (mergePWList (rem₁ :: List.ofFn fun idx => (rw₁ idx).loc))
       (mergePWList (rem₂ :: List.ofFn fun idx => (rw₂ idx).loc)))

  /-- Positive prices `x_s > 0`, active signature set `activeSigs`, exact integer multipliers `C_sig`,
      scale `G6 > 0`, partition sum `Z > 0`, supply/demand vector `B`, and alternatives `Alt σ`. -/
  x : Typ → ℝ
  hx_pos : ∀ s, 0 < x s
  activeSigs : Finset Sig18
  hactive_nonempty : activeSigs.Nonempty
  C_sig : Sig18 → ℕ
  hC_pos : ∀ σ ∈ activeSigs, 0 < C_sig σ
  hC_zero : ∀ σ, σ ∉ activeSigs → C_sig σ = 0
  G6 : ℝ
  hG6_pos : 0 < G6

  /-- Expanded alternatives `Alt σ` for each active signature `σ ∈ activeSigs`. -/
  Alt : Sig18 → Type
  altFintype : ∀ σ, Fintype (Alt σ)
  altDecEq : ∀ σ, DecidableEq (Alt σ)
  altBp : ∀ {σ}, Alt σ → Fin 5
  altMC : ∀ {σ}, Alt σ → ModeCond ModeClass
  altS : ∀ {σ}, Alt σ → List (SupSrc ModeClass × Role)
  altT : ∀ {σ}, Alt σ → List (Pol × Fin 3)
  altT' : ∀ {σ}, Alt σ → List (Pol × Fin 3)
  altCompat : ∀ {σ} (z : Alt σ), sigCompat σ (altS z)
  altReqL : ∀ {σ} (z : Alt σ) (idx : Fin (altT z).length),
    Σ inst : ReqInstr ((altT z).get idx).1,
      Fin (reqParPools ((altT z).get idx).1 inst).length → Option Role
  altReqR : ∀ {σ} (z : Alt σ) (idx : Fin (altT' z).length),
    Σ inst : ReqInstr ((altT' z).get idx).1,
      Fin (reqParPools ((altT' z).get idx).1 inst).length → Option Role
  alt_ext : ∀ {σ} (z₁ z₂ : Alt σ),
    altBp z₁ = altBp z₂ → altMC z₁ = altMC z₂ →
    altS z₁ = altS z₂ → altT z₁ = altT z₂ → altT' z₁ = altT' z₂ →
    HEq (altReqL z₁) (altReqL z₂) → HEq (altReqR z₁) (altReqR z₂) → z₁ = z₂

  /-- Rounded integer alternative weights `N_alt σ z` (scaled by `G6`). -/
  N_alt : ∀ σ, Alt σ → ℕ
  hV_pos : ∀ σ ∈ activeSigs, 0 < ∑ z : Alt σ, N_alt σ z

  /-- Total partition sum `Z`, type supply `B s > 0`, exact 36-type balance, and gain floor `ρ > 1`. -/
  Z : ℕ
  hZ_pos : 0 < Z
  B : Typ → ℕ
  hB_pos : ∀ s : Typ, 0 < B s
  hZ_eq : Z = ∑ σ ∈ activeSigs, C_sig σ * ∑ z : Alt σ, N_alt σ z
  hB_eq : ∀ s : Typ, B s = ∑ σ ∈ activeSigs, C_sig σ * (∑ z : Alt σ, N_alt σ z) * sigMult σ s

attribute [instance] BilateralSystem.modeClassFintype BilateralSystem.modeClassDecEq
  BilateralSystem.reqInstrFintype BilateralSystem.reqInstrDecEq
  BilateralSystem.leftRowFintype BilateralSystem.leftRowDecEq
  BilateralSystem.rightRowFintype BilateralSystem.rightRowDecEq
  BilateralSystem.altFintype BilateralSystem.altDecEq

namespace BilateralSystem

variable (sys : BilateralSystem)

/-- Width of a supply source (`SupSrc ModeClass`). -/
abbrev supSrcWidth : SupSrc sys.ModeClass → ℕ :=
  Sum.elim sys.supPolWidth sys.modeWidth

lemma leftSupMarks_width_le {i : Fin 5} (r : sys.LeftRow i)
    (idx : Fin (sys.leftSupMarks r).length) :
    sys.supSrcWidth ((sys.leftSupMarks r).get idx).2.1 ≤ slotWidth ((sys.leftSupMarks r).get idx).1 := by
  have hp := sys.leftSupMarks_pol r _ (List.get_mem _ idx)
  cases hsrc : ((sys.leftSupMarks r).get idx).2.1 with
  | inl g => rw [hsrc] at hp; exact hp.2
  | inr c => rw [hsrc] at hp; exact hp

/-- Pool total supply `B_pool k = B (k, false) + B (k, true)`. -/
def B_pool (k : Pool) : ℕ := sys.B (k, false) + sys.B (k, true)

lemma B_pool_pos (k : Pool) : 0 < sys.B_pool k := by
  unfold B_pool
  have h1 := sys.hB_pos (k, false)
  omega

/-- Exact supply+mode marginal probability `P(mc, S, σ)` for a left alternative. -/
noncomputable def altSupProb (σ : Sig18) (mc : ModeCond sys.ModeClass)
    (S : List (SupSrc sys.ModeClass × Role)) : ℝ :=
  match mc with
  | .always =>
    ((sigToList σ).zip S).foldl (fun acc p =>
      acc * match p.2.1 with
            | .inl g => sys.supProb g p.1.1
            | .inr _ => 0) 1
  | .off c =>
    match sigToList σ, S with
    | [], [] => 1 - ∑ k : Pool, ∑ l : Pool, sys.modeProb c k l
    | [(k0, _)], [(.inl _, _)] =>
      sys.supProb (sys.modePartner c) k0 - ∑ l : Pool, sys.modeProb c k0 l
    | _, _ => 0
  | .on c =>
    match sigToList σ, S with
    | [(k0, _)], [(.inl _, _)] => ∑ l : Pool, sys.modeProb c k0 l
    | [(k0, _), (k1, _)], [(.inl _, _), (.inr _, _)] => sys.modeProb c k0 k1
    | _, _ => 0

lemma altSupProb_nonneg (σ : Sig18) (mc : ModeCond sys.ModeClass)
    (S : List (SupSrc sys.ModeClass × Role)) : 0 ≤ sys.altSupProb σ mc S := by
  unfold altSupProb
  cases mc with
  | always =>
    have aux : ∀ (l : List (Typ × (SupSrc sys.ModeClass × Role))) (acc : ℝ), 0 ≤ acc →
        0 ≤ l.foldl (fun a p => a * match p.2.1 with | .inl g => sys.supProb g p.1.1 | .inr _ => 0) acc := by
      intro l
      induction l with
      | nil => intro acc h; exact h
      | cons x xs ih =>
        intro acc h
        apply ih
        refine mul_nonneg h ?_
        cases x.2.1 with
        | inl g => exact sys.supProb_nonneg g _
        | inr _ => exact le_refl (0 : ℝ)
    exact aux _ 1 zero_le_one
  | off c =>
    rcases hσ : sigToList σ with _ | ⟨⟨k0, r0⟩, _ | ⟨⟨k1, r1⟩, xs⟩⟩
    · rcases S with _ | ⟨y, ys⟩
      · dsimp only
        have hsum : (∑ k : Pool, ∑ l : Pool, sys.modeProb c k l) ≤ 1 := by
          calc (∑ k : Pool, ∑ l : Pool, sys.modeProb c k l)
              ≤ ∑ k : Pool, sys.supProb (sys.modePartner c) k :=
                Finset.sum_le_sum fun k _ => sys.modeProb_le c k
            _ = 1 := sys.supProb_sum _ (sys.modePartner_isSup c)
        linarith
      · simp
    · rcases S with _ | ⟨⟨y1, y2⟩, _ | ⟨z, zs⟩⟩
      · simp
      · cases y1 with
        | inl g => dsimp only; linarith [sys.modeProb_le c k0]
        | inr _ => simp
      · simp
    · simp
  | on c =>
    rcases hσ : sigToList σ with _ | ⟨⟨k0, r0⟩, _ | ⟨⟨k1, r1⟩, _ | ⟨x2, xs2⟩⟩⟩
    · simp
    · rcases S with _ | ⟨⟨y1, y2⟩, _ | ⟨z, zs⟩⟩
      · simp
      · cases y1 with
        | inl g => dsimp only; exact Finset.sum_nonneg fun l _ => sys.modeProb_nonneg c k0 l
        | inr _ => simp
      · simp
    · rcases S with _ | ⟨⟨y1, y2⟩, _ | ⟨⟨z1, z2⟩, _ | ⟨w, ws⟩⟩⟩
      · simp
      · simp
      · cases y1 with
        | inl g =>
          cases z1 with
          | inl _ => simp
          | inr _ => dsimp only; exact sys.modeProb_nonneg c k0 k1
        | inr _ => simp
      · simp
    · simp

/-- Exact parent demand count `r_s(z)` of type `s` across all non-omitted left and right requests of `z`. -/
def altParDemand {σ : Sig18} (z : sys.Alt σ) (s : Typ) : ℕ :=
  (∑ idx : Fin (sys.altT z).length,
    let req := sys.altReqL z idx
    let pools := sys.reqParPools ((sys.altT z).get idx).1 req.1
    (Finset.univ.filter fun p : Fin pools.length =>
      (req.2 p).map (fun a => (pools.get p, a)) = some s).card) +
  (∑ idx : Fin (sys.altT' z).length,
    let req := sys.altReqR z idx
    let pools := sys.reqParPools ((sys.altT' z).get idx).1 req.1
    (Finset.univ.filter fun p : Fin pools.length =>
      (req.2 p).map (fun a => (pools.get p, a)) = some s).card)

/-- Left rows of block `leftBlock bp` matching mode condition `mc`, supply sequence `S`, and request sequence `T`. -/
def leftTable (bp : Fin 5) (mc : ModeCond sys.ModeClass)
    (S : List (SupSrc sys.ModeClass × Role)) (T : List (Pol × Fin 3)) :
    Finset (sys.LeftRow (leftBlock bp)) :=
  Finset.univ.filter fun r =>
    sys.leftModeCond r = mc ∧
    ((sys.leftSupMarks r).map fun t => t.2) = S ∧
    ((sys.leftReqCalls r).map fun t => t.2) = T

/-- Right rows of block `rightBlock bp` matching request sequence `T'`. -/
def rightTable (bp : Fin 5) (T' : List (Pol × Fin 3)) :
    Finset (sys.RightRow (rightBlock bp)) :=
  Finset.univ.filter fun r =>
    ((sys.rightReqCalls r).map fun t => t.2) = T'

/-- Exact unrounded weight of an expanded alternative `z : sys.Alt σ` (including prices `x_s`). -/
noncomputable def altExactWt {σ : Sig18} (z : sys.Alt σ) : ℝ :=
  (∑ r ∈ sys.leftTable (sys.altBp z) (sys.altMC z) (sys.altS z) (sys.altT z),
      pwWeight sys.t (sys.leftRemCode r)) *
  (∑ r' ∈ sys.rightTable (sys.altBp z) (sys.altT' z),
      pwWeight sys.t (sys.rightRemCode r')) *
  sys.altSupProb σ (sys.altMC z) (sys.altS z) *
  (∏ idx : Fin (sys.altT z).length,
      let g := ((sys.altT z).get idx).1
      let c := ((sys.altT z).get idx).2
      let req := sys.altReqL z idx
      let pools := sys.reqParPools g req.1
      sys.reqProb g req.1 * sys.jointClassWt g req.1 c req.2 *
        ∏ p : Fin pools.length,
          Option.elim (req.2 p) (1 : ℝ) (fun a => sys.x (pools.get p, a))) *
  (∏ idx : Fin (sys.altT' z).length,
      let g := ((sys.altT' z).get idx).1
      let c := ((sys.altT' z).get idx).2
      let req := sys.altReqR z idx
      let pools := sys.reqParPools g req.1
      sys.reqProb g req.1 * sys.jointClassWt g req.1 c req.2 *
        ∏ p : Fin pools.length,
          Option.elim (req.2 p) (1 : ℝ) (fun a => sys.x (pools.get p, a)))

end BilateralSystem

/-- A `CertifiedBilateralSystem` bundles a `BilateralSystem` together with the three
    certificate inequalities: lower-bound soundness of `N_alt`, exact 36-type balance,
    and strict gain `ρ > 1` on every active signature! -/
structure CertifiedBilateralSystem extends BilateralSystem where
  hN_le : ∀ σ ∈ activeSigs, ∀ z : Alt σ,
    (N_alt σ z : ℝ) / G6 ≤ toBilateralSystem.altExactWt z
  hBalance : ∀ s : Typ,
    B s = ∑ σ ∈ activeSigs, C_sig σ * ∑ z : Alt σ, N_alt σ z * toBilateralSystem.altParDemand z s
  ρ : ℝ
  hρ_gt : 1 < ρ
  hGain : ∀ σ ∈ activeSigs,
    ρ ≤ ((Z : ℝ) / (G6 * (C_sig σ : ℝ))) *
      ((sigToList σ).map fun s =>
        (B s : ℝ) / ((toBilateralSystem.B_pool s.1 : ℝ) * x s)).prod

end C9aShannon
