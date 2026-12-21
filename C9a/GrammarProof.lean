module

public import C9a.JointEmbed
public import C9a.GrammarData

@[expose] public section

namespace C9aShannon.Grammar

open C9aShannon C9aShannon.Factors C9aShannon.Side9 C9aShannon.RefDAG
open C9aShannon.JointData C9aShannon.JointCodes C9aShannon.JointEmbed C9aShannon.GrammarData C9aShannon.FastLookup

/-!
# Pillar 5a: 778-State Post-Edit Grammar & Non-Touch Separation (`C9a/GrammarProof.lean`)

Kernel-verifies all 778 reachable post-edit grammar states (`GrammarData.states`), their widths,
parities, mark-at-offset-0 & single-closed invariants, leading free-prefix widths, exact bottom-up
polynomial DP `statePoly`, and all 9,230 minimal non-touch pairs `disjPairs` → `disjMask`.

Provides:
1. `remCode side slot offset st hoff : Finset (PartialWord CopyCoord)` with `IsPartialCode`,
   exact support confinement (free prefix `[offset .. offset + freePref]` untouched, `closedPriv`
   only when `stateHasClosed st = true`), and exact `pwWeight t = polyEval t (statePoly[st]!)`.
2. `SlotMatchesState side slot offset st w_full` unifying `remCode` + `markQ` overlays.
3. `disjBit_sound`: whenever `disjBit x y = true`, any two matching completed words at the same
   `(side, slot, offset)` are `PWSeparated`!
-/

/-! ## 1. Parity & `AgreesOn` Helpers -/

/-- `sub` agrees with `full` on every coordinate specified by `sub`. -/
def AgreesOn {ι : Type*} (sub full : PartialWord ι) : Prop :=
  ∀ c a, sub c = some a → full c = some a

lemma agreesOn_refl {ι : Type*} (w : PartialWord ι) : AgreesOn w w := fun _ _ h => h

lemma agreesOn_trans {ι : Type*} {a b c : PartialWord ι}
    (h1 : AgreesOn a b) (h2 : AgreesOn b c) : AgreesOn a c :=
  fun x v hx => h2 x v (h1 x v hx)

lemma agreesOn_mergePW_left {ι : Type*} (u v : PartialWord ι) :
    AgreesOn u (mergePW u v) :=
  fun _ _ h => mergePW_eq_left h

lemma agreesOn_mergePW_right {ι : Type*} {u v : PartialWord ι} (hd : SupportDisjoint u v) :
    AgreesOn v (mergePW u v) :=
  fun _ _ h => mergePW_eq_right hd h

lemma agreesOn_mergePWList_of_mem {ι : Type*} {ws : List (PartialWord ι)}
    (hpw : ws.Pairwise SupportDisjoint) {w : PartialWord ι} (hw : w ∈ ws) :
    AgreesOn w (mergePWList ws) :=
  fun _ _ ha => mergePWList_eq_of_mem hpw hw ha

lemma pwSeparated_of_agreesOn {ι : Type*} {u₁ u₂ w₁ w₂ : PartialWord ι}
    (h1 : AgreesOn u₁ w₁) (h2 : AgreesOn u₂ w₂) (hsep : PWSeparated u₁ u₂) :
    PWSeparated w₁ w₂ := by
  rcases hsep with ⟨c, a, b, ha, hb, hna⟩
  exact ⟨c, a, b, h1 c a ha, h2 c b hb, hna⟩

/-- Odd-parity membership predicate `O_w`: every group in `seedEven ∪ seedOdd` with an odd number
    of `seedOdd` groups. -/
def InOddSet {w : ℕ} (v : Fin w → Fin 5 → Fin 7) : Prop :=
  (∀ g : Fin w, v g ∈ seedEven ∨ v g ∈ seedOdd) ∧
  (open scoped Classical in (Finset.univ.filter fun g : Fin w => v g ∈ seedOdd).card % 2 = 1)

private theorem seedEven_odd_factors_sep :
    factorSepBool 1 2 = true ∧ factorSepBool 1 3 = true := by decide +kernel

lemma seedEven_seedOdd_sep {x y : Fin 5 → Fin 7} (hx : x ∈ seedEven) (hy : y ∈ seedOdd) :
    PWSeparated (fun j => some (x j)) (fun j => some (y j)) := by
  unfold seedEven at hx
  unfold seedOdd at hy
  unfold finsetOf5 at hx hy
  rw [List.mem_toFinset, List.mem_map] at hx hy
  rcases hx with ⟨px, hpx, rfl⟩
  rcases hy with ⟨py, hpy, rfl⟩
  rw [List.mem_append] at hpy
  have hadj : adj5 px py = false := by
    rcases hpy with h2 | h3
    · exact factorSepBool_sound seedEven_odd_factors_sep.1 px hpx py h2
    · exact factorSepBool_sound seedEven_odd_factors_sep.2 px hpx py h3
  exact (pwSeparated_pwOf5_iff px py).mpr hadj

lemma even_odd_sep {w : ℕ} {u v : Fin w → Fin 5 → Fin 7}
    (hu : InEvenSet seedEven seedOdd u) (hv : InOddSet v) :
    PWSeparated (fun p : Fin w × Fin 5 => some (u p.1 p.2))
                (fun p : Fin w × Fin 5 => some (v p.1 p.2)) := by
  open scoped Classical in
  have hex : ∃ g : Fin w, (u g ∈ seedOdd ∧ v g ∉ seedOdd) ∨ (u g ∉ seedOdd ∧ v g ∈ seedOdd) := by
    by_contra hnone
    push Not at hnone
    have heq : (Finset.univ.filter fun g : Fin w => u g ∈ seedOdd) =
        (Finset.univ.filter fun g : Fin w => v g ∈ seedOdd) := by
      ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hg := hnone g
      tauto
    have h1 := hu.2; have h2 := hv.2; rw [heq] at h1; omega
  rcases hex with ⟨g, ⟨huo, hvn⟩ | ⟨hun, hvo⟩⟩
  · have hve : v g ∈ seedEven := by rcases hv.1 g with h | h; exact h; exact absurd h hvn
    rcases pwSeparated_symm (seedEven_seedOdd_sep hve huo) with ⟨j, a, b, ha, hb, hna⟩
    exact ⟨(g, j), a, b, ha, hb, hna⟩
  · have hue : u g ∈ seedEven := by rcases hu.1 g with h | h; exact h; exact absurd h hun
    rcases seedEven_seedOdd_sep hue hvo with ⟨j, a, b, ha, hb, hna⟩
    exact ⟨(g, j), a, b, ha, hb, hna⟩

/-- Concatenate two full group-functions `Fin w₁ → Fin 5 → Fin 7` and `Fin w₂ → Fin 5 → Fin 7`. -/
def concatGroups {w₁ w₂ : ℕ} (u : Fin w₁ → Fin 5 → Fin 7) (v : Fin w₂ → Fin 5 → Fin 7) :
    Fin (w₁ + w₂) → Fin 5 → Fin 7 :=
  fun g => if h : g.val < w₁ then u ⟨g.val, h⟩ else v ⟨g.val - w₁, by omega⟩

lemma concatGroups_odd_card {w₁ w₂ : ℕ} (u : Fin w₁ → Fin 5 → Fin 7) (v : Fin w₂ → Fin 5 → Fin 7) :
    open scoped Classical in
    (Finset.univ.filter fun g : Fin (w₁ + w₂) => concatGroups u v g ∈ seedOdd).card =
      (Finset.univ.filter fun g : Fin w₁ => u g ∈ seedOdd).card +
      (Finset.univ.filter fun g : Fin w₂ => v g ∈ seedOdd).card := by
  open scoped Classical in
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
  rw [Fintype.sum_equiv finSumFinEquiv.symm _
    (fun s => match s with
      | Sum.inl g => if u g ∈ seedOdd then 1 else 0
      | Sum.inr g => if v g ∈ seedOdd then 1 else 0)
    (fun g => by
      by_cases hg : g.val < w₁
      · have hs : finSumFinEquiv.symm g = Sum.inl ⟨g.val, hg⟩ := by
          apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; ext; simp [finSumFinEquiv]
        rw [hs]; simp [concatGroups, hg]
      · have hs : finSumFinEquiv.symm g = Sum.inr ⟨g.val - w₁, by omega⟩ := by
          apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; ext; simp [finSumFinEquiv]; omega
        rw [hs]; simp [concatGroups, hg])]
  rw [Fintype.sum_sum_type]

lemma agreesOn_embedSlotSlice_concat {side : Bool} {slot : Slot} {offset w₁ w₂ : ℕ}
    (h1 : offset + w₁ ≤ slotWidth slot)
    (h2 : offset + w₁ + w₂ ≤ slotWidth slot)
    {u : Fin w₁ → Fin 5 → Fin 7} {v : Fin w₂ → Fin 5 → Fin 7} {w_full : PartialWord CopyCoord}
    (hu : AgreesOn (embedSlotSlice side slot offset h1 (fun p => some (u p.1 p.2))) w_full)
    (hv : AgreesOn (embedSlotSlice side slot (offset + w₁) h2 (fun p => some (v p.1 p.2))) w_full) :
    AgreesOn (embedSlotSlice side slot offset (by omega)
      (fun p : Fin (w₁ + w₂) × Fin 5 => some (concatGroups u v p.1 p.2))) w_full := by
  intro c a hc
  cases c with
  | reqPriv _ _ _ _ _ => simp [embedSlotSlice] at hc
  | closedPriv _ _ _ _ => simp [embedSlotSlice] at hc
  | slot b s g j =>
    unfold embedSlotSlice at hc
    split_ifs at hc with hcond
    rcases hcond with ⟨rfl, rfl, hlo, hhi⟩
    by_cases hlt : g.val - offset < w₁
    · apply hu (.slot b s g j) a
      unfold embedSlotSlice
      have hc1 : b = b ∧ s = s ∧ offset ≤ g.val ∧ g.val < offset + w₁ := ⟨rfl, rfl, hlo, by omega⟩
      rw [dite_eq_left_of_eq_true (eq_true hc1)]
      simpa [concatGroups, hlt] using hc
    · apply hv (.slot b s g j) a
      unfold embedSlotSlice
      have hc2 : b = b ∧ s = s ∧ offset + w₁ ≤ g.val ∧ g.val < offset + w₁ + w₂ :=
        ⟨rfl, rfl, by omega, by omega⟩
      rw [dite_eq_left_of_eq_true (eq_true hc2)]
      have hsub : g.val - offset - w₁ = g.val - (offset + w₁) := by omega
      simpa [concatGroups, hlt, hsub] using hc

/-! ## 2. Verified Grammar Structural & Separation Checks (`decide +kernel` over `T8`) -/

/-- Symmetric non-touch lookup in `GrammarData.disjMaskT` (`O(4)` `T8.get`). -/
def disjBit (x y : ℕ) : Bool :=
  Nat.blt x numStates && Nat.blt y numStates && fastBit (disjMaskAt x) y

/-- Seed parity lookup (`1` for `N`, `-1` for `A, D`, `0` otherwise). -/
def seedParVal (k : ℕ) : Int :=
  match k with
  | 1 => 1
  | 2 => -1
  | 3 => -1
  | _ => 0

def stateMark (st : ℕ) : Option (ℕ × Bool) := (stateMetaAt st).1
def stateHasClosed (st : ℕ) : Bool := (stateMetaAt st).2.1
def stateFreePrefix (st : ℕ) : ℕ := (stateMetaAt st).2.2
def statePoly (st : ℕ) : Poly := statePolyAt st

/-- Check pairwise `disjBit` inside a list of `add` children. -/
def checkAddChildrenDisj : List ℕ → Bool
  | [] => true
  | c :: rest => rest.all (fun c' => disjBit c c') && checkAddChildrenDisj rest

/-- Full structural validation of all 778 grammar states (DAG order, widths, parities, marks, closed). -/
def checkGrammarStruct : Bool :=
  (List.range numStates).all fun st =>
    let w := stateWidthAt st
    let p := stateParityAt st
    match statesAt st with
    | .seed k => decide (k < 7) && (w == 1) && (p == seedParVal k)
    | .side9 _ => (w == 9) && (p == 0)
    | .closed is3 _ => (w == closedWidth is3) && (p == 0)
    | .wild ww => decide (0 < ww) && (w == ww) && (p == 0)
    | .mark ww _ => decide (0 < ww) && (w == ww) && (p == 0)
    | .mul a b =>
      decide (a < st) && decide (b < st) &&
      (w == stateWidthAt a + stateWidthAt b) &&
      (p == stateParityAt a * stateParityAt b) &&
      ((stateMetaAt b).1.isNone) &&
      !((stateMetaAt a).2.1 && (stateMetaAt b).2.1)
    | .add cs =>
      !cs.isEmpty &&
      cs.all (fun c => decide (c < st) && (stateWidthAt c == w) && (stateMetaAt c).1.isNone) &&
      checkAddChildrenDisj cs &&
      (if cs.all (fun c => stateParityAt c == 1) then p == 1
       else if cs.all (fun c => stateParityAt c == -1) then p == -1
       else p == 0)

/-- Verify a single non-touch pair `(x, y)` using only strictly smaller `(x' + y')` bits or base rules. -/
def checkDisjPair (x y : ℕ) : Bool :=
  decide (x < numStates) && decide (y < numStates) && decide (x < y) &&
  (stateWidthAt x == stateWidthAt y) &&
  (let px := stateParityAt x
   let py := stateParityAt y
   (px == 1 && py == -1) || (px == -1 && py == 1) ||
   match statesAt x, statesAt y with
   | .add cs, _ => cs.all fun c => disjBit c y
   | _, .add cs => cs.all fun c => disjBit x c
   | .mul x1 x2, .mul y1 y2 =>
     (stateWidthAt x1 == stateWidthAt y1) && (disjBit x1 y1 || disjBit x2 y2)
   | .seed kx, .seed ky => factorSepBool kx ky
   | .side9 bx, .side9 by_ => bx != by_
   | .closed ix bx, .closed iy by_ => (ix == iy) && (bx != by_)
   | .side9 true, _ => py == 1
   | .closed _ true, _ => py == 1
   | .mark _ true, _ => py == 1
   | _, .side9 true => px == 1
   | _, .closed _ true => px == 1
   | _, .mark _ true => px == 1
   | _, _ => false)

/-- Check all set bits of row `x` in `disjMaskT` (`2^10 = 1024 > 778`) for symmetry, irreflexivity, and `checkDisjPair`. -/
def checkDisjRow (x : ℕ) : Bool :=
  allSetBits 10 (disjMaskAt x) 0 fun y =>
    Nat.blt y numStates &&
    fastBit (disjMaskAt y) x &&
    (if Nat.blt x y then checkDisjPair x y else Nat.blt y x)

private theorem grammar_struct_ok : checkGrammarStruct = true := by decide +kernel
private theorem disj_rows_ok : (List.range numStates).all checkDisjRow = true := by decide +kernel
private theorem stateParity_rng_ok :
    (List.range numStates).all (fun s => stateParityAt s == -1 || stateParityAt s == 0 || stateParityAt s == 1) = true := by
  decide +kernel
private theorem stateFreePrefix_le_width_ok :
    (List.range numStates).all (fun s => decide (stateFreePrefix s ≤ stateWidthAt s)) = true := by
  decide +kernel

private lemma disj_row_bit_props {x y : ℕ} (h : disjBit x y = true) :
    x < numStates ∧ y < numStates ∧ fastBit (disjMaskAt y) x = true ∧
    (if Nat.blt x y then checkDisjPair x y else Nat.blt y x) = true := by
  unfold disjBit at h
  simp only [Bool.and_eq_true] at h
  have hx : x < numStates := Nat.blt_eq.mp h.1.1
  have hy : y < numStates := Nat.blt_eq.mp h.1.2
  have hy10 : y < 2 ^ 10 := by unfold numStates at hy; omega
  have hbit : (disjMaskAt x).testBit y = true := by rw [← fastBit_eq_testBit]; exact h.2
  have hrow := List.all_eq_true.mp disj_rows_ok x (List.mem_range.mpr hx)
  have hres := allSetBits_sound 10 (disjMaskAt x) 0
    (fun z => Nat.blt z numStates && fastBit (disjMaskAt z) x &&
      (if Nat.blt x z then checkDisjPair x z else Nat.blt z x)) hrow y hy10 hbit
  simp only [Bool.and_eq_true, Nat.zero_add] at hres
  exact ⟨hx, hy, hres.1.2, hres.2⟩

lemma disjBit_symm (x y : ℕ) : disjBit x y = disjBit y x := by
  cases h1 : disjBit x y with
  | true =>
    rcases disj_row_bit_props h1 with ⟨hx, hy, hrev, _⟩
    unfold disjBit
    simp [Nat.blt_eq.mpr hx, Nat.blt_eq.mpr hy, hrev]
  | false =>
    cases h2 : disjBit y x with
    | false => rfl
    | true =>
      rcases disj_row_bit_props h2 with ⟨hy, hx, hrev, _⟩
      have h1' : disjBit x y = true := by
        unfold disjBit; simp [Nat.blt_eq.mpr hx, Nat.blt_eq.mpr hy, hrev]
      rw [h1] at h1'; cases h1'

lemma disjBit_irrefl {x : ℕ} (h : disjBit x x = true) : False := by
  have hp := (disj_row_bit_props h).2.2.2
  have hlt : Nat.blt x x = false := by
    cases hb : Nat.blt x x; rfl; exact absurd (Nat.blt_eq.mp hb) (Nat.lt_irrefl x)
  rw [hlt] at hp; simp at hp

lemma checkDisjPair_of_disjBit {x y : ℕ} (hlt : x < y) (h : disjBit x y = true) :
    checkDisjPair x y = true := by
  have hp := (disj_row_bit_props h).2.2.2
  rw [Nat.blt_eq.mpr hlt] at hp
  simpa using hp

/-! ## 3. Completed Slot-Word Semantics `SlotMatchesState` & `disjBit_sound` -/

/-- When a completed partial word `w_full : PartialWord CopyCoord` realizes grammar state `st < 778`
    at `(side, slot, offset)` (with `offset + stateWidth[st] ≤ slotWidth slot`). -/
def SlotMatchesState (side : Bool) (slot : Slot) :
    (st : ℕ) → (offset : ℕ) → PartialWord CopyCoord → Prop
  | st, offset, w_full =>
    if _hst : st < numStates then
      match statesAt st with
      | .seed k =>
        if hk : k < 7 then
          if hoff : offset + 1 ≤ slotWidth slot then
            ∃ u ∈ (rawSeedBlock ⟨k, hk⟩).words, AgreesOn (embedSlotSlice side slot offset hoff u) w_full
          else False
        else False
      | .side9 isQ =>
        if hoff : offset + 9 ≤ slotWidth slot then
          ∃ u ∈ (if isQ then side9Code.roleQ else side9Code.roleP),
            AgreesOn (embedSlotSlice side slot offset hoff u) w_full
        else False
      | .closed is3 isQ =>
        if hoff : offset + closedWidth is3 ≤ slotWidth slot then
          ∃ u ∈ closedCode side slot offset is3 isQ hoff, AgreesOn u w_full
        else False
      | .wild _ => True
      | .mark w isQ =>
        if isQ then
          if hoff : offset + w ≤ slotWidth slot then
            ∀ v : Fin w → Fin 5 → Fin 7, InEvenSet seedEven seedOdd v →
              PWSeparated w_full (embedSlotSlice side slot offset hoff (fun p => some (v p.1 p.2)))
          else False
        else True
      | .mul a b =>
        if _ha : a < st then
          if _hb : b < st then
            SlotMatchesState side slot a offset w_full ∧
            SlotMatchesState side slot b (offset + stateWidthAt a) w_full
          else False
        else False
      | .add cs =>
        ∃ c ∈ cs, ∃ _hc : c < st, SlotMatchesState side slot c offset w_full
    else False
termination_by st => st
decreasing_by
  · assumption
  · assumption
  · assumption

/-- Helper: extract structural facts from `grammar_struct_ok` for any `st < 778`. -/
lemma grammar_struct_at {st : ℕ} (hst : st < numStates) :
    let w := stateWidthAt st
    let p := stateParityAt st
    match statesAt st with
    | .seed k => k < 7 ∧ w = 1 ∧ p = seedParVal k
    | .side9 _ => w = 9 ∧ p = 0
    | .closed is3 _ => w = closedWidth is3 ∧ p = 0
    | .wild ww => 0 < ww ∧ w = ww ∧ p = 0
    | .mark ww _ => 0 < ww ∧ w = ww ∧ p = 0
    | .mul a b =>
      a < st ∧ b < st ∧
      w = stateWidthAt a + stateWidthAt b ∧
      p = stateParityAt a * stateParityAt b ∧
      (stateMetaAt b).1 = none ∧
      ¬ ((stateMetaAt a).2.1 = true ∧ (stateMetaAt b).2.1 = true)
    | .add cs =>
      cs ≠ [] ∧
      (∀ c ∈ cs, c < st ∧ stateWidthAt c = w ∧ (stateMetaAt c).1 = none) ∧
      checkAddChildrenDisj cs = true ∧
      (if cs.all (fun c => stateParityAt c == 1) then p = 1
       else if cs.all (fun c => stateParityAt c == -1) then p = -1
       else p = 0) := by
  have hg := grammar_struct_ok
  unfold checkGrammarStruct at hg
  have hst' := List.all_eq_true.mp hg st (List.mem_range.mpr hst)
  dsimp only at hst' ⊢
  cases hs : statesAt st with
  | seed k =>
    rw [hs] at hst'; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hst'
    exact ⟨hst'.1.1, hst'.1.2, hst'.2⟩
  | side9 isQ =>
    rw [hs] at hst'; simp only [Bool.and_eq_true, beq_iff_eq] at hst'; exact hst'
  | closed is3 isQ =>
    rw [hs] at hst'; simp only [Bool.and_eq_true, beq_iff_eq] at hst'; exact hst'
  | wild ww =>
    rw [hs] at hst'; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hst'
    exact ⟨hst'.1.1, hst'.1.2, hst'.2⟩
  | mark ww isQ =>
    rw [hs] at hst'; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hst'
    exact ⟨hst'.1.1, hst'.1.2, hst'.2⟩
  | mul a b =>
    rw [hs] at hst'; simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_true_eq, beq_iff_eq, Option.isNone_iff_eq_none] at hst'
    refine ⟨hst'.1.1.1.1.1, hst'.1.1.1.1.2, hst'.1.1.1.2, hst'.1.1.2, hst'.1.2, ?_⟩
    rintro ⟨h1, h2⟩; rcases hst'.2 with hf | hf <;> [rw [h1] at hf; rw [h2] at hf] <;> cases hf
  | add cs =>
    rw [hs] at hst'; simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true, decide_eq_true_eq, beq_iff_eq, Option.isNone_iff_eq_none] at hst'
    refine ⟨hst'.1.1.1, ?_, hst'.1.2, ?_⟩
    · intro c hc
      have hci := hst'.1.1.2 c hc
      exact ⟨hci.1.1, hci.1.2, hci.2⟩
    · have h4 := hst'.2
      simp only [List.all_eq_true, beq_iff_eq] at h4 ⊢
      split_ifs at h4 ⊢ <;> exact beq_iff_eq.mp h4

/-- Parity soundness: `stateParity[st] = 1` (resp. `-1`) implies `SlotMatchesState` yields an
    `InEvenSet` (resp. `InOddSet`) full word agreeing with `w_full` on `[offset .. offset + w)`! -/
theorem slotMatches_parity (side : Bool) (slot : Slot) :
    ∀ (st : ℕ) (_hst : st < numStates) (offset : ℕ)
      (hoff : offset + stateWidthAt st ≤ slotWidth slot) {w_full : PartialWord CopyCoord},
      SlotMatchesState side slot st offset w_full →
      (stateParityAt st = 1 →
        ∃ v : Fin (stateWidthAt st) → Fin 5 → Fin 7,
          InEvenSet seedEven seedOdd v ∧
          AgreesOn (embedSlotSlice side slot offset hoff (fun p => some (v p.1 p.2))) w_full) ∧
      (stateParityAt st = -1 →
        ∃ v : Fin (stateWidthAt st) → Fin 5 → Fin 7,
          InOddSet v ∧
          AgreesOn (embedSlotSlice side slot offset hoff (fun p => some (v p.1 p.2))) w_full) := by
  intro st
  induction st using Nat.strong_induction_on with
  | ind st ih =>
    intro hst offset hoff w_full hmatch
    have hstruct := grammar_struct_at hst
    unfold SlotMatchesState at hmatch
    rw [dite_eq_left hst] at hmatch
    split at hmatch
    · rename_i k hdef
      rw [hdef] at hstruct
      rcases hstruct with ⟨hk, hw, hp⟩
      rw [dite_eq_left hk, dite_eq_left (by omega)] at hmatch
      rcases hmatch with ⟨u, hu, hag⟩
      constructor <;> intro hpeq
      · -- `p = 1 → k = 1` (`seedEven`)
        have hk1 : k = 1 := by
          rw [hp] at hpeq; unfold seedParVal at hpeq
          match k with | 1 => rfl | 0 => simp at hpeq | 2 => simp at hpeq | 3 => simp at hpeq | _ + 4 => simp at hpeq
        subst hk1
        have hf1 : FactorsData.allFactors[1]! = FactorsData.factor_1 := rfl
        simp only [rawSeedBlock, codedBlockRaw, hf1, List.mem_toFinset, List.mem_map] at hu
        rcases hu with ⟨x, hx, rfl⟩
        refine ⟨fun _ => decode5 x, ?_, ?_⟩
        · have hx_even : decode5 x ∈ seedEven := by simp [seedEven, finsetOf5]; exact ⟨x, hx, rfl⟩
          refine ⟨fun _ => Or.inl hx_even, ?_⟩
          open scoped Classical in
          have hnot : decode5 x ∉ seedOdd := by
            intro ho
            exact pwSeparated_ne (seedEven_seedOdd_sep hx_even ho) rfl
          have hf : (Finset.univ.filter fun _ : Fin (stateWidthAt st) => decode5 x ∈ seedOdd) = ∅ := by
            ext g; simp [hnot]
          rw [hf]; simp
        · intro c a hc; apply hag c a
          cases c with
          | reqPriv _ _ _ _ _ => simp [embedSlotSlice] at hc
          | closedPriv _ _ _ _ => simp [embedSlotSlice] at hc
          | slot b s g j =>
            unfold embedSlotSlice at hc ⊢
            split_ifs at hc with hcond
            have hc' : b = side ∧ s = slot ∧ offset ≤ g.val ∧ g.val < offset + 1 := by
              rcases hcond with ⟨rfl, rfl, h1, h2⟩; exact ⟨rfl, rfl, h1, by omega⟩
            rw [dite_eq_left hc']; simpa [word5Of1] using hc
      · -- `p = -1 → k = 2 ∨ k = 3` (`seedOdd`)
        have hk23 : k = 2 ∨ k = 3 := by
          rw [hp] at hpeq; unfold seedParVal at hpeq
          match k with | 2 => left; rfl | 3 => right; rfl | 0 => simp at hpeq | 1 => simp at hpeq | _ + 4 => simp at hpeq
        have hodd_x : ∃ x, u = word5Of1 x ∧ decode5 x ∈ seedOdd := by
          rcases hk23 with rfl | rfl
          · have hf2 : FactorsData.allFactors[2]! = FactorsData.factor_2 := rfl
            simp only [rawSeedBlock, codedBlockRaw, hf2, List.mem_toFinset, List.mem_map] at hu
            rcases hu with ⟨x, hx, rfl⟩
            exact ⟨x, rfl, by simp [seedOdd, finsetOf5]; exact Or.inl ⟨x, hx, rfl⟩⟩
          · have hf3 : FactorsData.allFactors[3]! = FactorsData.factor_3 := rfl
            simp only [rawSeedBlock, codedBlockRaw, hf3, List.mem_toFinset, List.mem_map] at hu
            rcases hu with ⟨x, hx, rfl⟩
            exact ⟨x, rfl, by simp [seedOdd, finsetOf5]; exact Or.inr ⟨x, hx, rfl⟩⟩
        rcases hodd_x with ⟨x, rfl, hxodd⟩
        refine ⟨fun _ => decode5 x, ?_, ?_⟩
        · refine ⟨fun _ => Or.inr hxodd, ?_⟩
          open scoped Classical in
          have hf : (Finset.univ.filter fun _ : Fin (stateWidthAt st) => decode5 x ∈ seedOdd) = Finset.univ := by
            ext g; simp [hxodd]
          rw [hf, Finset.card_univ, Fintype.card_fin, hw]
        · intro c a hc; apply hag c a
          cases c with
          | reqPriv _ _ _ _ _ => simp [embedSlotSlice] at hc
          | closedPriv _ _ _ _ => simp [embedSlotSlice] at hc
          | slot b s g j =>
            unfold embedSlotSlice at hc ⊢
            split_ifs at hc with hcond
            have hc' : b = side ∧ s = slot ∧ offset ≤ g.val ∧ g.val < offset + 1 := by
              rcases hcond with ⟨rfl, rfl, h1, h2⟩; exact ⟨rfl, rfl, h1, by omega⟩
            rw [dite_eq_left hc']; simpa [word5Of1] using hc
    · rename_i isQ hdef; rw [hdef] at hstruct; constructor <;> intro hp <;> omega
    · rename_i is3 isQ hdef; rw [hdef] at hstruct; constructor <;> intro hp <;> omega
    · rename_i ww hdef; rw [hdef] at hstruct; constructor <;> intro hp <;> omega
    · rename_i ww isQ hdef; rw [hdef] at hstruct; constructor <;> intro hp <;> omega
    · -- `mul a b`
      rename_i a b hdef
      rw [hdef] at hstruct
      rcases hstruct with ⟨ha, hb, hw, hp, _, _⟩
      rw [dite_eq_left ha, dite_eq_left hb] at hmatch
      have iha := ih a ha (by omega) offset (by omega) hmatch.1
      have ihb := ih b hb (by omega) (offset + stateWidthAt a) (by omega) hmatch.2
      have hpar_rng : ∀ s < numStates, stateParityAt s = -1 ∨ stateParityAt s = 0 ∨ stateParityAt s = 1 := by
        intro s hs
        have h := List.all_eq_true.mp stateParity_rng_ok s (List.mem_range.mpr hs)
        simp only [Bool.or_eq_true, beq_iff_eq] at h; tauto
      have hpa := hpar_rng a (by omega)
      have hpb := hpar_rng b (by omega)
      have cast_even : ∀ {w1 w2 : ℕ} (heq : w1 = w2)
          (h1 : offset + w1 ≤ slotWidth slot) (h2 : offset + w2 ≤ slotWidth slot),
          (∃ v : Fin w1 → Fin 5 → Fin 7, InEvenSet seedEven seedOdd v ∧
            AgreesOn (embedSlotSlice side slot offset h1 (fun p => some (v p.1 p.2))) w_full) →
          ∃ v : Fin w2 → Fin 5 → Fin 7, InEvenSet seedEven seedOdd v ∧
            AgreesOn (embedSlotSlice side slot offset h2 (fun p => some (v p.1 p.2))) w_full := by
        intro w1 w2 heq h1 h2 h; subst heq; exact h
      have cast_odd : ∀ {w1 w2 : ℕ} (heq : w1 = w2)
          (h1 : offset + w1 ≤ slotWidth slot) (h2 : offset + w2 ≤ slotWidth slot),
          (∃ v : Fin w1 → Fin 5 → Fin 7, InOddSet v ∧
            AgreesOn (embedSlotSlice side slot offset h1 (fun p => some (v p.1 p.2))) w_full) →
          ∃ v : Fin w2 → Fin 5 → Fin 7, InOddSet v ∧
            AgreesOn (embedSlotSlice side slot offset h2 (fun p => some (v p.1 p.2))) w_full := by
        intro w1 w2 heq h1 h2 h; subst heq; exact h
      constructor <;> intro hpeq
      · -- `p = 1`: either `(1, 1)` or `(-1, -1)`
        have hcases : (stateParityAt a = 1 ∧ stateParityAt b = 1) ∨
            (stateParityAt a = -1 ∧ stateParityAt b = -1) := by
          rw [hp] at hpeq
          rcases hpa with h1 | h1 | h1 <;> rcases hpb with h2 | h2 | h2 <;> simp [h1, h2] at hpeq ⊢
        rcases hcases with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
        · obtain ⟨va, hva, haga⟩ := iha.1 ha1
          obtain ⟨vb, hvb, hagb⟩ := ihb.1 hb1
          apply cast_even hw.symm (by omega) hoff
          refine ⟨concatGroups va vb, ?_, agreesOn_embedSlotSlice_concat (by omega) (by omega) haga hagb⟩
          refine ⟨fun g => by unfold concatGroups; split_ifs; exact hva.1 _; exact hvb.1 _, ?_⟩
          open scoped Classical in
          rw [concatGroups_odd_card]; have := hva.2; have := hvb.2; omega
        · obtain ⟨va, hva, haga⟩ := iha.2 ha1
          obtain ⟨vb, hvb, hagb⟩ := ihb.2 hb1
          apply cast_even hw.symm (by omega) hoff
          refine ⟨concatGroups va vb, ?_, agreesOn_embedSlotSlice_concat (by omega) (by omega) haga hagb⟩
          refine ⟨fun g => by unfold concatGroups; split_ifs; exact hva.1 _; exact hvb.1 _, ?_⟩
          open scoped Classical in
          rw [concatGroups_odd_card]; have := hva.2; have := hvb.2; omega
      · -- `p = -1`: either `(1, -1)` or `(-1, 1)`
        have hcases : (stateParityAt a = 1 ∧ stateParityAt b = -1) ∨
            (stateParityAt a = -1 ∧ stateParityAt b = 1) := by
          rw [hp] at hpeq
          rcases hpa with h1 | h1 | h1 <;> rcases hpb with h2 | h2 | h2 <;> simp [h1, h2] at hpeq ⊢
        rcases hcases with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
        · obtain ⟨va, hva, haga⟩ := iha.1 ha1
          obtain ⟨vb, hvb, hagb⟩ := ihb.2 hb1
          apply cast_odd hw.symm (by omega) hoff
          refine ⟨concatGroups va vb, ?_, agreesOn_embedSlotSlice_concat (by omega) (by omega) haga hagb⟩
          refine ⟨fun g => by unfold concatGroups; split_ifs; exact hva.1 _; exact hvb.1 _, ?_⟩
          open scoped Classical in
          rw [concatGroups_odd_card]; have := hva.2; have := hvb.2; omega
        · obtain ⟨va, hva, haga⟩ := iha.2 ha1
          obtain ⟨vb, hvb, hagb⟩ := ihb.1 hb1
          apply cast_odd hw.symm (by omega) hoff
          refine ⟨concatGroups va vb, ?_, agreesOn_embedSlotSlice_concat (by omega) (by omega) haga hagb⟩
          refine ⟨fun g => by unfold concatGroups; split_ifs; exact hva.1 _; exact hvb.1 _, ?_⟩
          open scoped Classical in
          rw [concatGroups_odd_card]; have := hva.2; have := hvb.2; omega
    · -- `add cs`
      rename_i cs hdef
      rw [hdef] at hstruct
      rcases hstruct with ⟨_, hcs, _, hpar_if⟩
      rcases hmatch with ⟨c, hc_mem, hc_lt, hmc⟩
      have hcw := (hcs c hc_mem).2.1
      have ihc := ih c hc_lt (by omega) offset (by omega) hmc
      constructor <;> intro hpeq
      · have hpc : stateParityAt c = 1 := by
          split_ifs at hpar_if with h1 h2
          · exact beq_iff_eq.mp (List.all_eq_true.mp h1 c hc_mem)
          · omega
          · omega
        obtain ⟨v, hv, hag⟩ := ihc.1 hpc
        have hcast : ∀ {w1 w2 : ℕ} (heq : w1 = w2)
            (h1 : offset + w1 ≤ slotWidth slot) (h2 : offset + w2 ≤ slotWidth slot),
            (∃ v : Fin w1 → Fin 5 → Fin 7, InEvenSet seedEven seedOdd v ∧
              AgreesOn (embedSlotSlice side slot offset h1 (fun p => some (v p.1 p.2))) w_full) →
            ∃ v' : Fin w2 → Fin 5 → Fin 7, InEvenSet seedEven seedOdd v' ∧
              AgreesOn (embedSlotSlice side slot offset h2 (fun p => some (v' p.1 p.2))) w_full := by
          intro w1 w2 heq h1 h2 h; subst heq; exact h
        exact hcast hcw (by omega) hoff ⟨v, hv, hag⟩
      · have hpc : stateParityAt c = -1 := by
          split_ifs at hpar_if with h1 h2
          · omega
          · exact beq_iff_eq.mp (List.all_eq_true.mp h2 c hc_mem)
          · omega
        obtain ⟨v, hv, hag⟩ := ihc.2 hpc
        have hcast : ∀ {w1 w2 : ℕ} (heq : w1 = w2)
            (h1 : offset + w1 ≤ slotWidth slot) (h2 : offset + w2 ≤ slotWidth slot),
            (∃ v : Fin w1 → Fin 5 → Fin 7, InOddSet v ∧
              AgreesOn (embedSlotSlice side slot offset h1 (fun p => some (v p.1 p.2))) w_full) →
            ∃ v' : Fin w2 → Fin 5 → Fin 7, InOddSet v' ∧
              AgreesOn (embedSlotSlice side slot offset h2 (fun p => some (v' p.1 p.2))) w_full := by
          intro w1 w2 heq h1 h2 h; subst heq; exact h
        exact hcast hcw (by omega) hoff ⟨v, hv, hag⟩

/-- **Master Grammar Non-Touch Soundness Theorem**:
    If `disjBit x y = true`, then ANY two completed words realizing states `x` and `y` at the same
    `(side, slot, offset)` are `PWSeparated`! -/
theorem disjBit_sound :
    ∀ (s : ℕ) (x y : ℕ), x + y = s → disjBit x y = true →
      ∀ (side : Bool) (slot : Slot) (offset : ℕ)
        (_hoff : offset + stateWidthAt x ≤ slotWidth slot)
        {w₁ w₂ : PartialWord CopyCoord},
        SlotMatchesState side slot x offset w₁ →
        SlotMatchesState side slot y offset w₂ →
        PWSeparated w₁ w₂ := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro x y hsum hdisj side slot offset hoff w₁ w₂ hm₁ hm₂
    -- Canonicalize to `a < b` where `checkDisjPair a b = true` via `disjBit_symm` & `checkDisjPair_of_disjBit`!
    suffices hord : ∀ (a b : ℕ), a + b = s → a < b → disjBit a b = true →
        ∀ (_haoff : offset + stateWidthAt a ≤ slotWidth slot)
          {wa wb : PartialWord CopyCoord},
          SlotMatchesState side slot a offset wa →
          SlotMatchesState side slot b offset wb →
          PWSeparated wa wb by
      by_cases hlt : x < y
      · exact hord x y hsum hlt hdisj hoff hm₁ hm₂
      · by_cases heq : x = y
        · subst heq; exact False.elim (disjBit_irrefl hdisj)
        · have hyx : y < x := by omega
          have hdisj' : disjBit y x = true := by rwa [disjBit_symm]
          have hchk := checkDisjPair_of_disjBit hyx hdisj'
          unfold checkDisjPair at hchk; simp only [Bool.and_eq_true, beq_iff_eq] at hchk
          have hweq : stateWidthAt y = stateWidthAt x := hchk.1.2
          exact pwSeparated_symm (hord y x (by omega) hyx hdisj' (by omega) hm₂ hm₁)
    intro a b hab hlt hdb haoff wa wb hma hmb
    have hchk := checkDisjPair_of_disjBit hlt hdb
    unfold checkDisjPair at hchk
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨ha_lt, hb_lt⟩, _⟩, hweq⟩, hrule⟩
    have hsa := grammar_struct_at ha_lt
    have hsb := grammar_struct_at hb_lt
    -- Helper: Q-like state vs parity +1
    have hQ_vs_even : ∀ (q_st e_st : ℕ) (hq : q_st < numStates) (he : e_st < numStates)
        (hwq : stateWidthAt q_st = stateWidthAt e_st)
        (hpe : stateParityAt e_st = 1)
        (hqoff : offset + stateWidthAt q_st ≤ slotWidth slot)
        {wq we : PartialWord CopyCoord},
        SlotMatchesState side slot q_st offset wq →
        SlotMatchesState side slot e_st offset we →
        (statesAt q_st = .side9 true ∨
         (∃ is3, statesAt q_st = .closed is3 true) ∨
         (∃ ww, statesAt q_st = .mark ww true)) →
        PWSeparated wq we := by
      intro q_st e_st hq he hwq hpe hqoff wq we hmq hme hkind
      obtain ⟨v, hv_even, hag_e⟩ := (slotMatches_parity side slot e_st he offset (by omega) hme).1 hpe
      have hsq := grammar_struct_at hq
      unfold SlotMatchesState at hmq; rw [dite_eq_left hq] at hmq
      rcases hkind with h9 | ⟨is3, hc⟩ | ⟨ww, hm⟩
      · rw [h9] at hsq hmq; dsimp only at hmq
        have hw9 : stateWidthAt e_st = 9 := by omega
        rw [dite_eq_left (by omega)] at hmq
        rcases hmq with ⟨u, huQ, hag_q⟩
        have hsep := CodedBlock.roleQ_sep_even seedEven seedOdd side9Code (by simpa using huQ) (by
          have : ∀ {w1 w2 : ℕ} (e : w1 = w2) (v : Fin w1 → Fin 5 → Fin 7),
              InEvenSet seedEven seedOdd v → InEvenSet seedEven seedOdd (fun g : Fin w2 => v (g.cast e.symm)) := by
            intro w1 w2 e v hv; subst e; exact hv
          exact this hw9 v hv_even)
        have hsep_sl := pwSeparated_embedSlotSlice side slot offset (by omega) hsep
        refine pwSeparated_of_agreesOn hag_q ?_ hsep_sl
        intro c val hval; apply hag_e c val
        cases c with
        | slot b' s' g j =>
          unfold embedSlotSlice at hval ⊢
          split_ifs at hval with hcnd
          rw [dite_eq_left (by rcases hcnd with ⟨rfl, rfl, h1, h2⟩; exact ⟨rfl, rfl, h1, by omega⟩)]
          exact hval
        | _ => simp [embedSlotSlice] at hval
      · rw [hc] at hsq hmq; dsimp only at hmq
        have hwc : stateWidthAt e_st = closedWidth is3 := by omega
        rw [dite_eq_left (by omega)] at hmq
        rcases hmq with ⟨u, huQ, hag_q⟩
        have hsep := closedCode_Q_sep_even side slot offset is3 (by omega) huQ (by
          have : ∀ {w1 w2 : ℕ} (e : w1 = w2) (v : Fin w1 → Fin 5 → Fin 7),
              InEvenSet seedEven seedOdd v → InEvenSet seedEven seedOdd (fun g : Fin w2 => v (g.cast e.symm)) := by
            intro w1 w2 e v hv; subst e; exact hv
          exact this hwc v hv_even)
        refine pwSeparated_of_agreesOn hag_q ?_ hsep
        intro c val hval; apply hag_e c val
        cases c with
        | slot b' s' g j =>
          unfold embedSlotSlice at hval ⊢
          split_ifs at hval with hcnd
          rw [dite_eq_left (by rcases hcnd with ⟨rfl, rfl, h1, h2⟩; exact ⟨rfl, rfl, h1, by omega⟩)]
          exact hval
        | _ => simp [embedSlotSlice] at hval
      · rw [hm] at hsq hmq; dsimp only at hmq
        have hwm : stateWidthAt e_st = ww := by omega
        simp only [↓reduceIte] at hmq
        rw [dite_eq_left (by omega)] at hmq
        have hsep := hmq (fun g => v (g.cast hwm.symm)) (by
          have : ∀ {w1 w2 : ℕ} (e : w1 = w2) (v : Fin w1 → Fin 5 → Fin 7),
              InEvenSet seedEven seedOdd v → InEvenSet seedEven seedOdd (fun g : Fin w2 => v (g.cast e.symm)) := by
            intro w1 w2 e v hv; subst e; exact hv
          exact this hwm v hv_even)
        refine pwSeparated_of_agreesOn (agreesOn_refl wq) ?_ hsep
        intro c val hval; apply hag_e c val
        cases c with
        | slot b' s' g j =>
          unfold embedSlotSlice at hval ⊢
          split_ifs at hval with hcnd
          rw [dite_eq_left (by rcases hcnd with ⟨rfl, rfl, h1, h2⟩; exact ⟨rfl, rfl, h1, by omega⟩)]
          exact hval
        | _ => simp [embedSlotSlice] at hval
    rcases hrule with (⟨hpa, hpb⟩ | ⟨hpa, hpb⟩) | hmatch_rule
    · -- Parity `(1, -1)`
      obtain ⟨va, hva, haga⟩ := (slotMatches_parity side slot a ha_lt offset haoff hma).1 hpa
      obtain ⟨vb, hvb, hagb⟩ := (slotMatches_parity side slot b hb_lt offset (by omega) hmb).2 hpb
      have hsep := even_odd_sep hva (by
        have : ∀ {w1 w2 : ℕ} (e : w1 = w2) (v : Fin w1 → Fin 5 → Fin 7),
            InOddSet v → InOddSet (fun g : Fin w2 => v (g.cast e.symm)) := by
          intro w1 w2 e v hv; subst e; exact hv
        exact this hweq.symm vb hvb)
      refine pwSeparated_of_agreesOn haga ?_ (pwSeparated_embedSlotSlice side slot offset haoff hsep)
      intro c val hval; apply hagb c val
      cases c with
      | slot b' s' g j =>
        unfold embedSlotSlice at hval ⊢
        split_ifs at hval with hcnd
        rw [dite_eq_left (by rcases hcnd with ⟨rfl, rfl, h1, h2⟩; exact ⟨rfl, rfl, h1, by omega⟩)]
        exact hval
      | _ => simp [embedSlotSlice] at hval
    · -- Parity `(-1, 1)`
      obtain ⟨va, hva, haga⟩ := (slotMatches_parity side slot a ha_lt offset haoff hma).2 hpa
      obtain ⟨vb, hvb, hagb⟩ := (slotMatches_parity side slot b hb_lt offset (by omega) hmb).1 hpb
      have hsep := pwSeparated_symm (even_odd_sep hvb (by
        have : ∀ {w1 w2 : ℕ} (e : w1 = w2) (v : Fin w1 → Fin 5 → Fin 7),
            InOddSet v → InOddSet (fun g : Fin w2 => v (g.cast e.symm)) := by
          intro w1 w2 e v hv; subst e; exact hv
        exact this hweq va hva))
      refine pwSeparated_of_agreesOn ?_ hagb (pwSeparated_embedSlotSlice side slot offset (by omega) hsep)
      intro c val hval; apply haga c val
      cases c with
      | slot b' s' g j =>
        unfold embedSlotSlice at hval ⊢
        split_ifs at hval with hcnd
        rw [dite_eq_left (by rcases hcnd with ⟨rfl, rfl, h1, h2⟩; exact ⟨rfl, rfl, h1, by omega⟩)]
        exact hval
      | _ => simp [embedSlotSlice] at hval
    · -- Structural match on `(statesAt a, statesAt b)`
      cases hsa_def : statesAt a <;> cases hsb_def : statesAt b <;>
        simp only [hsa_def, hsb_def, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
          beq_iff_eq, bne_iff_ne] at hmatch_rule
      -- First handle `add` on left (`a`)
      case add.seed cs _ | add.side9 cs _ | add.closed cs _ _ | add.wild cs _ | add.mark cs _ _ | add.mul cs _ _ | add.add cs _ =>
        unfold SlotMatchesState at hma; rw [dite_eq_left ha_lt, hsa_def] at hma; dsimp only at hma
        rcases hma with ⟨c, hc_mem, hc_lt, hmc⟩
        rw [hsa_def] at hsa
        have hcw := (hsa.2.1 c hc_mem).2.1
        exact ih (c + b) (by omega) c b rfl (hmatch_rule c hc_mem) side slot offset (by omega) hmc hmb
      -- Next handle `add` on right (`b`)
      case seed.add _ cs | side9.add _ cs | closed.add _ _ cs | wild.add _ cs | mark.add _ _ cs | mul.add _ _ cs =>
        unfold SlotMatchesState at hmb; rw [dite_eq_left hb_lt, hsb_def] at hmb; dsimp only at hmb
        rcases hmb with ⟨c, hc_mem, hc_lt, hmc⟩
        exact ih (a + c) (by omega) a c rfl (hmatch_rule c hc_mem) side slot offset haoff hma hmc
      -- `mul` vs `mul`
      case mul.mul a1 a2 b1 b2 =>
        rw [hsa_def] at hsa; rw [hsb_def] at hsb
        unfold SlotMatchesState at hma hmb
        rw [dite_eq_left ha_lt, hsa_def] at hma; dsimp only at hma
        rw [dite_eq_left hsa.1, dite_eq_left hsa.2.1] at hma
        rw [dite_eq_left hb_lt, hsb_def] at hmb; dsimp only at hmb
        rw [dite_eq_left hsb.1, dite_eq_left hsb.2.1] at hmb
        rcases hmatch_rule with ⟨hw1, hd1 | hd2⟩
        · exact ih (a1 + b1) (by omega) a1 b1 rfl hd1 side slot offset (by omega) hma.1 hmb.1
        · rw [hw1] at hma
          exact ih (a2 + b2) (by omega) a2 b2 rfl hd2 side slot (offset + stateWidthAt b1)
            (by omega) hma.2 hmb.2
      -- `seed` vs `seed`
      case seed.seed ka kb =>
        rw [hsa_def] at hsa; rw [hsb_def] at hsb
        unfold SlotMatchesState at hma hmb
        rw [dite_eq_left ha_lt, hsa_def] at hma; dsimp only at hma
        rw [dite_eq_left hsa.1, dite_eq_left (by omega)] at hma
        rw [dite_eq_left hb_lt, hsb_def] at hmb; dsimp only at hmb
        rw [dite_eq_left hsb.1, dite_eq_left (by omega)] at hmb
        rcases hma with ⟨ua, hua, haga⟩; rcases hmb with ⟨ub, hub, hagb⟩
        have hsep := rawSeedBlock_sep (i := ⟨ka, hsa.1⟩) (j := ⟨kb, hsb.1⟩) hmatch_rule ua hua ub hub
        exact pwSeparated_of_agreesOn haga hagb (pwSeparated_embedSlotSlice side slot offset (by omega) hsep)
      -- `side9` vs `side9`
      case side9.side9 ba bb =>
        cases ba <;> cases bb
        · simp at hmatch_rule
        · rw [hsa_def] at hsa; rw [hsb_def] at hsb
          unfold SlotMatchesState at hma hmb
          rw [dite_eq_left ha_lt, hsa_def] at hma; dsimp only at hma; rw [dite_eq_left (by omega)] at hma
          rw [dite_eq_left hb_lt, hsb_def] at hmb; dsimp only at hmb; rw [dite_eq_left (by omega)] at hmb
          rcases hma with ⟨ua, hua, haga⟩; rcases hmb with ⟨ub, hub, hagb⟩
          simp only [Bool.false_eq_true, ↓reduceIte] at hua; simp only [↓reduceIte] at hub
          have hne : ua ≠ ub := by
            intro heq; subst heq
            open scoped Classical in
            unfold CodedBlock.roleP at hua; unfold CodedBlock.roleQ at hub
            rw [Finset.mem_filter] at hua hub
            rcases hua.2 with h1 | h1 <;> rcases hub.2 with h2 | h2 <;> rw [h1] at h2 <;> cases h2
          have hua_m : ua ∈ side9Code.words := (Finset.mem_filter.mp hua).1
          have hub_m : ub ∈ side9Code.words := (Finset.mem_filter.mp hub).1
          exact pwSeparated_of_agreesOn haga hagb
            (pwSeparated_embedSlotSlice side slot offset (by omega) (side9Code.valid ua hua_m ub hub_m hne))
        · rw [hsa_def] at hsa; rw [hsb_def] at hsb
          unfold SlotMatchesState at hma hmb
          rw [dite_eq_left ha_lt, hsa_def] at hma; dsimp only at hma; rw [dite_eq_left (by omega)] at hma
          rw [dite_eq_left hb_lt, hsb_def] at hmb; dsimp only at hmb; rw [dite_eq_left (by omega)] at hmb
          rcases hma with ⟨ua, hua, haga⟩; rcases hmb with ⟨ub, hub, hagb⟩
          simp only [↓reduceIte] at hua; simp only [Bool.false_eq_true, ↓reduceIte] at hub
          have hne : ua ≠ ub := by
            intro heq; subst heq
            open scoped Classical in
            unfold CodedBlock.roleQ at hua; unfold CodedBlock.roleP at hub
            rw [Finset.mem_filter] at hua hub
            rcases hua.2 with h1 | h1 <;> rcases hub.2 with h2 | h2 <;> rw [h1] at h2 <;> cases h2
          have hua_m : ua ∈ side9Code.words := (Finset.mem_filter.mp hua).1
          have hub_m : ub ∈ side9Code.words := (Finset.mem_filter.mp hub).1
          exact pwSeparated_of_agreesOn haga hagb
            (pwSeparated_embedSlotSlice side slot offset (by omega) (side9Code.valid ua hua_m ub hub_m hne))
        · simp at hmatch_rule
      -- `closed` vs `closed`
      case closed.closed ia ba ib bb =>
        cases ba <;> cases bb
        · simp at hmatch_rule
        · rcases hmatch_rule with ⟨rfl, _⟩
          rw [hsa_def] at hsa; rw [hsb_def] at hsb
          unfold SlotMatchesState at hma hmb
          rw [dite_eq_left ha_lt, hsa_def] at hma; dsimp only at hma; rw [dite_eq_left (by omega)] at hma
          rw [dite_eq_left hb_lt, hsb_def] at hmb; dsimp only at hmb; rw [dite_eq_left (by omega)] at hmb
          rcases hma with ⟨ua, hua, haga⟩; rcases hmb with ⟨ub, hub, hagb⟩
          exact pwSeparated_of_agreesOn haga hagb (closedCode_PQ_sep side slot offset ia (by omega) hua hub)
        · rcases hmatch_rule with ⟨rfl, _⟩
          rw [hsa_def] at hsa; rw [hsb_def] at hsb
          unfold SlotMatchesState at hma hmb
          rw [dite_eq_left ha_lt, hsa_def] at hma; dsimp only at hma; rw [dite_eq_left (by omega)] at hma
          rw [dite_eq_left hb_lt, hsb_def] at hmb; dsimp only at hmb; rw [dite_eq_left (by omega)] at hmb
          rcases hma with ⟨ua, hua, haga⟩; rcases hmb with ⟨ub, hub, hagb⟩
          exact pwSeparated_of_agreesOn haga hagb
            (pwSeparated_symm (closedCode_PQ_sep side slot offset ia (by omega) hub hua))
        · simp at hmatch_rule
      -- Remaining Q-vs-even cases (split the `isQ` Bool flags explicitly)
      case seed.side9 _ b2 | wild.side9 _ b2 | mul.side9 _ _ b2 =>
        cases b2 <;> simp only [beq_iff_eq] at hmatch_rule
        · cases hmatch_rule
        · exact pwSeparated_symm (hQ_vs_even b a hb_lt ha_lt hweq.symm hmatch_rule (by omega) hmb hma (Or.inl hsb_def))
      case seed.closed _ _ b2 | wild.closed _ _ b2 | mul.closed _ _ _ b2 =>
        cases b2 <;> simp only [beq_iff_eq] at hmatch_rule
        · cases hmatch_rule
        · exact pwSeparated_symm (hQ_vs_even b a hb_lt ha_lt hweq.symm hmatch_rule (by omega) hmb hma (Or.inr (Or.inl ⟨_, hsb_def⟩)))
      case seed.mark _ _ b2 | wild.mark _ _ b2 | mul.mark _ _ _ b2 =>
        cases b2 <;> simp only [beq_iff_eq] at hmatch_rule
        · cases hmatch_rule
        · exact pwSeparated_symm (hQ_vs_even b a hb_lt ha_lt hweq.symm hmatch_rule (by omega) hmb hma (Or.inr (Or.inr ⟨_, hsb_def⟩)))
      case side9.seed b1 _ | side9.wild b1 _ | side9.mul b1 _ _ =>
        cases b1 <;> simp only [beq_iff_eq] at hmatch_rule
        · cases hmatch_rule
        · exact hQ_vs_even a b ha_lt hb_lt hweq hmatch_rule haoff hma hmb (Or.inl hsa_def)
      case closed.seed _ b1 _ | closed.wild _ b1 _ | closed.mul _ b1 _ _ =>
        cases b1 <;> simp only [beq_iff_eq] at hmatch_rule
        · cases hmatch_rule
        · exact hQ_vs_even a b ha_lt hb_lt hweq hmatch_rule haoff hma hmb (Or.inr (Or.inl ⟨_, hsa_def⟩))
      case mark.seed _ b1 _ | mark.wild _ b1 _ | mark.mul _ b1 _ _ =>
        cases b1 <;> simp only [beq_iff_eq] at hmatch_rule
        · cases hmatch_rule
        · exact hQ_vs_even a b ha_lt hb_lt hweq hmatch_rule haoff hma hmb (Or.inr (Or.inr ⟨_, hsa_def⟩))
      case side9.closed b1 _ b2 | side9.mark b1 _ b2 | closed.side9 _ b1 b2 | closed.mark _ b1 _ b2 | mark.side9 _ b1 b2 | mark.closed _ b1 _ b2 | mark.mark _ b1 _ b2 =>
        cases b1 <;> cases b2 <;> simp only [beq_iff_eq] at hmatch_rule <;> first
        | (rw [hsa_def] at hsa; omega)
        | (rw [hsb_def] at hsb; omega)
        | cases hmatch_rule
      all_goals cases hmatch_rule

/-! ## 4. Constructive Remaining Code `remCode` & Exact Polynomial Weight `statePoly` -/

/-- Constructive remaining code `remCode side slot offset st hoff : Finset (PartialWord CopyCoord)`
    for any grammar state `st < 778` (leaving leading `wild` / `mark` coordinates free!). -/
noncomputable def remCode (side : Bool) (slot : Slot) :
    (st : ℕ) → (offset : ℕ) → (offset + stateWidthAt st ≤ slotWidth slot) →
    Finset (PartialWord CopyCoord)
  | st, offset, hoff =>
    open scoped Classical in
    if hst : st < numStates then
      match hdef : statesAt st with
      | .seed k =>
        if hk : k < 7 then
          have hw : stateWidthAt st = 1 := by have h := grammar_struct_at hst; rw [hdef] at h; exact h.2.1
          (rawSeedBlock ⟨k, hk⟩).words.image (embedSlotSlice side slot offset (by omega))
        else ∅
      | .side9 isQ =>
        have hw : stateWidthAt st = 9 := by have h := grammar_struct_at hst; rw [hdef] at h; exact h.1
        (if isQ then side9Code.roleQ else side9Code.roleP).image
          (embedSlotSlice side slot offset (by omega))
      | .closed is3 isQ =>
        have hw : stateWidthAt st = closedWidth is3 := by have h := grammar_struct_at hst; rw [hdef] at h; exact h.1
        closedCode side slot offset is3 isQ (by omega)
      | .wild _ => {emptyPW CopyCoord}
      | .mark _ _ => {emptyPW CopyCoord}
      | .mul a b =>
        if ha : a < st then
          if hb : b < st then
            have hw : stateWidthAt st = stateWidthAt a + stateWidthAt b := by
              have h := grammar_struct_at hst; rw [hdef] at h; exact h.2.2.1
            ((remCode side slot a offset (by omega)) ×ˢ
             (remCode side slot b (offset + stateWidthAt a) (by omega))).image
              (fun p => mergePW p.1 p.2)
          else ∅
        else ∅
      | .add cs =>
        cs.attach.foldr (fun ⟨c, hc⟩ acc =>
          if hclt : c < st then
            have hcw : stateWidthAt c = stateWidthAt st := by
              have h := grammar_struct_at hst; rw [hdef] at h; exact (h.2.1 c hc).2.1
            remCode side slot c offset (by omega) ∪ acc
          else acc) ∅
    else ∅
termination_by st => st
decreasing_by
  · exact ha
  · exact hb
  · exact hclt

/-- Helper: `stateMetaAt st` satisfies its defining recursion for all `st < 778`. -/
lemma computeStateMeta_at {st : ℕ} (hst : st < numStates) :
    stateMetaAt st =
      match statesAt st with
      | .seed _ => (none, false, 0)
      | .side9 _ => (none, false, 0)
      | .closed _ _ => (none, true, 0)
      | .wild w => (none, false, w)
      | .mark w isQ => (some (w, isQ), false, w)
      | .mul a b => ((stateMetaAt a).1, (stateMetaAt a).2.1 || (stateMetaAt b).2.1, (stateMetaAt a).2.2)
      | .add cs => (none, cs.any fun c => (stateMetaAt c).2.1, 0) := by
  have hall : (List.range numStates).all (fun s =>
      let cur := stateMetaAt s
      let exp :=
        match statesAt s with
        | .seed _ => (none, false, 0)
        | .side9 _ => (none, false, 0)
        | .closed _ _ => (none, true, 0)
        | .wild w => (none, false, w)
        | .mark w isQ => (some (w, isQ), false, w)
        | .mul a b => ((stateMetaAt a).1, (stateMetaAt a).2.1 || (stateMetaAt b).2.1, (stateMetaAt a).2.2)
        | .add cs => (none, cs.any fun c => (stateMetaAt c).2.1, 0)
      cur == exp) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp hall st (List.mem_range.mpr hst))

/-- Helper: `computeStatePolys[st]!` satisfies its defining recursion for all `st < 778`. -/
lemma computeStatePolys_at {st : ℕ} (hst : st < numStates) :
    statePoly st =
      match statesAt st with
      | .seed k => [(1, (FactorsData.allFactors[k]!).length)]
      | .side9 isQ => if isQ then Side9Data.side9PolyQ else Side9Data.side9PolyP
      | .closed is3 isQ => closedPoly is3 isQ
      | .wild _ => [(0, 1)]
      | .mark _ _ => [(0, 1)]
      | .mul a b => polyMul (statePoly a) (statePoly b)
      | .add cs => cs.foldr (fun c cur => polyAdd (statePoly c) cur) [] := by
  have hall : (List.range numStates).all (fun s =>
      let cur := statePoly s
      let exp :=
        match statesAt s with
        | .seed k => [(1, (FactorsData.allFactors[k]!).length)]
        | .side9 isQ => if isQ then Side9Data.side9PolyQ else Side9Data.side9PolyP
        | .closed is3 isQ => closedPoly is3 isQ
        | .wild _ => [(0, 1)]
        | .mark _ _ => [(0, 1)]
        | .mul a b => polyMul (statePoly a) (statePoly b)
        | .add cs => cs.foldr (fun c cur => polyAdd (statePoly c) cur) []
      cur == exp) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp hall st (List.mem_range.mpr hst))

/-- **Master `remCode` Soundness Theorem** (all 4 invariants in one single strong induction on `st`):
    1. `IsPartialCode (remCode side slot st offset hoff)`
    2. Support confinement: every specified coordinate is EITHER `.slot side slot g j` with
       `offset + stateFreePrefix st ≤ g.val < offset + stateWidthAt st`, OR (only when
       `stateHasClosed st = true`) `.closedPriv side p g j`!
    3. Exact polynomial weight: `pwWeight t (remCode ...) = polyEval t (statePoly st)`!
    4. Completion matching: if `w ∈ remCode`, `AgreesOn w w_full`, and (whenever `stateMark st = some (wm, true)`)
       `w_full` separates from every `InEvenSet` word at `[offset .. offset + wm)`, then
       `SlotMatchesState side slot st offset w_full`! -/
theorem remCode_props (side : Bool) (slot : Slot) :
    ∀ (st : ℕ) (_hst : st < numStates) (offset : ℕ)
      (hoff : offset + stateWidthAt st ≤ slotWidth slot),
      IsPartialCode (remCode side slot st offset hoff) ∧
      (∀ w ∈ remCode side slot st offset hoff, ∀ c, (w c).isSome = true →
        (∃ g j, c = .slot side slot g j ∧
          offset + stateFreePrefix st ≤ g.val ∧ g.val < offset + stateWidthAt st) ∨
        (stateHasClosed st = true ∧ ∃ p g j, c = .closedPriv side p g j)) ∧
      (∀ t : ℝ, 0 < t → pwWeight t (remCode side slot st offset hoff) = polyEval t (statePoly st)) ∧
      (∀ w ∈ remCode side slot st offset hoff, ∀ w_full : PartialWord CopyCoord,
        AgreesOn w w_full →
        (∀ wm : ℕ, stateMark st = some (wm, true) →
          ∀ hwm : offset + wm ≤ slotWidth slot,
          ∀ v : Fin wm → Fin 5 → Fin 7, InEvenSet seedEven seedOdd v →
            PWSeparated w_full (embedSlotSlice side slot offset hwm (fun p => some (v p.1 p.2)))) →
        SlotMatchesState side slot st offset w_full) := by
  intro st
  induction st using Nat.strong_induction_on with
  | ind st ih =>
    intro hst offset hoff
    have hstruct := grammar_struct_at hst
    have hmeta := computeStateMeta_at hst
    have hpoly := computeStatePolys_at hst
    have hmark_eq : stateMark st = (stateMetaAt st).1 := rfl
    have hcl_eq : stateHasClosed st = (stateMetaAt st).2.1 := rfl
    have hfp_eq : stateFreePrefix st = (stateMetaAt st).2.2 := rfl
    cases hdef : statesAt st with
    | seed k =>
      rw [hdef] at hstruct hmeta hpoly
      rcases hstruct with ⟨hk, hw, _⟩
      have hrc : remCode side slot st offset hoff =
          (rawSeedBlock ⟨k, hk⟩).words.image (embedSlotSlice side slot offset (by omega : offset + 1 ≤ slotWidth slot)) := by
        rw [remCode, dite_eq_left hst]
        split <;> rename_i heq <;> rw [hdef] at heq
        · injection heq with hk'; subst hk'; rw [dite_eq_left hk]
        all_goals cases heq
      have hfp0 : stateFreePrefix st = 0 := by rw [hfp_eq, hmeta]
      rw [hrc]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x hx y hy hne
        rw [Finset.mem_image] at hx hy
        rcases hx with ⟨u, hu, rfl⟩; rcases hy with ⟨v, hv, rfl⟩
        exact pwSeparated_embedSlotSlice _ _ _ _ ((rawSeedBlock ⟨k, hk⟩).valid u hu v hv fun e => hne (by subst e; rfl))
      · intro w hw c hc
        rw [Finset.mem_image] at hw; rcases hw with ⟨u, _, rfl⟩
        left; rcases embedSlotSlice_isSome hc with ⟨g, j, rfl, h1, h2⟩
        exact ⟨g, j, rfl, by omega, by omega⟩
      · intro t ht
        unfold pwWeight
        have hinj : Set.InjOn (embedSlotSlice side slot offset (by omega : offset + 1 ≤ slotWidth slot))
            ((rawSeedBlock ⟨k, hk⟩).words : Set _) := by
          intro u hu v hv heq; by_contra hne
          exact pwSeparated_ne (pwSeparated_embedSlotSlice _ _ _ _ ((rawSeedBlock ⟨k, hk⟩).valid u hu v hv hne)) heq
        rw [Finset.sum_image hinj]
        simp_rw [specCount_embedSlotSlice]
        have hlen_wt : (∑ u ∈ (rawSeedBlock ⟨k, hk⟩).words, (t⁻¹) ^ specCount u) =
            ((FactorsData.allFactors[k]!).length : ℝ) * (t⁻¹) ^ 5 := by
          have hnodup : (FactorsData.allFactors[k]!).Nodup := by
            rw [List.nodup_iff_pairwise_ne]
            exact (allFactors_indep ⟨k, by omega⟩).2.2.imp fun hxy => Nat.ne_of_lt hxy.1
          have hinj5 : ∀ x ∈ FactorsData.allFactors[k]!, ∀ y ∈ FactorsData.allFactors[k]!,
              word5Of1 x = word5Of1 y → x = y := by
            intro x hx y hy heq
            apply decode5_inj ((allFactors_indep ⟨k, by omega⟩).2.1 x hx)
              ((allFactors_indep ⟨k, by omega⟩).2.1 y hy)
            funext j; have := congrFun heq (⟨0, by omega⟩, j); simpa [word5Of1] using this
          unfold rawSeedBlock codedBlockRaw
          have hsc : ∀ u ∈ ((FactorsData.allFactors[k]!).map word5Of1).toFinset,
              (t⁻¹) ^ specCount u = (t⁻¹) ^ 5 := by
            intro u hu; rw [List.mem_toFinset, List.mem_map] at hu
            rcases hu with ⟨x, _, rfl⟩; rw [specCount_word5Of1]
          rw [Finset.sum_congr rfl hsc, Finset.sum_const, nsmul_eq_mul]
          congr 1
          rw [List.toFinset_card_of_nodup ((List.nodup_map_iff_inj_on hnodup).mpr hinj5), List.length_map]
        rw [hlen_wt, hpoly]; simp [polyEval]
      · intro w hw w_full hag _
        rw [Finset.mem_image] at hw; rcases hw with ⟨u, hu, rfl⟩
        unfold SlotMatchesState; rw [dite_eq_left hst]; simp only [hdef, hk, ↓reduceDIte]
        rw [dite_eq_left (by omega)]
        exact ⟨u, hu, hag⟩
    | side9 isQ =>
      rw [hdef] at hstruct hmeta hpoly
      rcases hstruct with ⟨hw, _⟩
      have hrc : remCode side slot st offset hoff =
          (if isQ then side9Code.roleQ else side9Code.roleP).image
            (embedSlotSlice side slot offset (by omega : offset + 9 ≤ slotWidth slot)) := by
        rw [remCode, dite_eq_left hst]
        split <;> rename_i heq <;> rw [hdef] at heq
        case h_2 => injection heq with hq'; subst hq'; rfl
        all_goals cases heq
      have hfp0 : stateFreePrefix st = 0 := by rw [hfp_eq, hmeta]
      rw [hrc]
      have hsub_valid : IsPartialCode (if isQ then side9Code.roleQ else side9Code.roleP) := by
        intro u hu v hv hne
        apply side9Code.valid u _ v _ hne <;>
          · split_ifs at hu hv <;> exact (Finset.mem_filter.mp ‹_›).1
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x hx y hy hne
        rw [Finset.mem_image] at hx hy
        rcases hx with ⟨u, hu, rfl⟩; rcases hy with ⟨v, hv, rfl⟩
        exact pwSeparated_embedSlotSlice _ _ _ _ (hsub_valid u hu v hv fun e => hne (by subst e; rfl))
      · intro w hw c hc
        rw [Finset.mem_image] at hw; rcases hw with ⟨u, _, rfl⟩
        left; rcases embedSlotSlice_isSome hc with ⟨g, j, rfl, h1, h2⟩
        exact ⟨g, j, rfl, by omega, by omega⟩
      · intro t ht
        unfold pwWeight
        set S9 : Finset (Word5 9) := if isQ then side9Code.roleQ else side9Code.roleP
        have hinj : Set.InjOn (embedSlotSlice side slot offset (by omega : offset + 9 ≤ slotWidth slot))
            (S9 : Set _) := by
          intro u hu v hv heq; by_contra hne
          exact pwSeparated_ne (pwSeparated_embedSlotSlice _ _ _ _ (hsub_valid u hu v hv hne)) heq
        rw [Finset.sum_image hinj]
        simp_rw [specCount_embedSlotSlice]
        change pwWeight t (if isQ then side9Code.roleQ else side9Code.roleP) = _
        rw [hpoly]
        cases isQ
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [CodedBlock.roleP_weight seedEven seedOdd side9Code ht, side9Code_hist_P]
        · simp only [↓reduceIte]; rw [CodedBlock.roleQ_weight seedEven seedOdd side9Code ht, side9Code_hist_Q]
      · intro w hw w_full hag _
        rw [Finset.mem_image] at hw; rcases hw with ⟨u, hu, rfl⟩
        unfold SlotMatchesState; rw [dite_eq_left hst]; simp only [hdef]
        rw [dite_eq_left (by omega)]; exact ⟨u, hu, hag⟩
    | closed is3 isQ =>
      rw [hdef] at hstruct hmeta hpoly
      rcases hstruct with ⟨hw, _⟩
      have hrc : remCode side slot st offset hoff = closedCode side slot offset is3 isQ (by omega) := by
        rw [remCode, dite_eq_left hst]
        split <;> rename_i heq <;> rw [hdef] at heq
        case h_3 => injection heq with h1 h2; subst h1 h2; rfl
        all_goals cases heq
      have hfp0 : stateFreePrefix st = 0 := by rw [hfp_eq, hmeta]
      have hclT : stateHasClosed st = true := by rw [hcl_eq, hmeta]
      rw [hrc]
      refine ⟨closedCode_valid _ _ _ _ _ _, ?_, ?_, ?_⟩
      · intro w hw c hc
        rcases closedCode_support side slot offset is3 isQ (by omega) hw c hc with ⟨g, j, rfl, h1, h2⟩ | ⟨p, g, j, rfl⟩
        · exact Or.inl ⟨g, j, rfl, by omega, by omega⟩
        · exact Or.inr ⟨hclT, p, g, j, rfl⟩
      · intro t ht; rw [closedCode_weight _ _ _ _ _ _ ht, hpoly]
      · intro w hw w_full hag _
        unfold SlotMatchesState; rw [dite_eq_left hst]; simp only [hdef]
        rw [dite_eq_left (by omega)]; exact ⟨w, hw, hag⟩
    | wild ww =>
      rw [hdef] at hstruct hmeta hpoly
      have hrc : remCode side slot st offset hoff = {emptyPW CopyCoord} := by
        rw [remCode, dite_eq_left hst]
        split <;> rename_i heq <;> rw [hdef] at heq <;> cases heq
      rw [hrc]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x hx y hy hne; simp at hx hy; exact absurd (hx.trans hy.symm) hne
      · intro w hw c hc; simp at hw; subst hw; simp [emptyPW] at hc
      · intro t _; rw [hpoly]; simp [pwWeight, specCount_emptyPW, polyEval]
      · intro _ _ _ _ _; unfold SlotMatchesState; rw [dite_eq_left hst]; simp [hdef]
    | mark ww isQ =>
      rw [hdef] at hstruct hmeta hpoly
      rcases hstruct with ⟨hpos, hw, _⟩
      have hrc : remCode side slot st offset hoff = {emptyPW CopyCoord} := by
        rw [remCode, dite_eq_left hst]
        split <;> rename_i heq <;> rw [hdef] at heq <;> cases heq
      have hm_eq : stateMark st = some (ww, isQ) := by rw [hmark_eq, hmeta]
      rw [hrc]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x hx y hy hne; simp at hx hy; exact absurd (hx.trans hy.symm) hne
      · intro w hw c hc; simp at hw; subst hw; simp [emptyPW] at hc
      · intro t _; rw [hpoly]; simp [pwWeight, specCount_emptyPW, polyEval]
      · intro _ _ w_full _ hmq
        unfold SlotMatchesState; rw [dite_eq_left hst]; simp only [hdef]
        cases isQ with
        | false => trivial
        | true =>
          simp only [↓reduceIte]
          rw [dite_eq_left (by omega)]
          exact hmq ww hm_eq (by omega)
    | mul a b =>
      rw [hdef] at hstruct hmeta hpoly
      rcases hstruct with ⟨ha, hb, hw, _, hmb_none, hcl_not_both⟩
      have iha := ih a ha (by omega) offset (by omega)
      have ihb := ih b hb (by omega) (offset + stateWidthAt a) (by omega)
      have hrc : remCode side slot st offset hoff =
          ((remCode side slot a offset (by omega)) ×ˢ
           (remCode side slot b (offset + stateWidthAt a) (by omega))).image
            (fun p => mergePW p.1 p.2) := by
        rw [remCode, dite_eq_left hst]
        split <;> rename_i heq <;> rw [hdef] at heq
        case h_6 => injection heq with h1 h2; subst h1 h2; rw [dite_eq_left ha, dite_eq_left hb]
        all_goals cases heq
      -- Crucial: every `wa ∈ remCode a` and `wb ∈ remCode b` are `SupportDisjoint`!
      have hdisj_ab : ∀ wa ∈ remCode side slot a offset (by omega),
          ∀ wb ∈ remCode side slot b (offset + stateWidthAt a) (by omega),
          SupportDisjoint wa wb := by
        intro wa hwa wb hwb c
        cases h1 : wa c with
        | none => exact Or.inl rfl
        | some va =>
          cases h2 : wb c with
          | none => exact Or.inr rfl
          | some vb =>
            exfalso
            have sa := iha.2.1 wa hwa c (by simp [h1])
            have sb := ihb.2.1 wb hwb c (by simp [h2])
            rcases sa with ⟨ga, ja, rfl, _, ha_hi⟩ | ⟨hcla, pa, ga, ja, rfl⟩
            · rcases sb with ⟨gb, jb, heq, hb_lo, _⟩ | ⟨_, _, _, _, heq⟩
              · cases heq; omega
              · cases heq
            · rcases sb with ⟨_, _, heq, _, _⟩ | ⟨hclb, _, _, _, _⟩
              · cases heq
              · exact hcl_not_both ⟨hcla, hclb⟩
      have hfp_st : stateFreePrefix st = stateFreePrefix a := by rw [hfp_eq, hmeta]; rfl
      have hcl_st : stateHasClosed st = (stateHasClosed a || stateHasClosed b) := by
        rw [hcl_eq, hmeta]; rfl
      have hm_st : stateMark st = stateMark a := by rw [hmark_eq, hmeta]; rfl
      rw [hrc]
      refine ⟨?_, ?_, ?_, ?_⟩
      · -- `IsPartialCode`
        intro x hx y hy hne
        rw [Finset.mem_image] at hx hy
        rcases hx with ⟨⟨xa, xb⟩, hpx, rfl⟩; rcases hy with ⟨⟨ya, yb⟩, hpy, rfl⟩
        rw [Finset.mem_product] at hpx hpy
        by_cases h1 : xa = ya
        · subst h1
          have h2 : xb ≠ yb := fun e => hne (by subst e; rfl)
          exact pwSeparated_mergePW_right (hdisj_ab xa hpx.1 xb hpx.2)
            (hdisj_ab xa hpy.1 yb hpy.2) (ihb.1 xb hpx.2 yb hpy.2 h2)
        · exact pwSeparated_mergePW_left (iha.1 xa hpx.1 ya hpy.1 h1)
      · -- Support confinement
        intro w hw' c hc
        rw [Finset.mem_image] at hw'
        rcases hw' with ⟨⟨wa, wb⟩, hp, rfl⟩
        rw [Finset.mem_product] at hp
        rw [mergePW_isSome_iff] at hc
        rcases hc with hca | hcb
        · rcases iha.2.1 wa hp.1 c hca with ⟨g, j, rfl, h1, h2⟩ | ⟨hcla, p, g, j, rfl⟩
          · exact Or.inl ⟨g, j, rfl, by omega, by omega⟩
          · exact Or.inr ⟨by rw [hcl_st, hcla]; rfl, p, g, j, rfl⟩
        · rcases ihb.2.1 wb hp.2 c hcb with ⟨g, j, rfl, h1, h2⟩ | ⟨hclb, p, g, j, rfl⟩
          · have hfp_le : stateFreePrefix a ≤ stateWidthAt a :=
              of_decide_eq_true (List.all_eq_true.mp stateFreePrefix_le_width_ok a (List.mem_range.mpr (by omega)))
            exact Or.inl ⟨g, j, rfl, by omega, by omega⟩
          · exact Or.inr ⟨by rw [hcl_st, hclb, Bool.or_true], p, g, j, rfl⟩
      · -- Exact polynomial weight
        intro t ht
        unfold pwWeight
        set S_prod : Finset (PartialWord CopyCoord × PartialWord CopyCoord) :=
          (remCode side slot a offset (by omega)) ×ˢ
          (remCode side slot b (offset + stateWidthAt a) (by omega))
        have hinj : Set.InjOn (fun p : PartialWord CopyCoord × PartialWord CopyCoord => mergePW p.1 p.2)
            (S_prod : Set _) := by
          intro p1 hp1 p2 hp2 heq
          by_contra hne
          rw [Finset.mem_coe, Finset.mem_product] at hp1 hp2
          have hsep : PWSeparated (mergePW p1.1 p1.2) (mergePW p2.1 p2.2) := by
            by_cases h1 : p1.1 = p2.1
            · have h2 : p1.2 ≠ p2.2 := fun e => hne (Prod.ext h1 e)
              exact pwSeparated_mergePW_right (hdisj_ab p1.1 hp1.1 p1.2 hp1.2)
                (hdisj_ab p2.1 hp2.1 p2.2 hp2.2) (ihb.1 p1.2 hp1.2 p2.2 hp2.2 h2)
            · exact pwSeparated_mergePW_left (iha.1 p1.1 hp1.1 p2.1 hp2.1 h1)
          exact pwSeparated_ne hsep heq
        rw [Finset.sum_image hinj]
        have hsc : ∀ p ∈ S_prod,
            (t⁻¹) ^ specCount (mergePW p.1 p.2) = (t⁻¹) ^ specCount p.1 * (t⁻¹) ^ specCount p.2 := by
          intro p hp; rw [Finset.mem_product] at hp
          rw [specCount_mergePW (hdisj_ab p.1 hp.1 p.2 hp.2), pow_add]
        rw [Finset.sum_congr rfl hsc, Finset.sum_product]
        dsimp only
        rw [← Finset.sum_mul_sum]
        change pwWeight t (remCode side slot a offset (by omega)) *
               pwWeight t (remCode side slot b (offset + stateWidthAt a) (by omega)) = _
        rw [iha.2.2.1 t ht, ihb.2.2.1 t ht, hpoly, polyEval_mul]
      · -- Completion matching
        intro w hw' w_full hag hmq
        rw [Finset.mem_image] at hw'
        rcases hw' with ⟨⟨wa, wb⟩, hp, rfl⟩
        rw [Finset.mem_product] at hp
        unfold SlotMatchesState; rw [dite_eq_left hst]; simp only [hdef, ha, hb, ↓reduceDIte]
        refine ⟨iha.2.2.2 wa hp.1 w_full (agreesOn_trans (agreesOn_mergePW_left wa wb) hag) ?_,
                ihb.2.2.2 wb hp.2 w_full (agreesOn_trans (agreesOn_mergePW_right (hdisj_ab wa hp.1 wb hp.2)) hag) ?_⟩
        · intro wm hma; exact hmq wm (hm_st.trans hma)
        · intro wm hmb; rw [show stateMark b = none from hmb_none] at hmb; cases hmb
    | add cs =>
      rw [hdef] at hstruct hmeta hpoly
      rcases hstruct with ⟨_, hcs_all, hcs_disj, _⟩
      have hrc : remCode side slot st offset hoff =
          cs.attach.foldr (fun ⟨c, hc⟩ acc =>
            if hclt : c < st then
              have hcw : stateWidthAt c = stateWidthAt st := (hcs_all c hc).2.1
              remCode side slot c offset (by omega) ∪ acc
            else acc) ∅ := by
        rw [remCode, dite_eq_left hst]
        split <;> rename_i heq <;> rw [hdef] at heq
        case h_7 => injection heq with h1; subst h1; rfl
        all_goals cases heq
      have hfp0 : stateFreePrefix st = 0 := by rw [hfp_eq, hmeta]
      have hcl_st : stateHasClosed st = cs.any (fun c => stateHasClosed c) := by
        rw [hcl_eq, hmeta]; rfl
      -- Prove inductively over any sublist of `cs` with `checkAddChildrenDisj`!
      have hfold_add : ∀ (l : List {c : ℕ // c ∈ cs}),
          checkAddChildrenDisj (l.map Subtype.val) = true →
          let U := l.foldr (fun ⟨c, hc⟩ acc =>
            if hclt : c < st then
              have hcw : stateWidthAt c = stateWidthAt st := (hcs_all c hc).2.1
              remCode side slot c offset (by omega) ∪ acc
            else acc) ∅
          IsPartialCode U ∧
          (∀ w ∈ U, ∃ c : {c // c ∈ cs}, c ∈ l ∧ ∃ hlt : c.val < st,
            w ∈ remCode side slot c.val offset (by have := (hcs_all c.val c.property).2.1; omega)) ∧
          (∀ t : ℝ, 0 < t → pwWeight t U =
            polyEval t ((l.map Subtype.val).foldr (fun c cur => polyAdd (statePoly c) cur) [])) := by
        intro l
        induction l with
        | nil =>
          intro _
          refine ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ _ => by simp [pwWeight, polyEval])⟩
        | cons x xs ihx =>
          intro hdj
          rcases x with ⟨c0, hc0⟩
          simp only [List.map_cons, checkAddChildrenDisj, Bool.and_eq_true, List.all_eq_true,
            List.mem_map] at hdj
          obtain ⟨hU_val, hU_mem, hU_wt⟩ := ihx hdj.2
          have hc0_lt : c0 < st := (hcs_all c0 hc0).1
          have hc0_w : stateWidthAt c0 = stateWidthAt st := (hcs_all c0 hc0).2.1
          have hc0_nm : stateMark c0 = none := (hcs_all c0 hc0).2.2
          have ih0 := ih c0 hc0_lt (by omega) offset (by omega)
          have hsep0 : ∀ w1 ∈ remCode side slot c0 offset (by omega),
              ∀ w2 ∈ xs.foldr (fun ⟨c, hc⟩ acc =>
                if hclt : c < st then remCode side slot c offset (by have := (hcs_all c hc).2.1; omega) ∪ acc
                else acc) ∅,
              PWSeparated w1 w2 := by
            intro w1 hw1 w2 hw2
            rcases hU_mem w2 hw2 with ⟨⟨c2, hc2⟩, hc2_in, hc2_lt, hw2_c⟩
            have hc2_lt' : c2 < st := hc2_lt
            have hc2_w : stateWidthAt c2 = stateWidthAt st := (hcs_all c2 hc2).2.1
            have hc2_nm : stateMark c2 = none := (hcs_all c2 hc2).2.2
            have ih2 := ih c2 hc2_lt' (by omega) offset (by omega)
            have hm1 := ih0.2.2.2 w1 hw1 w1 (agreesOn_refl w1) (fun _ h => by rw [hc0_nm] at h; cases h)
            have hm2 := ih2.2.2.2 w2 hw2_c w2 (agreesOn_refl w2) (fun _ h => by rw [hc2_nm] at h; cases h)
            have hdb : disjBit c0 c2 = true := hdj.1 c2 ⟨⟨c2, hc2⟩, hc2_in, rfl⟩
            exact disjBit_sound (c0 + c2) c0 c2 rfl hdb side slot offset (by omega) hm1 hm2
          open scoped Classical in
          have hdisj_sets : Disjoint (remCode side slot c0 offset (by omega))
              (xs.foldr (fun ⟨c, hc⟩ acc =>
                if hclt : c < st then remCode side slot c offset (by have := (hcs_all c hc).2.1; omega) ∪ acc
                else acc) ∅) := by
            rw [Finset.disjoint_left]
            intro w hw1 hw2
            exact pwSeparated_ne (hsep0 w hw1 w hw2) rfl
          dsimp only
          simp only [List.foldr_cons, hc0_lt, ↓reduceDIte, List.map_cons]
          refine ⟨?_, ?_, ?_⟩
          · intro w1 hw1 w2 hw2 hne
            rw [Finset.mem_union] at hw1 hw2
            rcases hw1 with h1 | h1 <;> rcases hw2 with h2 | h2
            · exact ih0.1 w1 h1 w2 h2 hne
            · exact hsep0 w1 h1 w2 h2
            · exact pwSeparated_symm (hsep0 w2 h2 w1 h1)
            · exact hU_val w1 h1 w2 h2 hne
          · intro w hw
            rw [Finset.mem_union] at hw
            rcases hw with h1 | h2
            · exact ⟨⟨c0, hc0⟩, List.mem_cons_self, hc0_lt, h1⟩
            · rcases hU_mem w h2 with ⟨c', hc'_in, hc'_lt, hw'⟩
              exact ⟨c', List.mem_cons_of_mem _ hc'_in, hc'_lt, hw'⟩
          · intro t ht
            unfold pwWeight
            rw [Finset.sum_union hdisj_sets]
            change pwWeight t (remCode side slot c0 offset (by omega)) + pwWeight t _ = _
            rw [ih0.2.2.1 t ht, hU_wt t ht, polyEval_add]
      have hmap_att : cs.attach.map Subtype.val = cs := List.ext_getElem (by simp) (by simp)
      obtain ⟨hadd_val, hadd_mem, hadd_wt⟩ := hfold_add cs.attach (by rwa [hmap_att])
      rw [hrc]
      refine ⟨hadd_val, ?_, ?_, ?_⟩
      · intro w hw c hc
        rcases hadd_mem w hw with ⟨⟨c', hc'⟩, _, hc'_lt, hw'⟩
        have hc'_lt' : c' < st := hc'_lt
        have hc'_w : stateWidthAt c' = stateWidthAt st := (hcs_all c' hc').2.1
        have ihc' := ih c' hc'_lt' (by omega) offset (by omega)
        rcases ihc'.2.1 w hw' c hc with ⟨g, j, rfl, h1, h2⟩ | ⟨hclc', p, g, j, rfl⟩
        · exact Or.inl ⟨g, j, rfl, by omega, by omega⟩
        · exact Or.inr ⟨by rw [hcl_st, List.any_eq_true]; exact ⟨c', hc', hclc'⟩, p, g, j, rfl⟩
      · intro t ht; rw [hadd_wt t ht, hmap_att, hpoly]
      · intro w hw w_full hag _
        rcases hadd_mem w hw with ⟨⟨c', hc'⟩, _, hc'_lt, hw'⟩
        have hc'_lt' : c' < st := hc'_lt
        have hc'_w : stateWidthAt c' = stateWidthAt st := (hcs_all c' hc').2.1
        have hc'_nm : stateMark c' = none := (hcs_all c' hc').2.2
        have ihc' := ih c' hc'_lt' (by omega) offset (by omega)
        unfold SlotMatchesState; rw [dite_eq_left hst]; simp only [hdef]
        exact ⟨c', hc', hc'_lt', ihc'.2.2.2 w hw' w_full hag (fun _ h => by rw [hc'_nm] at h; cases h)⟩

end C9aShannon.Grammar
