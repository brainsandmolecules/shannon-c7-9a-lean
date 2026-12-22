module

public import C9a.GrammarProof
public import C9a.BlocksKernelLeft
public import C9a.BlocksKernelRight

@[expose] public section

namespace C9aShannon.Blocks

open C9aShannon C9aShannon.Factors C9aShannon.Side9 C9aShannon.RefDAG
open C9aShannon.JointData C9aShannon.JointCodes C9aShannon.JointEmbed
open C9aShannon.GrammarData C9aShannon.Grammar C9aShannon.BlocksData
open C9aShannon.BlockTrieDataLeft C9aShannon.BlockTrieDataRight
open C9aShannon.BlocksKernelLeft C9aShannon.BlocksKernelRight

/-!
# Pillar 5b: All 6,809 Left Rows & 6,155 Right Rows + 3-Level State-Trie Verification (`C9a/BlocksProof.lean`)

Kernel-verifies ALL 6,809 left rows (`allLeftBlockRows`, including 24 correlated free-prefix mode
switching classes) and ALL 6,155 right rows (`allRightBlockRows`, including 43 coupled 2-slot
requests and all 612 right-row parity/policy edits from `separator.json`):
1. `C9aLeftRow i`, `C9aRightRow j`, `c9aLeftModeCond`, `c9aLeftSupMarks`, `c9aLeftReqCalls`, `c9aRightReqCalls`.
2. Per-row remaining codes `leftRowRemCode` / `rightRowRemCode` with `IsPartialCode`, support
   confinement, and exact polynomial weight `leftRowPoly` / `rightRowPoly`.
3. Disjointness of `rem :: (supEmbedded ++ reqEmbedded)` on both left and right.
4. Separate 3-level state-trie verification across all 10 block pairs on left (mode-aware) and right,
   discharging `BilateralSystem.left_comparison` and `BilateralSystem.right_comparison`!
-/

/-! ## 1. Row Types, Tags, Mode Conditions, and Structural Validation (`decide +kernel`) -/

abbrev C9aLeftRow (i : Fin 5) := Fin (allLeftBlockRows[i.val]!).size
abbrev C9aRightRow (j : Fin 5) := Fin (allRightBlockRows[j.val]!).size

def leftRowEntryOf (b : Fin 5) (r : C9aLeftRow b) : LeftRowEntry :=
  (allLeftBlockRows[b.val]!)[r.val]

def rightRowEntryOf (b : Fin 5) (r : C9aRightRow b) : RightRowEntry :=
  (allRightBlockRows[b.val]!)[r.val]

def slotStateOf3 (s0 s1 s2 : ℕ) : Slot → ℕ
  | ⟨0, _⟩ => s0
  | ⟨1, _⟩ => s1
  | ⟨2, _⟩ => s2

def toSupSrc (h : ℕ) : SupSrc C9aModeClass :=
  if hlt : h < 192 then .inl ⟨h, hlt⟩
  else .inr ⟨(h - 192) % numModeClasses, Nat.mod_lt _ (by unfold numModeClasses; omega)⟩

def toSupTag (t : ℕ × ℕ × ℕ) : SupTag C9aModeClass :=
  (⟨t.1 % 3, Nat.mod_lt _ (by omega)⟩, toSupSrc t.2.1, t.2.2 == 1)

def toReqCall (t : ℕ × ℕ × ℕ) : ReqCall :=
  (⟨t.1 % 3, Nat.mod_lt _ (by omega)⟩, ⟨t.2.1 % 192, Nat.mod_lt _ (by omega)⟩,
   ⟨t.2.2 % 3, Nat.mod_lt _ (by omega)⟩)

def toModeCond (m : ℕ) : ModeCond C9aModeClass :=
  if m == 0 then .always
  else
    let x := m - 1
    let c : C9aModeClass := ⟨(x / 2) % numModeClasses, Nat.mod_lt _ (by unfold numModeClasses; omega)⟩
    if x % 2 == 0 then .off c else .on c

def c9aLeftModeCond {i : Fin 5} (r : C9aLeftRow i) : ModeCond C9aModeClass :=
  toModeCond (leftRowEntryOf i r).modeKind

def c9aLeftSupMarks {i : Fin 5} (r : C9aLeftRow i) : List (SupTag C9aModeClass) :=
  (leftRowEntryOf i r).leftSup.map toSupTag

def c9aLeftReqCalls {i : Fin 5} (r : C9aLeftRow i) : List ReqCall :=
  (leftRowEntryOf i r).leftReq.map toReqCall

def c9aRightReqCalls {j : Fin 5} (r : C9aRightRow j) : List ReqCall :=
  (rightRowEntryOf j r).rightReq.map toReqCall

def leftRowPoly (r : LeftRowEntry) : Poly :=
  polyMul (polyMul (statePoly r.s0) (statePoly r.s1)) (statePoly r.s2)

def rightRowPoly (r : RightRowEntry) : Poly :=
  polyMul (polyMul (statePoly r.s0) (statePoly r.s1)) (statePoly r.s2)

def nodupNat : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupNat xs

lemma nodupNat_sound {l : List ℕ} (h : nodupNat l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    unfold nodupNat at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih h.2⟩
    have hc : xs.contains x = true := List.contains_iff_mem.mpr hm
    rw [hc] at h; exact Bool.noConfusion h.1

/-- Check ordinary request call `(s, h, c)` against slot states `(s0, s1, s2)`. -/
def checkOrdReqTag (s0 s1 s2 : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  let (s, h, c) := t
  if hs : s < 3 then
    if hh : h < numPolicies then
      let sl : Slot := ⟨s, hs⟩
      let g : Pol := ⟨h, by unfold numPolicies at hh; omega⟩
      let st := slotStateOf3 s0 s1 s2 sl
      (c9aIsSupPol g == false) && decide (c < 2) &&
      (policies[h]!).all fun inst =>
        let sh := jointShapes[inst.shapeId]!
        let w := entryWidth (sh[inst.distPos.toNat]!)
        decide (w ≤ slotWidth sl) &&
        decide (w ≤ stateFreePrefix st) &&
        (stateMark st == some (w, c == 1))
    else false
  else false

/-- Check supply tag `(s, h, a)` against slot states `(s0, s1, s2)` (ordinary policy `h < 107` or
    mode class `192 ≤ h < 216`; allows free-prefix partner slot on singleton `on` rows!). -/
def checkSupTag (s0 s1 s2 : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  let (s, h, a) := t
  if hs : s < 3 then
    if ha : a < 2 then
      let sl : Slot := ⟨s, hs⟩
      let st := slotStateOf3 s0 s1 s2 sl
      if hh : h < numPolicies then
        let g : Pol := ⟨h, by unfold numPolicies at hh; omega⟩
        let w := c9aSupPolWidth g
        (c9aIsSupPol g == true) &&
        decide (w ≤ slotWidth sl) &&
        decide (w ≤ stateFreePrefix st) &&
        (match stateMark st with
         | some (w', true) => (a == 1) && (w' == w)
         | _ => true)
      else if hc : 192 ≤ h ∧ h < 192 + numModeClasses then
        let c : C9aModeClass := ⟨h - 192, by omega⟩
        let w := c9aModeWidth c
        decide (w ≤ slotWidth sl) &&
        decide (w ≤ stateFreePrefix st) &&
        (match stateMark st with
         | some (w', true) => (a == 1) && (w' == w)
         | _ => true)
      else false
    else false
  else false

/-- Check coupled single right-request tag `(sA, h, kind)` against `(s0, s1, s2)`. -/
def checkCplReqTag (s0 s1 s2 : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  let (sA, h, kind) := t
  if hh : numPolicies ≤ h ∧ h < numActivePols then
    let cp := couplings[h - numPolicies]!
    let sh := jointShapes[cp.shapeId]!
    let wA := entryWidth (sh[cp.posJ]!)
    let wB := entryWidth (sh[cp.posK]!)
    let slA : Slot := if cp.slotA == 1 then ⟨1, by omega⟩ else ⟨2, by omega⟩
    let slB : Slot := if cp.slotB == 1 then ⟨1, by omega⟩ else ⟨2, by omega⟩
    let stA := slotStateOf3 s0 s1 s2 slA
    let stB := slotStateOf3 s0 s1 s2 slB
    (sA == cp.slotA) && decide (kind < 3) &&
    decide (wA ≤ slotWidth slA) && decide (wB ≤ slotWidth slB) &&
    decide (wA ≤ stateFreePrefix stA) && decide (wB ≤ stateFreePrefix stB) &&
    (stateMark stA == some (wA, kind != 0)) &&
    (if kind == 0 then stateMark stB == none else stateMark stB == some (wB, kind == 2)) &&
    (stateMark s0 == none)
  else false

/-- Check `leftModeCond_shape` on a `LeftRowEntry`. -/
def checkModeShape (r : LeftRowEntry) : Bool :=
  decide (r.modeKind ≤ 2 * numModeClasses) &&
  if r.modeKind == 0 then
    r.leftSup.all fun t => decide (t.2.1 < numPolicies)
  else
    let x := r.modeKind - 1
    let cid := x / 2
    let mc := modeClasses[cid]!
    if x % 2 == 0 then
      match r.leftSup with
      | [] => true
      | [(sl, h, _)] => (sl == mc.partnerSlot) && (h == mc.partnerPol)
      | _ => false
    else
      match r.leftSup with
      | [(sl, h, a)] => (sl == mc.partnerSlot) && (h == mc.partnerPol) && (a == 0)
      | [(sl0, h0, a0), (_, h1, _)] =>
        (sl0 == mc.partnerSlot) && (h0 == mc.partnerPol) && (a0 == 1) && (h1 == 192 + cid)
      | _ => false

def checkLeftRowValid (r : LeftRowEntry) : Bool :=
  decide (r.s0 < numStates) && decide (r.s1 < numStates) && decide (r.s2 < numStates) &&
  (stateWidthAt r.s0 == 7) && (stateWidthAt r.s1 == 13) && (stateWidthAt r.s2 == 10) &&
  (stateHasClosed r.s0 == false) && (stateHasClosed r.s2 == false) &&
  decide (r.leftSup.length ≤ 2) && decide (r.leftReq.length ≤ 2) &&
  nodupNat (r.leftSup.map Prod.fst ++ r.leftReq.map Prod.fst) &&
  r.leftSup.all (checkSupTag r.s0 r.s1 r.s2) &&
  r.leftReq.all (checkOrdReqTag r.s0 r.s1 r.s2) &&
  checkModeShape r &&
  (List.finRange 3).all (fun s =>
    match stateMark (slotStateOf3 r.s0 r.s1 r.s2 s) with
    | some (_, true) =>
      r.leftSup.any (fun t => t.1 == s.val && t.2.2 == 1) ||
      r.leftReq.any (fun t => t.1 == s.val && t.2.2 == 1)
    | _ => true)

def checkRightRowValid (r : RightRowEntry) : Bool :=
  decide (r.s0 < numStates) && decide (r.s1 < numStates) && decide (r.s2 < numStates) &&
  (stateWidthAt r.s0 == 7) && (stateWidthAt r.s1 == 13) && (stateWidthAt r.s2 == 10) &&
  (stateHasClosed r.s0 == false) && (stateHasClosed r.s2 == false) &&
  decide (r.rightReq.length ≤ 2) &&
  nodupNat (r.rightReq.map Prod.fst) &&
  (match r.rightReq with
   | [t] => if t.2.1 ≥ numPolicies then checkCplReqTag r.s0 r.s1 r.s2 t else checkOrdReqTag r.s0 r.s1 r.s2 t
   | ts => ts.all (checkOrdReqTag r.s0 r.s1 r.s2)) &&
  (List.finRange 3).all (fun s =>
    match stateMark (slotStateOf3 r.s0 r.s1 r.s2 s) with
    | some (_, true) =>
      match r.rightReq with
      | [(sA, h, kind)] =>
        if h ≥ numPolicies then
          let cp := couplings[h - numPolicies]!
          (s.val == cp.slotA && (kind == 1 || kind == 2)) ||
          (s.val == cp.slotB && kind == 2)
        else sA == s.val && kind == 1
      | ts => ts.any (fun t => t.1 == s.val && t.2.2 == 1)
    | _ => true)

def checkLeftBlockRowsValid (b : ℕ) : Bool := (allLeftBlockRows[b]!).toList.all checkLeftRowValid
def checkRightBlockRowsValid (b : ℕ) : Bool := (allRightBlockRows[b]!).toList.all checkRightRowValid

private theorem leftRows_valid_0 : checkLeftBlockRowsValid 0 = true := by decide +kernel
private theorem leftRows_valid_1 : checkLeftBlockRowsValid 1 = true := by decide +kernel
private theorem leftRows_valid_2 : checkLeftBlockRowsValid 2 = true := by decide +kernel
private theorem leftRows_valid_3 : checkLeftBlockRowsValid 3 = true := by decide +kernel
private theorem leftRows_valid_4 : checkLeftBlockRowsValid 4 = true := by decide +kernel

private theorem rightRows_valid_0 : checkRightBlockRowsValid 0 = true := by decide +kernel
private theorem rightRows_valid_1 : checkRightBlockRowsValid 1 = true := by decide +kernel
private theorem rightRows_valid_2 : checkRightBlockRowsValid 2 = true := by decide +kernel
private theorem rightRows_valid_3 : checkRightBlockRowsValid 3 = true := by decide +kernel
private theorem rightRows_valid_4 : checkRightBlockRowsValid 4 = true := by decide +kernel

lemma leftRowValid_of (b : Fin 5) (r : C9aLeftRow b) :
    checkLeftRowValid (leftRowEntryOf b r) = true := by
  have hb : checkLeftBlockRowsValid b.val = true := by
    fin_cases b
    · exact leftRows_valid_0
    · exact leftRows_valid_1
    · exact leftRows_valid_2
    · exact leftRows_valid_3
    · exact leftRows_valid_4
  exact List.all_eq_true.mp hb (leftRowEntryOf b r) (Array.mem_toList_iff.mpr (Array.getElem_mem r.isLt))

lemma rightRowValid_of (b : Fin 5) (r : C9aRightRow b) :
    checkRightRowValid (rightRowEntryOf b r) = true := by
  have hb : checkRightBlockRowsValid b.val = true := by
    fin_cases b
    · exact rightRows_valid_0
    · exact rightRows_valid_1
    · exact rightRows_valid_2
    · exact rightRows_valid_3
    · exact rightRows_valid_4
  exact List.all_eq_true.mp hb (rightRowEntryOf b r) (Array.mem_toList_iff.mpr (Array.getElem_mem r.isLt))

structure LeftRowValidSpec (r : LeftRowEntry) : Prop where
  hs0 : r.s0 < numStates
  hs1 : r.s1 < numStates
  hs2 : r.s2 < numStates
  hw0 : stateWidthAt r.s0 = 7
  hw1 : stateWidthAt r.s1 = 13
  hw2 : stateWidthAt r.s2 = 10
  hnc0 : stateHasClosed r.s0 = false
  hnc2 : stateHasClosed r.s2 = false
  hsup_len : r.leftSup.length ≤ 2
  hlreq_len : r.leftReq.length ≤ 2
  hnd_left : nodupNat (r.leftSup.map Prod.fst ++ r.leftReq.map Prod.fst) = true
  hsup_all : ∀ t ∈ r.leftSup, checkSupTag r.s0 r.s1 r.s2 t = true
  hlreq_all : ∀ t ∈ r.leftReq, checkOrdReqTag r.s0 r.s1 r.s2 t = true
  hmode_shape : checkModeShape r = true
  hcov_left : ∀ s : Slot,
    (match stateMark (slotStateOf3 r.s0 r.s1 r.s2 s) with
     | some (_, true) =>
       r.leftSup.any (fun t => t.1 == s.val && t.2.2 == 1) ||
       r.leftReq.any (fun t => t.1 == s.val && t.2.2 == 1)
     | _ => true) = true

structure RightRowValidSpec (r : RightRowEntry) : Prop where
  hs0 : r.s0 < numStates
  hs1 : r.s1 < numStates
  hs2 : r.s2 < numStates
  hw0 : stateWidthAt r.s0 = 7
  hw1 : stateWidthAt r.s1 = 13
  hw2 : stateWidthAt r.s2 = 10
  hnc0 : stateHasClosed r.s0 = false
  hnc2 : stateHasClosed r.s2 = false
  hrreq_len : r.rightReq.length ≤ 2
  hnd_right : nodupNat (r.rightReq.map Prod.fst) = true
  hrreq_ok : (match r.rightReq with
    | [t] => if t.2.1 ≥ numPolicies then checkCplReqTag r.s0 r.s1 r.s2 t else checkOrdReqTag r.s0 r.s1 r.s2 t
    | ts => ts.all (checkOrdReqTag r.s0 r.s1 r.s2)) = true
  hcov_right : ∀ s : Slot,
    (match stateMark (slotStateOf3 r.s0 r.s1 r.s2 s) with
     | some (_, true) =>
       match r.rightReq with
       | [(sA, h, kind)] =>
         if h ≥ numPolicies then
           let cp := couplings[h - numPolicies]!
           (s.val == cp.slotA && (kind == 1 || kind == 2)) ||
           (s.val == cp.slotB && kind == 2)
         else sA == s.val && kind == 1
       | ts => ts.any (fun t => t.1 == s.val && t.2.2 == 1)
     | _ => true) = true

lemma leftRowValidSpec_of (b : Fin 5) (r : C9aLeftRow b) :
    LeftRowValidSpec (leftRowEntryOf b r) := by
  have hv := leftRowValid_of b r
  unfold checkLeftRowValid at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_finRange, forall_true_left] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs0, hs1⟩, hs2⟩, hw0⟩, hw1⟩, hw2⟩, hnc0⟩, hnc2⟩,
    hsup_len⟩, hlreq_len⟩, hnd_left⟩, hsup_all⟩, hlreq_all⟩, hmode_shape⟩, hcov_left⟩
  exact ⟨hs0, hs1, hs2, hw0, hw1, hw2, hnc0, hnc2, hsup_len, hlreq_len,
    hnd_left, hsup_all, hlreq_all, hmode_shape, hcov_left⟩

lemma rightRowValidSpec_of (b : Fin 5) (r : C9aRightRow b) :
    RightRowValidSpec (rightRowEntryOf b r) := by
  have hv := rightRowValid_of b r
  unfold checkRightRowValid at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_finRange, forall_true_left] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs0, hs1⟩, hs2⟩, hw0⟩, hw1⟩, hw2⟩, hnc0⟩, hnc2⟩,
    hrreq_len⟩, hnd_right⟩, hrreq_ok⟩, hcov_right⟩
  exact ⟨hs0, hs1, hs2, hw0, hw1, hw2, hnc0, hnc2, hrreq_len, hnd_right, hrreq_ok, hcov_right⟩

/-- Generic rowId uniqueness lemma shared by left and right block arrays. -/
private lemma generic_rowId_eq_iff {α : Type} [Inhabited α] (getId : α → ℕ)
    (a0 a1 a2 a3 a4 : Array α) (allA : Array (Array α))
    (ha0 : allA[0]! = a0) (ha1 : allA[1]! = a1) (ha2 : allA[2]! = a2) (ha3 : allA[3]! = a3) (ha4 : allA[4]! = a4)
    (hflat : ((a0.toList ++ a1.toList ++ a2.toList ++ a3.toList ++ a4.toList).map getId) =
      List.range (a0.toList ++ a1.toList ++ a2.toList ++ a3.toList ++ a4.toList).length)
    (b₁ b₂ : Fin 5) (r₁ : Fin (allA[b₁.val]!).size) (r₂ : Fin (allA[b₂.val]!).size) :
    getId ((allA[b₁.val]!)[r₁.val]) = getId ((allA[b₂.val]!)[r₂.val]) ↔ b₁ = b₂ ∧ HEq r₁ r₂ := by
  constructor
  · intro heq
    set l0 := a0.toList; set l1 := a1.toList; set l2 := a2.toList; set l3 := a3.toList; set l4 := a4.toList
    set flat := l0 ++ l1 ++ l2 ++ l3 ++ l4
    have hsz0 : (allA[0]!).size = l0.length := by rw [ha0, Array.length_toList]
    have hsz1 : (allA[1]!).size = l1.length := by rw [ha1, Array.length_toList]
    have hsz2 : (allA[2]!).size = l2.length := by rw [ha2, Array.length_toList]
    have hsz3 : (allA[3]!).size = l3.length := by rw [ha3, Array.length_toList]
    have hsz4 : (allA[4]!).size = l4.length := by rw [ha4, Array.length_toList]
    have hget_arr : ∀ (a b_arr : Array α) (h : a = b_arr) (k : ℕ) (hk : k < a.size),
        b_arr.toList[k]'(by rw [Array.length_toList, ← h]; exact hk) = a[k] := by
      intro a b_arr h k hk; subst h; exact Array.getElem_toList (i := k) _
    let off : Fin 5 → ℕ
      | ⟨0, _⟩ => 0 | ⟨1, _⟩ => l0.length | ⟨2, _⟩ => l0.length + l1.length
      | ⟨3, _⟩ => l0.length + l1.length + l2.length | ⟨4, _⟩ => l0.length + l1.length + l2.length + l3.length
    have hflat_len : flat.length = l0.length + l1.length + l2.length + l3.length + l4.length := by
      simp only [flat, List.length_append]
    have hlt_flat : ∀ (b : Fin 5) (r : Fin (allA[b.val]!).size), off b + r.val < flat.length := by
      intro b r; fin_cases b
      · have hr : r.val < l0.length := hsz0 ▸ r.isLt; dsimp only [off]; omega
      · have hr : r.val < l1.length := hsz1 ▸ r.isLt; dsimp only [off]; omega
      · have hr : r.val < l2.length := hsz2 ▸ r.isLt; dsimp only [off]; omega
      · have hr : r.val < l3.length := hsz3 ▸ r.isLt; dsimp only [off]; omega
      · have hr : r.val < l4.length := hsz4 ▸ r.isLt; dsimp only [off]; omega
    have hget_flat : ∀ (b : Fin 5) (r : Fin (allA[b.val]!).size),
        flat[off b + r.val]'(hlt_flat b r) = (allA[b.val]!)[r.val] := by
      intro b r; fin_cases b
      · have hr' : r.val < l0.length := hsz0 ▸ r.isLt; dsimp only [flat, off]
        rw [List.getElem_append_left (by simp only [List.length_append]; omega),
            List.getElem_append_left (by simp only [List.length_append]; omega),
            List.getElem_append_left (by simp only [List.length_append]; omega),
            List.getElem_append_left (by omega)]
        simp only [Nat.zero_add]; exact hget_arr _ _ ha0 r.val r.isLt
      · have hr' : r.val < l1.length := hsz1 ▸ r.isLt; dsimp only [flat, off]
        rw [List.getElem_append_left (by simp only [List.length_append]; omega),
            List.getElem_append_left (by simp only [List.length_append]; omega),
            List.getElem_append_left (by simp only [List.length_append]; omega),
            List.getElem_append_right (by omega)]
        simp only [Nat.add_sub_cancel_left]; exact hget_arr _ _ ha1 r.val r.isLt
      · have hr' : r.val < l2.length := hsz2 ▸ r.isLt; dsimp only [flat, off]
        rw [List.getElem_append_left (by simp only [List.length_append]; omega),
            List.getElem_append_left (by simp only [List.length_append]; omega),
            List.getElem_append_right (by simp only [List.length_append]; omega)]
        have hsub : l0.length + l1.length + r.val - (l0 ++ l1).length = r.val := by
          simp only [List.length_append]; omega
        simp only [hsub]; exact hget_arr _ _ ha2 r.val r.isLt
      · have hr' : r.val < l3.length := hsz3 ▸ r.isLt; dsimp only [flat, off]
        rw [List.getElem_append_left (by simp only [List.length_append]; omega),
            List.getElem_append_right (by simp only [List.length_append]; omega)]
        have hsub : l0.length + l1.length + l2.length + r.val - (l0 ++ l1 ++ l2).length = r.val := by
          simp only [List.length_append]; omega
        simp only [hsub]; exact hget_arr _ _ ha3 r.val r.isLt
      · have hr' : r.val < l4.length := hsz4 ▸ r.isLt; dsimp only [flat, off]
        rw [List.getElem_append_right (by simp only [List.length_append]; omega)]
        have hsub : l0.length + l1.length + l2.length + l3.length + r.val - (l0 ++ l1 ++ l2 ++ l3).length = r.val := by
          simp only [List.length_append]; omega
        simp only [hsub]; exact hget_arr _ _ ha4 r.val r.isLt
    have hrange_at : ∀ (k : ℕ) (hk : k < flat.length),
        (flat.map getId)[k]'(by simp [hk]) = k := by
      intro k hk
      have h1 : (flat.map getId)[k]? = (List.range flat.length)[k]? := congrArg (·[k]?) hflat
      rw [List.getElem?_eq_getElem (by simp [hk]), List.getElem?_range hk] at h1
      exact Option.some.inj h1
    have hidx_eq : off b₁ + r₁.val = off b₂ + r₂.val := by
      have hm1 : getId ((allA[b₁.val]!)[r₁.val]) = off b₁ + r₁.val := by
        have h1 := congrArg getId (hget_flat b₁ r₁)
        have h2 : getId (flat[off b₁ + r₁.val]'(hlt_flat b₁ r₁)) =
            (flat.map getId)[off b₁ + r₁.val]'(by simp [hlt_flat b₁ r₁]) :=
          (List.getElem_map getId).symm
        rw [← h1, h2, hrange_at _ (hlt_flat b₁ r₁)]
      have hm2 : getId ((allA[b₂.val]!)[r₂.val]) = off b₂ + r₂.val := by
        have h1 := congrArg getId (hget_flat b₂ r₂)
        have h2 : getId (flat[off b₂ + r₂.val]'(hlt_flat b₂ r₂)) =
            (flat.map getId)[off b₂ + r₂.val]'(by simp [hlt_flat b₂ r₂]) :=
          (List.getElem_map getId).symm
        rw [← h1, h2, hrange_at _ (hlt_flat b₂ r₂)]
      omega
    let blockLen (n0 n1 n2 n3 n4 : ℕ) : Fin 5 → ℕ
      | ⟨0, _⟩ => n0 | ⟨1, _⟩ => n1 | ⟨2, _⟩ => n2 | ⟨3, _⟩ => n3 | ⟨4, _⟩ => n4
    let blockOff (n0 n1 n2 n3 : ℕ) : Fin 5 → ℕ
      | ⟨0, _⟩ => 0 | ⟨1, _⟩ => n0 | ⟨2, _⟩ => n0 + n1
      | ⟨3, _⟩ => n0 + n1 + n2 | ⟨4, _⟩ => n0 + n1 + n2 + n3
    have hblk_inj : ∀ (n0 n1 n2 n3 n4 : ℕ) (a b : Fin 5) (x y : ℕ),
        x < blockLen n0 n1 n2 n3 n4 a → y < blockLen n0 n1 n2 n3 n4 b →
        blockOff n0 n1 n2 n3 a + x = blockOff n0 n1 n2 n3 b + y → a = b := by
      intro n0 n1 n2 n3 n4 a b x y hx hy heq'
      fin_cases a <;> fin_cases b <;> dsimp only [blockLen, blockOff] at hx hy heq' <;> first | rfl | omega
    have hrb : ∀ (b : Fin 5) (r : Fin (allA[b.val]!).size),
        r.val < blockLen l0.length l1.length l2.length l3.length l4.length b := by
      intro b r; fin_cases b <;> dsimp only [blockLen]
      · rw [← hsz0]; exact r.isLt
      · rw [← hsz1]; exact r.isLt
      · rw [← hsz2]; exact r.isLt
      · rw [← hsz3]; exact r.isLt
      · rw [← hsz4]; exact r.isLt
    have hbeq : b₁ = b₂ :=
      hblk_inj l0.length l1.length l2.length l3.length l4.length b₁ b₂ r₁.val r₂.val
        (hrb b₁ r₁) (hrb b₂ r₂) hidx_eq
    subst hbeq
    refine ⟨rfl, ?_⟩
    have hr_eq : r₁ = r₂ := Fin.ext (by omega)
    subst hr_eq; exact HEq.rfl
  · rintro ⟨rfl, hr⟩; rw [heq_iff_eq] at hr; subst hr; rfl

lemma leftRowId_eq_iff (b₁ b₂ : Fin 5) (r₁ : C9aLeftRow b₁) (r₂ : C9aLeftRow b₂) :
    (leftRowEntryOf b₁ r₁).rowId = (leftRowEntryOf b₂ r₂).rowId ↔ b₁ = b₂ ∧ HEq r₁ r₂ := by
  have hu := left_row_ids_unique_ok; unfold checkLeftRowIdsUnique at hu
  simp only [Bool.and_eq_true, beq_iff_eq] at hu
  exact generic_rowId_eq_iff LeftRowEntry.rowId leftBlockRows0 leftBlockRows1 leftBlockRows2
    leftBlockRows3 leftBlockRows4 allLeftBlockRows rfl rfl rfl rfl rfl hu.2 b₁ b₂ r₁ r₂

lemma rightRowId_eq_iff (b₁ b₂ : Fin 5) (r₁ : C9aRightRow b₁) (r₂ : C9aRightRow b₂) :
    (rightRowEntryOf b₁ r₁).rowId = (rightRowEntryOf b₂ r₂).rowId ↔ b₁ = b₂ ∧ HEq r₁ r₂ := by
  have hu := right_row_ids_unique_ok; unfold checkRightRowIdsUnique at hu
  simp only [Bool.and_eq_true, beq_iff_eq] at hu
  exact generic_rowId_eq_iff RightRowEntry.rowId rightBlockRows0 rightBlockRows1 rightBlockRows2
    rightBlockRows3 rightBlockRows4 allRightBlockRows rfl rfl rfl rfl rfl hu.2 b₁ b₂ r₁ r₂

/-! ## 2. Generic 3-Slot Remaining Codes (`remCode3`, `leftRowRemCode`, `rightRowRemCode`) -/

noncomputable def remCode3 (side : Bool) (s0 s1 s2 : ℕ)
    (hw0 : stateWidthAt s0 = 7) (hw1 : stateWidthAt s1 = 13) (hw2 : stateWidthAt s2 = 10) :
    Finset (PartialWord CopyCoord) :=
  open scoped Classical in
  ((remCode side ⟨0, by omega⟩ s0 0 (by show 0 + _ ≤ 7; omega) ×ˢ
    remCode side ⟨1, by omega⟩ s1 0 (by show 0 + _ ≤ 13; omega)) ×ˢ
    remCode side ⟨2, by omega⟩ s2 0 (by show 0 + _ ≤ 10; omega)).image
    fun p => mergePW (mergePW p.1.1 p.1.2) p.2

noncomputable def leftRowRemCode (b : Fin 5) (r : C9aLeftRow b) : Finset (PartialWord CopyCoord) :=
  let re := leftRowEntryOf b r
  have hv := leftRowValidSpec_of b r
  remCode3 false re.s0 re.s1 re.s2 hv.hw0 hv.hw1 hv.hw2

noncomputable def rightRowRemCode (b : Fin 5) (r : C9aRightRow b) : Finset (PartialWord CopyCoord) :=
  let re := rightRowEntryOf b r
  have hv := rightRowValidSpec_of b r
  remCode3 true re.s0 re.s1 re.s2 hv.hw0 hv.hw1 hv.hw2

private lemma remCode3_props (side : Bool) (s0 s1 s2 : ℕ)
    (hs0 : s0 < numStates) (hs1 : s1 < numStates) (hs2 : s2 < numStates)
    (hw0 : stateWidthAt s0 = 7) (hw1 : stateWidthAt s1 = 13) (hw2 : stateWidthAt s2 = 10)
    (hnc0 : stateHasClosed s0 = false) (hnc2 : stateHasClosed s2 = false) :
    IsPartialCode (remCode3 side s0 s1 s2 hw0 hw1 hw2) ∧
    (∀ w ∈ remCode3 side s0 s1 s2 hw0 hw1 hw2, ∀ c, (w c).isSome = true → c.side = side) ∧
    (∀ w ∈ remCode3 side s0 s1 s2 hw0 hw1 hw2, ∀ c, (w c).isSome = true →
      (∃ s : Slot, ∃ g j, c = .slot side s g j ∧ stateFreePrefix (slotStateOf3 s0 s1 s2 s) ≤ g.val) ∨
      (∃ p g j, c = .closedPriv side p g j)) ∧
    (∀ t : ℝ, 0 < t → pwWeight t (remCode3 side s0 s1 s2 hw0 hw1 hw2) =
      polyEval t (polyMul (polyMul (statePoly s0) (statePoly s1)) (statePoly s2))) := by
  open scoped Classical in
  have hp0 := remCode_props side ⟨0, by omega⟩ s0 hs0 0 (by show 0 + _ ≤ 7; omega)
  have hp1 := remCode_props side ⟨1, by omega⟩ s1 hs1 0 (by show 0 + _ ≤ 13; omega)
  have hp2 := remCode_props side ⟨2, by omega⟩ s2 hs2 0 (by show 0 + _ ≤ 10; omega)
  set C0 := remCode side ⟨0, by omega⟩ s0 0 (by show 0 + _ ≤ 7; omega)
  set C1 := remCode side ⟨1, by omega⟩ s1 0 (by show 0 + _ ≤ 13; omega)
  set C2 := remCode side ⟨2, by omega⟩ s2 0 (by show 0 + _ ≤ 10; omega)
  have hd01 : ∀ w0 ∈ C0, ∀ w1 ∈ C1, SupportDisjoint w0 w1 := by
    intro w0 h0 w1 h1 c
    cases hc0 : w0 c with
    | none => exact Or.inl rfl
    | some _ => cases hc1 : w1 c with
      | none => exact Or.inr rfl
      | some _ =>
        exfalso
        rcases hp0.2.1 w0 h0 c (by simp [hc0]) with ⟨g0, j0, rfl, _, _⟩ | ⟨hcl0, _⟩
        · rcases hp1.2.1 w1 h1 (.slot side ⟨0, by omega⟩ g0 j0) (by rw [hc1]; rfl) with ⟨_, _, heq, _, _⟩ | ⟨_, _, _, _, heq⟩ <;> cases heq
        · rw [hnc0] at hcl0; cases hcl0
  have hd01_2 : ∀ w0 ∈ C0, ∀ w1 ∈ C1, ∀ w2 ∈ C2, SupportDisjoint (mergePW w0 w1) w2 := by
    intro w0 h0 w1 h1 w2 h2 c
    cases h12 : mergePW w0 w1 c with
    | none => exact Or.inl rfl
    | some _ => cases hc2 : w2 c with
      | none => exact Or.inr rfl
      | some _ =>
        exfalso
        have h12' : (mergePW w0 w1 c).isSome = true := by simp [h12]
        rcases hp2.2.1 w2 h2 c (by simp [hc2]) with ⟨g2, j2, rfl, _, _⟩ | ⟨hcl2, _⟩
        · rw [mergePW_isSome_iff] at h12'
          rcases h12' with hm0 | hm1
          · rcases hp0.2.1 w0 h0 (.slot side ⟨2, by omega⟩ g2 j2) hm0 with ⟨_, _, heq, _, _⟩ | ⟨hcl0, _⟩
            · cases heq
            · rw [hnc0] at hcl0; cases hcl0
          · rcases hp1.2.1 w1 h1 (.slot side ⟨2, by omega⟩ g2 j2) hm1 with ⟨_, _, heq, _, _⟩ | ⟨_, _, _, _, heq⟩ <;> cases heq
        · rw [hnc2] at hcl2; cases hcl2
  have hrc_eq : remCode3 side s0 s1 s2 hw0 hw1 hw2 = ((C0 ×ˢ C1) ×ˢ C2).image fun p => mergePW (mergePW p.1.1 p.1.2) p.2 := rfl
  have hsep_pair : ∀ p1 ∈ (C0 ×ˢ C1) ×ˢ C2, ∀ p2 ∈ (C0 ×ˢ C1) ×ˢ C2, p1 ≠ p2 →
      PWSeparated (mergePW (mergePW p1.1.1 p1.1.2) p1.2) (mergePW (mergePW p2.1.1 p2.1.2) p2.2) := by
    rintro ⟨⟨a0, a1⟩, a2⟩ ha ⟨⟨b0, b1⟩, b2⟩ hb hne
    rw [Finset.mem_product, Finset.mem_product] at ha hb
    by_cases h0 : a0 = b0
    · by_cases h1 : a1 = b1
      · have h2 : a2 ≠ b2 := fun e => hne (by subst h0 h1 e; rfl)
        exact pwSeparated_mergePW_right (hd01_2 a0 ha.1.1 a1 ha.1.2 a2 ha.2)
          (hd01_2 b0 hb.1.1 b1 hb.1.2 b2 hb.2) (hp2.1 a2 ha.2 b2 hb.2 h2)
      · exact pwSeparated_mergePW_left (pwSeparated_mergePW_right (hd01 a0 ha.1.1 a1 ha.1.2)
          (hd01 b0 hb.1.1 b1 hb.1.2) (hp1.1 a1 ha.1.2 b1 hb.1.2 h1))
    · exact pwSeparated_mergePW_left (pwSeparated_mergePW_left (hp0.1 a0 ha.1.1 b0 hb.1.1 h0))
  rw [hrc_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx y hy hne; rw [Finset.mem_image] at hx hy
    rcases hx with ⟨p1, hp1, rfl⟩; rcases hy with ⟨p2, hp2, rfl⟩
    exact hsep_pair p1 hp1 p2 hp2 fun e => hne (by subst e; rfl)
  · intro w hw c hc; rw [Finset.mem_image] at hw
    rcases hw with ⟨⟨⟨w0, w1⟩, w2⟩, hp, rfl⟩
    rw [Finset.mem_product, Finset.mem_product] at hp
    rw [mergePW_isSome_iff, mergePW_isSome_iff] at hc
    rcases hc with (hc0 | hc1) | hc2
    · rcases hp0.2.1 w0 hp.1.1 c hc0 with ⟨_, _, rfl, _, _⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl
    · rcases hp1.2.1 w1 hp.1.2 c hc1 with ⟨_, _, rfl, _, _⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl
    · rcases hp2.2.1 w2 hp.2 c hc2 with ⟨_, _, rfl, _, _⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl
  · intro w hw c hc; rw [Finset.mem_image] at hw
    rcases hw with ⟨⟨⟨w0, w1⟩, w2⟩, hp, rfl⟩
    rw [Finset.mem_product, Finset.mem_product] at hp
    rw [mergePW_isSome_iff, mergePW_isSome_iff] at hc
    rcases hc with (hc0 | hc1) | hc2
    · rcases hp0.2.1 w0 hp.1.1 c hc0 with ⟨g, j, rfl, hlo, _⟩ | ⟨hcl0, _⟩
      · exact Or.inl ⟨⟨0, by omega⟩, g, j, rfl, by simpa [slotStateOf3] using hlo⟩
      · rw [hnc0] at hcl0; cases hcl0
    · rcases hp1.2.1 w1 hp.1.2 c hc1 with ⟨g, j, rfl, hlo, _⟩ | ⟨_, p, g, j, rfl⟩
      · exact Or.inl ⟨⟨1, by omega⟩, g, j, rfl, by simpa [slotStateOf3] using hlo⟩
      · exact Or.inr ⟨p, g, j, rfl⟩
    · rcases hp2.2.1 w2 hp.2 c hc2 with ⟨g, j, rfl, hlo, _⟩ | ⟨hcl2, _⟩
      · exact Or.inl ⟨⟨2, by omega⟩, g, j, rfl, by simpa [slotStateOf3] using hlo⟩
      · rw [hnc2] at hcl2; cases hcl2
  · intro t ht; unfold pwWeight
    have hinj : Set.InjOn (fun p : (PartialWord CopyCoord × PartialWord CopyCoord) × PartialWord CopyCoord =>
        mergePW (mergePW p.1.1 p.1.2) p.2) (((C0 ×ˢ C1) ×ˢ C2 : Finset _) : Set _) := by
      intro p1 hp1 p2 hp2 heq; by_contra hne
      exact pwSeparated_ne (hsep_pair p1 hp1 p2 hp2 hne) heq
    rw [Finset.sum_image hinj]
    have hsc : ∀ p ∈ (C0 ×ˢ C1) ×ˢ C2,
        (t⁻¹) ^ specCount (mergePW (mergePW p.1.1 p.1.2) p.2) =
        ((t⁻¹) ^ specCount p.1.1 * (t⁻¹) ^ specCount p.1.2) * (t⁻¹) ^ specCount p.2 := by
      rintro ⟨⟨w0, w1⟩, w2⟩ hp; rw [Finset.mem_product, Finset.mem_product] at hp
      rw [specCount_mergePW (hd01_2 w0 hp.1.1 w1 hp.1.2 w2 hp.2),
          specCount_mergePW (hd01 w0 hp.1.1 w1 hp.1.2), pow_add, pow_add]
    rw [Finset.sum_congr rfl hsc, Finset.sum_product]; dsimp only
    rw [← Finset.sum_mul_sum, Finset.sum_product]; dsimp only
    rw [← Finset.sum_mul_sum]
    change (pwWeight t C0 * pwWeight t C1) * pwWeight t C2 = _
    rw [hp0.2.2.1 t ht, hp1.2.2.1 t ht, hp2.2.2.1 t ht, polyEval_mul, polyEval_mul]

lemma leftRowRemCode_props (b : Fin 5) (r : C9aLeftRow b) :
    let re := leftRowEntryOf b r
    IsPartialCode (leftRowRemCode b r) ∧
    (∀ w ∈ leftRowRemCode b r, ∀ c, (w c).isSome = true → c.side = false) ∧
    (∀ w ∈ leftRowRemCode b r, ∀ c, (w c).isSome = true →
      (∃ s : Slot, ∃ g j, c = .slot false s g j ∧ stateFreePrefix (slotStateOf3 re.s0 re.s1 re.s2 s) ≤ g.val) ∨
      (∃ p g j, c = .closedPriv false p g j)) ∧
    (∀ t : ℝ, 0 < t → pwWeight t (leftRowRemCode b r) = polyEval t (leftRowPoly re)) := by
  have hv := leftRowValidSpec_of b r
  exact remCode3_props false _ _ _ hv.hs0 hv.hs1 hv.hs2 hv.hw0 hv.hw1 hv.hw2 hv.hnc0 hv.hnc2

lemma rightRowRemCode_props (b : Fin 5) (r : C9aRightRow b) :
    let re := rightRowEntryOf b r
    IsPartialCode (rightRowRemCode b r) ∧
    (∀ w ∈ rightRowRemCode b r, ∀ c, (w c).isSome = true → c.side = true) ∧
    (∀ w ∈ rightRowRemCode b r, ∀ c, (w c).isSome = true →
      (∃ s : Slot, ∃ g j, c = .slot true s g j ∧ stateFreePrefix (slotStateOf3 re.s0 re.s1 re.s2 s) ≤ g.val) ∨
      (∃ p g j, c = .closedPriv true p g j)) ∧
    (∀ t : ℝ, 0 < t → pwWeight t (rightRowRemCode b r) = polyEval t (rightRowPoly re)) := by
  have hv := rightRowValidSpec_of b r
  exact remCode3_props true _ _ _ hv.hs0 hv.hs1 hv.hs2 hv.hw0 hv.hw1 hv.hw2 hv.hnc0 hv.hnc2

private lemma remCode3_slot_agrees (side : Bool) (s0 s1 s2 : ℕ)
    (hs0 : s0 < numStates) (hs1 : s1 < numStates) (hs2 : s2 < numStates)
    (hw0 : stateWidthAt s0 = 7) (hw1 : stateWidthAt s1 = 13) (hw2 : stateWidthAt s2 = 10)
    (hnc0 : stateHasClosed s0 = false) (hnc2 : stateHasClosed s2 = false)
    {rem w_full : PartialWord CopyCoord} (hrem : rem ∈ remCode3 side s0 s1 s2 hw0 hw1 hw2)
    (hag_rem : AgreesOn rem w_full) (s : Slot)
    (hs_w : 0 + stateWidthAt (slotStateOf3 s0 s1 s2 s) ≤ slotWidth s) :
    ∃ w_s ∈ remCode side s (slotStateOf3 s0 s1 s2 s) 0 hs_w, AgreesOn w_s w_full := by
  open scoped Classical in
  unfold remCode3 at hrem; rw [Finset.mem_image] at hrem
  rcases hrem with ⟨⟨⟨w0, w1⟩, w2⟩, hp, rfl⟩
  rw [Finset.mem_product, Finset.mem_product] at hp
  have hp0 := (remCode_props side ⟨0, by omega⟩ s0 hs0 0 (by show 0 + _ ≤ 7; omega)).2.1
  have hp1 := (remCode_props side ⟨1, by omega⟩ s1 hs1 0 (by show 0 + _ ≤ 13; omega)).2.1
  have hp2 := (remCode_props side ⟨2, by omega⟩ s2 hs2 0 (by show 0 + _ ≤ 10; omega)).2.1
  have hd01 : SupportDisjoint w0 w1 := by
    intro c; cases h1 : w0 c with
    | none => exact Or.inl rfl
    | some _ => cases h2 : w1 c with
      | none => exact Or.inr rfl
      | some _ =>
        exfalso
        rcases hp0 w0 hp.1.1 c (by simp [h1]) with ⟨g0, j0, rfl, _, _⟩ | ⟨hc0, _⟩
        · rcases hp1 w1 hp.1.2 (.slot side ⟨0, by omega⟩ g0 j0) (by rw [h2]; rfl) with ⟨_, _, e, _, _⟩ | ⟨_, _, _, _, e⟩ <;> cases e
        · rw [hnc0] at hc0; cases hc0
  have hd012 : SupportDisjoint (mergePW w0 w1) w2 := by
    intro c; cases h1 : mergePW w0 w1 c with
    | none => exact Or.inl rfl
    | some _ => cases h2 : w2 c with
      | none => exact Or.inr rfl
      | some _ =>
        exfalso
        have h1' : (mergePW w0 w1 c).isSome = true := by simp [h1]
        rcases hp2 w2 hp.2 c (by simp [h2]) with ⟨g2, j2, rfl, _, _⟩ | ⟨hc2, _⟩
        · rw [mergePW_isSome_iff] at h1'
          rcases h1' with hm0 | hm1
          · rcases hp0 w0 hp.1.1 (.slot side ⟨2, by omega⟩ g2 j2) hm0 with ⟨_, _, e, _, _⟩ | ⟨hc0, _⟩
            · cases e
            · rw [hnc0] at hc0; cases hc0
          · rcases hp1 w1 hp.1.2 (.slot side ⟨2, by omega⟩ g2 j2) hm1 with ⟨_, _, e, _, _⟩ | ⟨_, _, _, _, e⟩ <;> cases e
        · rw [hnc2] at hc2; cases hc2
  fin_cases s
  · exact ⟨w0, hp.1.1, agreesOn_trans (agreesOn_mergePW_left w0 w1) (agreesOn_trans (agreesOn_mergePW_left _ w2) hag_rem)⟩
  · exact ⟨w1, hp.1.2, agreesOn_trans (agreesOn_mergePW_right hd01) (agreesOn_trans (agreesOn_mergePW_left _ w2) hag_rem)⟩
  · exact ⟨w2, hp.2, agreesOn_trans (agreesOn_mergePW_right hd012) hag_rem⟩

/-! ## 3. Left & Right Tag Invariants, Mode Shape, Support Disjointness, and `SlotMatchesState` -/

private lemma checkSupTag_elim {s0 s1 s2 s h a : ℕ} (hchk : checkSupTag s0 s1 s2 (s, h, a) = true) :
    ∃ (hs : s < 3) (ha : a < 2),
      let sl : Slot := ⟨s, hs⟩
      let st := slotStateOf3 s0 s1 s2 sl
      (∃ hh : h < numPolicies,
        let g : Pol := ⟨h, by unfold numPolicies at hh; omega⟩
        let w := c9aSupPolWidth g
        c9aIsSupPol g = true ∧ w ≤ slotWidth sl ∧ w ≤ stateFreePrefix st ∧
        (∀ wm, stateMark st = some (wm, true) → a = 1 ∧ wm = w)) ∨
      (∃ hc : 192 ≤ h ∧ h < 192 + numModeClasses,
        let c : C9aModeClass := ⟨h - 192, by omega⟩
        let w := c9aModeWidth c
        w ≤ slotWidth sl ∧ w ≤ stateFreePrefix st ∧
        (∀ wm, stateMark st = some (wm, true) → a = 1 ∧ wm = w)) := by
  unfold checkSupTag at hchk; dsimp only at hchk
  by_cases hs : s < 3
  · rw [dite_eq_left_of_eq_true (eq_true hs)] at hchk
    by_cases ha : a < 2
    · rw [dite_eq_left_of_eq_true (eq_true ha)] at hchk
      refine ⟨hs, ha, ?_⟩
      by_cases hh : h < numPolicies
      · rw [dite_eq_left_of_eq_true (eq_true hh)] at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
        left; refine ⟨hh, hchk.1.1.1, hchk.1.1.2, hchk.1.2, fun wm hm => ?_⟩
        have hm' := hchk.2; rw [hm] at hm'
        simp only [Bool.and_eq_true, beq_iff_eq] at hm'; exact hm'
      · rw [dite_eq_right_of_eq_false (eq_false hh)] at hchk
        by_cases hc : 192 ≤ h ∧ h < 192 + numModeClasses
        · rw [dite_eq_left_of_eq_true (eq_true hc)] at hchk
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
          right; refine ⟨hc, hchk.1.1, hchk.1.2, fun wm hm => ?_⟩
          have hm' := hchk.2; rw [hm] at hm'
          simp only [Bool.and_eq_true, beq_iff_eq] at hm'; exact hm'
        · rw [dite_eq_right_of_eq_false (eq_false hc)] at hchk; cases hchk
    · rw [dite_eq_right_of_eq_false (eq_false ha)] at hchk; cases hchk
  · rw [dite_eq_right_of_eq_false (eq_false hs)] at hchk; cases hchk

private lemma checkOrdReqTag_elim {s0 s1 s2 s h c : ℕ} (hchk : checkOrdReqTag s0 s1 s2 (s, h, c) = true) :
    ∃ (hs : s < 3) (hh : h < numPolicies),
      let sl : Slot := ⟨s, hs⟩
      let g : Pol := ⟨h, by unfold numPolicies at hh; omega⟩
      let st := slotStateOf3 s0 s1 s2 sl
      c9aIsSupPol g = false ∧ c < 2 ∧
      ∀ inst ∈ policies[h]!,
        let sh := jointShapes[inst.shapeId]!
        let w := entryWidth (sh[inst.distPos.toNat]!)
        w ≤ slotWidth sl ∧ w ≤ stateFreePrefix st ∧ stateMark st = some (w, c == 1) := by
  unfold checkOrdReqTag at hchk; dsimp only at hchk
  by_cases hs : s < 3
  · rw [dite_eq_left_of_eq_true (eq_true hs)] at hchk
    by_cases hh : h < numPolicies
    · rw [dite_eq_left_of_eq_true (eq_true hh)] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hchk
      exact ⟨hs, hh, hchk.1.1, hchk.1.2, fun inst hi => by
        have h1 := hchk.2 inst hi; exact ⟨h1.1.1, h1.1.2, h1.2⟩⟩
    · rw [dite_eq_right_of_eq_false (eq_false hh)] at hchk; cases hchk
  · rw [dite_eq_right_of_eq_false (eq_false hs)] at hchk; cases hchk

private lemma checkCplReqTag_elim {s0 s1 s2 sA h kind : ℕ} (hchk : checkCplReqTag s0 s1 s2 (sA, h, kind) = true) :
    ∃ (_hh : numPolicies ≤ h ∧ h < numActivePols),
      let cp := couplings[h - numPolicies]!
      let sh := jointShapes[cp.shapeId]!
      let wA := entryWidth (sh[cp.posJ]!)
      let wB := entryWidth (sh[cp.posK]!)
      let slA : Slot := if cp.slotA == 1 then ⟨1, by omega⟩ else ⟨2, by omega⟩
      let slB : Slot := if cp.slotB == 1 then ⟨1, by omega⟩ else ⟨2, by omega⟩
      let stA := slotStateOf3 s0 s1 s2 slA
      let stB := slotStateOf3 s0 s1 s2 slB
      sA = cp.slotA ∧ kind < 3 ∧
      wA ≤ slotWidth slA ∧ wB ≤ slotWidth slB ∧
      wA ≤ stateFreePrefix stA ∧ wB ≤ stateFreePrefix stB ∧
      stateMark stA = some (wA, kind != 0) ∧
      (if kind == 0 then stateMark stB = none else stateMark stB = some (wB, kind == 2)) ∧
      stateMark s0 = none := by
  unfold checkCplReqTag at hchk; dsimp only at hchk
  by_cases hh : numPolicies ≤ h ∧ h < numActivePols
  · rw [dite_eq_left_of_eq_true (eq_true hh)] at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
    refine ⟨hh, beq_iff_eq.mp h1, of_decide_eq_true h2, of_decide_eq_true h3,
      of_decide_eq_true h4, of_decide_eq_true h5, of_decide_eq_true h6,
      beq_iff_eq.mp h7, ?_, beq_iff_eq.mp h9⟩
    by_cases hk0 : (kind == 0) = true
    · simp only [hk0, ↓reduceIte, beq_iff_eq] at h8 ⊢; exact h8
    · have hk0f : (kind == 0) = false := Bool.eq_false_iff.mpr hk0
      simp only [hk0f, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h8 ⊢; exact h8
  · rw [dite_eq_right_of_eq_false (eq_false hh)] at hchk; cases hchk

lemma c9aLeftSupMarks_len {i : Fin 5} (r : C9aLeftRow i) : (c9aLeftSupMarks r).length ≤ 2 := by
  simpa [c9aLeftSupMarks] using (leftRowValidSpec_of i r).hsup_len

lemma c9aLeftReqCalls_len {i : Fin 5} (r : C9aLeftRow i) : (c9aLeftReqCalls r).length ≤ 2 := by
  simpa [c9aLeftReqCalls] using (leftRowValidSpec_of i r).hlreq_len

lemma c9aRightReqCalls_len {j : Fin 5} (r : C9aRightRow j) : (c9aRightReqCalls r).length ≤ 2 := by
  simpa [c9aRightReqCalls] using (rightRowValidSpec_of j r).hrreq_len

lemma c9aLeftSupMarks_pol {i : Fin 5} (r : C9aLeftRow i) :
    ∀ tag ∈ c9aLeftSupMarks r,
      match tag.2.1 with
      | .inl g => c9aIsSupPol g = true ∧ c9aSupPolWidth g ≤ slotWidth tag.1
      | .inr c => c9aModeWidth c ≤ slotWidth tag.1 := by
  have hv := leftRowValidSpec_of i r
  intro tag htag
  unfold c9aLeftSupMarks at htag; rw [List.mem_map] at htag
  rcases htag with ⟨⟨s, h, a⟩, hm, rfl⟩
  obtain ⟨hs, _, hcase⟩ := checkSupTag_elim (hv.hsup_all (s, h, a) hm)
  have hseq : (⟨s % 3, Nat.mod_lt _ (by omega)⟩ : Slot) = ⟨s, hs⟩ := Fin.ext (Nat.mod_eq_of_lt hs)
  rcases hcase with ⟨hh, his, hw, _, _⟩ | ⟨hc, hw, _, _⟩
  · have hlt192 : h < 192 := by unfold numPolicies at hh; omega
    simp only [toSupTag, toSupSrc, hlt192, ↓reduceDIte, hseq]
    exact ⟨his, hw⟩
  · have hnot192 : ¬ (h < 192) := by omega
    have hmod : (h - 192) % numModeClasses = h - 192 := Nat.mod_eq_of_lt (by omega)
    simp only [toSupTag, toSupSrc, hnot192, ↓reduceDIte, hseq]
    have hceq : (⟨(h - 192) % numModeClasses, Nat.mod_lt _ (by unfold numModeClasses; omega)⟩ : C9aModeClass) =
        ⟨h - 192, by omega⟩ := Fin.ext hmod
    rw [hceq]; exact hw

lemma c9aLeftModeCond_shape {i : Fin 5} (r : C9aLeftRow i) :
    match c9aLeftModeCond r with
    | .always => ∀ tag ∈ c9aLeftSupMarks r, ∃ g, tag.2.1 = .inl g
    | .off c => c9aLeftSupMarks r = [] ∨
        ∃ a0, c9aLeftSupMarks r = [(c9aModeSlot c, .inl (c9aModePartner c), a0)]
    | .on c =>
      c9aLeftSupMarks r = [(c9aModeSlot c, .inl (c9aModePartner c), false)] ∨
      ∃ s a1, c9aLeftSupMarks r = [(c9aModeSlot c, .inl (c9aModePartner c), true), (s, .inr c, a1)] := by
  have hv := leftRowValidSpec_of i r
  have hms := hv.hmode_shape
  unfold checkModeShape at hms
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hms
  rcases hms with ⟨hmle, hbody⟩
  unfold c9aLeftModeCond toModeCond
  by_cases hm0 : (leftRowEntryOf i r).modeKind == 0
  · simp only [hm0, ↓reduceIte] at hbody ⊢
    intro tag htag
    unfold c9aLeftSupMarks at htag; rw [List.mem_map] at htag
    rcases htag with ⟨⟨s, h, a⟩, hm, rfl⟩
    have hh : h < numPolicies := of_decide_eq_true (List.all_eq_true.mp hbody _ hm)
    have h192 : h < 192 := by unfold numPolicies at hh; omega
    exact ⟨⟨h, h192⟩, by simp [toSupTag, toSupSrc, h192]⟩
  · have hm0f : ((leftRowEntryOf i r).modeKind == 0) = false := Bool.eq_false_iff.mpr hm0
    simp only [hm0f, Bool.false_eq_true, ↓reduceIte] at hbody ⊢
    have hpos : 0 < (leftRowEntryOf i r).modeKind := by
      have : (leftRowEntryOf i r).modeKind ≠ 0 := fun e => hm0 (beq_iff_eq.mpr e)
      omega
    set x := (leftRowEntryOf i r).modeKind - 1
    set cid := x / 2
    have hcid_lt : cid < numModeClasses := by unfold numModeClasses at hmle ⊢; omega
    have hcid_mod : cid % numModeClasses = cid := Nat.mod_eq_of_lt hcid_lt
    let c : C9aModeClass := ⟨cid % numModeClasses, Nat.mod_lt _ (by unfold numModeClasses; omega)⟩
    have hcval : c.val = cid := hcid_mod
    have hpartner_eq : ∀ {sl h : ℕ}, sl < 3 → h < numPolicies →
        sl = (modeClasses[cid]!).partnerSlot → h = (modeClasses[cid]!).partnerPol →
        (⟨sl % 3, Nat.mod_lt _ (by omega)⟩ : Slot) = c9aModeSlot c ∧
        toSupSrc h = .inl (c9aModePartner c) := by
      intro sl h hsl hh heq_s heq_h
      have h192 : h < 192 := by unfold numPolicies at hh; omega
      constructor
      · unfold c9aModeSlot; rw [hcval, ← heq_s, dite_eq_left_of_eq_true (eq_true hsl)]
        ext; exact Nat.mod_eq_of_lt hsl
      · unfold toSupSrc c9aModePartner
        rw [dite_eq_left_of_eq_true (eq_true h192), hcval, ← heq_h, dite_eq_left_of_eq_true (eq_true h192)]
    have hmc_partner_lt : (modeClasses[cid]!).partnerPol < numPolicies := by
      have hall : (List.range numModeClasses).all (fun k => decide ((modeClasses[k]!).partnerPol < numPolicies)) = true := by
        decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp hall cid (List.mem_range.mpr hcid_lt))
    by_cases heven : x % 2 == 0
    · simp only [heven, ↓reduceIte] at hbody
      simp only [show (((leftRowEntryOf i r).modeKind - 1) % 2 == 0) = true from heven, ↓reduceIte]
      cases hls : (leftRowEntryOf i r).leftSup with
      | nil => left; simp [c9aLeftSupMarks, hls]
      | cons t1 rest =>
        cases rest with
        | cons _ _ => rw [hls] at hbody; cases hbody
        | nil =>
          rcases t1 with ⟨sl, h, a⟩
          rw [hls] at hbody
          simp only [Bool.and_eq_true, beq_iff_eq] at hbody
          obtain ⟨hsl, _, hcase⟩ := checkSupTag_elim (hv.hsup_all _ (by rw [hls]; exact List.mem_cons_self))
          have hh : h < numPolicies := by
            rcases hcase with ⟨hh, _⟩ | ⟨hc, _⟩
            · exact hh
            · exfalso; unfold numPolicies at hmc_partner_lt; omega
          obtain ⟨hs_eq, hh_eq⟩ := hpartner_eq hsl hh hbody.1 hbody.2
          right; refine ⟨a == 1, ?_⟩
          simp [c9aLeftSupMarks, hls, toSupTag, hs_eq, hh_eq]; exact ⟨rfl, rfl⟩
    · have hevenf : (x % 2 == 0) = false := Bool.eq_false_iff.mpr heven
      simp only [hevenf, Bool.false_eq_true, ↓reduceIte] at hbody
      simp only [show (((leftRowEntryOf i r).modeKind - 1) % 2 == 0) = false from hevenf, Bool.false_eq_true, ↓reduceIte]
      cases hls : (leftRowEntryOf i r).leftSup with
      | nil => rw [hls] at hbody; cases hbody
      | cons t1 rest =>
        cases rest with
        | nil =>
          rcases t1 with ⟨sl, h, a⟩
          rw [hls] at hbody
          simp only [Bool.and_eq_true, beq_iff_eq] at hbody
          obtain ⟨hsl, _, hcase⟩ := checkSupTag_elim (hv.hsup_all _ (by rw [hls]; exact List.mem_cons_self))
          have hh : h < numPolicies := by
            rcases hcase with ⟨hh, _⟩ | ⟨hc, _⟩
            · exact hh
            · exfalso; unfold numPolicies at hmc_partner_lt; omega
          obtain ⟨hs_eq, hh_eq⟩ := hpartner_eq hsl hh hbody.1.1 hbody.1.2
          left
          simp [c9aLeftSupMarks, hls, toSupTag, hs_eq, hh_eq, hbody.2]; exact ⟨rfl, rfl⟩
        | cons t2 rest2 =>
          cases rest2 with
          | cons _ _ => rw [hls] at hbody; cases hbody
          | nil =>
            rcases t1 with ⟨sl0, h0, a0⟩; rcases t2 with ⟨sl1, h1, a1⟩
            rw [hls] at hbody
            simp only [Bool.and_eq_true, beq_iff_eq] at hbody
            obtain ⟨hsl0, _, hcase0⟩ := checkSupTag_elim (hv.hsup_all _ (by rw [hls]; exact List.mem_cons_self))
            have hh0 : h0 < numPolicies := by
              rcases hcase0 with ⟨hh, _⟩ | ⟨hc, _⟩
              · exact hh
              · exfalso; unfold numPolicies at hmc_partner_lt; omega
            obtain ⟨hs0_eq, hh0_eq⟩ := hpartner_eq hsl0 hh0 hbody.1.1.1 hbody.1.1.2
            have hh1_eq : toSupSrc h1 = .inr c := by
              rw [hbody.2]; unfold toSupSrc
              have hnot : ¬ (192 + cid < 192) := by omega
              rw [dite_eq_right_of_eq_false (eq_false hnot)]
              apply congrArg Sum.inr
              ext; dsimp only [c]; exact congrArg (· % numModeClasses) (by omega)
            right; refine ⟨⟨sl1 % 3, Nat.mod_lt _ (by omega)⟩, a1 == 1, ?_⟩
            simp [c9aLeftSupMarks, hls, toSupTag, hs0_eq, hh0_eq, hbody.1.2, hh1_eq]; exact ⟨⟨rfl, rfl⟩, rfl⟩

lemma c9aLeftSupMarks_nodup_slot {i : Fin 5} (r : C9aLeftRow i) :
    ((c9aLeftSupMarks r).map Prod.fst).Nodup := by
  have hv := leftRowValidSpec_of i r
  have hnd := (List.nodup_append.mp (nodupNat_sound hv.hnd_left)).1
  have hlt : ∀ t ∈ (leftRowEntryOf i r).leftSup, t.1 < 3 := by
    rintro ⟨s, h, a⟩ ht; exact (checkSupTag_elim (hv.hsup_all _ ht)).1
  unfold c9aLeftSupMarks; rw [List.map_map]
  have heq : ((leftRowEntryOf i r).leftSup.map (Prod.fst ∘ toSupTag)).map Fin.val =
      (leftRowEntryOf i r).leftSup.map Prod.fst := by
    rw [List.map_map]; apply List.map_congr_left
    intro t ht; simp [toSupTag, Nat.mod_eq_of_lt (hlt t ht)]
  exact List.Nodup.of_map Fin.val (by rwa [heq])

lemma c9aLeftReqCalls_pol {i : Fin 5} (r : C9aLeftRow i) :
    ∀ rc ∈ c9aLeftReqCalls r, c9aIsSupPol rc.2.1 = false := by
  have hv := leftRowValidSpec_of i r
  intro rc hrc
  unfold c9aLeftReqCalls at hrc; rw [List.mem_map] at hrc
  rcases hrc with ⟨⟨s, h, c⟩, hm, rfl⟩
  obtain ⟨_, hh, hnsup, _, _⟩ := checkOrdReqTag_elim (hv.hlreq_all (s, h, c) hm)
  have h192 : h < 192 := by unfold numPolicies at hh; omega
  have hgeq : (⟨h % 192, Nat.mod_lt _ (by omega)⟩ : Pol) = ⟨h, h192⟩ := Fin.ext (Nat.mod_eq_of_lt h192)
  simp only [toReqCall, hgeq]; exact hnsup

lemma c9aLeftReqCalls_nodup_slot {i : Fin 5} (r : C9aLeftRow i) :
    ((c9aLeftReqCalls r).map Prod.fst).Nodup := by
  have hv := leftRowValidSpec_of i r
  have hnd := (List.nodup_append.mp (nodupNat_sound hv.hnd_left)).2.1
  have hlt : ∀ t ∈ (leftRowEntryOf i r).leftReq, t.1 < 3 := by
    rintro ⟨s, h, c⟩ ht; exact (checkOrdReqTag_elim (hv.hlreq_all _ ht)).1
  unfold c9aLeftReqCalls; rw [List.map_map]
  have heq : ((leftRowEntryOf i r).leftReq.map (Prod.fst ∘ toReqCall)).map Fin.val =
      (leftRowEntryOf i r).leftReq.map Prod.fst := by
    rw [List.map_map]; apply List.map_congr_left
    intro t ht; simp [toReqCall, Nat.mod_eq_of_lt (hlt t ht)]
  exact List.Nodup.of_map Fin.val (by rwa [heq])

lemma c9aRightReqCalls_pol {j : Fin 5} (r : C9aRightRow j) :
    ∀ rc ∈ c9aRightReqCalls r, c9aIsSupPol rc.2.1 = false := by
  have hv := rightRowValidSpec_of j r
  have hr_ok := hv.hrreq_ok
  intro rc hrc
  unfold c9aRightReqCalls at hrc; rw [List.mem_map] at hrc
  rcases hrc with ⟨⟨s, h, c⟩, hm, rfl⟩
  cases hrr : (rightRowEntryOf j r).rightReq with
  | nil => rw [hrr] at hm; cases hm
  | cons t1 rest =>
    cases rest with
    | nil =>
      rw [hrr] at hm hr_ok
      simp only [List.mem_singleton] at hm; subst hm
      by_cases hge : h ≥ numPolicies
      · simp only [hge, ↓reduceIte] at hr_ok
        obtain ⟨hh, _⟩ := checkCplReqTag_elim hr_ok
        unfold c9aIsSupPol
        have hsz : policies.size = numPolicies := by
          have := policies_and_couplings_ok; unfold checkPoliciesAndCouplings at this
          simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1.1.1
        have h192 : h < 192 := by unfold numActivePols at hh; omega
        have hhm : h % 192 = h := Nat.mod_eq_of_lt h192
        simp [toReqCall, hhm, hsz, show ¬ h < numPolicies by omega]
      · simp only [hge, ↓reduceIte] at hr_ok
        obtain ⟨_, hh, hnsup, _, _⟩ := checkOrdReqTag_elim hr_ok
        have h192 : h < 192 := by unfold numPolicies at hh; omega
        have hgeq : (⟨h % 192, Nat.mod_lt _ (by omega)⟩ : Pol) = ⟨h, h192⟩ := Fin.ext (Nat.mod_eq_of_lt h192)
        simp only [toReqCall, hgeq]; exact hnsup
    | cons t2 rest2 =>
      rw [hrr] at hm hr_ok
      obtain ⟨_, hh, hnsup, _, _⟩ := checkOrdReqTag_elim (List.all_eq_true.mp hr_ok (s, h, c) hm)
      have h192 : h < 192 := by unfold numPolicies at hh; omega
      have hgeq : (⟨h % 192, Nat.mod_lt _ (by omega)⟩ : Pol) = ⟨h, h192⟩ := Fin.ext (Nat.mod_eq_of_lt h192)
      simp only [toReqCall, hgeq]; exact hnsup

lemma c9aRightReqCalls_nodup_slot {j : Fin 5} (r : C9aRightRow j) :
    ((c9aRightReqCalls r).map Prod.fst).Nodup := by
  have hv := rightRowValidSpec_of j r
  have hnd := nodupNat_sound hv.hnd_right
  have hr_ok := hv.hrreq_ok
  have hlt : ∀ t ∈ (rightRowEntryOf j r).rightReq, t.1 < 3 := by
    rintro ⟨s, h, c⟩ ht
    cases hrr : (rightRowEntryOf j r).rightReq with
    | nil => rw [hrr] at ht; cases ht
    | cons t1 rest =>
      cases rest with
      | nil =>
        rw [hrr] at ht hr_ok; simp only [List.mem_singleton] at ht; subst ht
        by_cases hge : h ≥ numPolicies
        · simp only [hge, ↓reduceIte] at hr_ok
          obtain ⟨hh, hsA, _⟩ := checkCplReqTag_elim hr_ok
          have hcp := policies_and_couplings_ok
          unfold checkPoliciesAndCouplings at hcp; simp only [Bool.and_eq_true] at hcp
          have hci := List.all_eq_true.mp hcp.2 (h - numPolicies)
            (List.mem_range.mpr (by unfold numPolicies at hh ⊢; unfold numActivePols at hh; unfold numCouplings; omega))
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hci
          rcases hci.1.1.1.1.1.1.1.1.1.1.1.2 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
        · simp only [hge, ↓reduceIte] at hr_ok
          exact (checkOrdReqTag_elim hr_ok).1
      | cons t2 rest2 =>
        rw [hrr] at ht hr_ok
        exact (checkOrdReqTag_elim (List.all_eq_true.mp hr_ok _ ht)).1
  unfold c9aRightReqCalls; rw [List.map_map]
  have heq : ((rightRowEntryOf j r).rightReq.map (Prod.fst ∘ toReqCall)).map Fin.val =
      (rightRowEntryOf j r).rightReq.map Prod.fst := by
    rw [List.map_map]; apply List.map_congr_left
    intro t ht; simp [toReqCall, Nat.mod_eq_of_lt (hlt t ht)]
  exact List.Nodup.of_map Fin.val (by rwa [heq])

lemma ordReqTag_desc {s0 s1 s2 : ℕ} {t : ℕ × ℕ × ℕ} (hchk : checkOrdReqTag s0 s1 s2 t = true)
    (inst : C9aReqInstr (toReqCall t).2.1) :
    ∃ d : ReqDesc, ∃ hd : reqDescOf (toReqCall t).2.1 inst = some d,
      d.isCoupled = false ∧
      let sl := (toReqCall t).1
      let w := entryWidth ((jointShapes[d.shapeId.val]!).get ⟨d.posJ, (reqDescOf_valid hd).hposJ⟩)
      w ≤ slotWidth sl ∧ w ≤ stateFreePrefix (slotStateOf3 s0 s1 s2 sl) ∧
      stateMark (slotStateOf3 s0 s1 s2 sl) = some (w, (toReqCall t).2.2.val == 1) := by
  rcases t with ⟨s, h, c⟩
  obtain ⟨hs, hh, hnsup, hc2, hall⟩ := checkOrdReqTag_elim hchk
  have h192 : h < 192 := by unfold numPolicies at hh; omega
  have hsm : s % 3 = s := Nat.mod_eq_of_lt hs
  have hhm : h % 192 = h := Nat.mod_eq_of_lt h192
  have hcm : c % 3 = c := Nat.mod_eq_of_lt (by omega)
  have hgeq : (toReqCall (s, h, c)).2.1 = ⟨h, h192⟩ := Fin.ext hhm
  have hseq : (toReqCall (s, h, c)).1 = ⟨s, hs⟩ := Fin.ext hsm
  have hcond : (toReqCall (s, h, c)).2.1.val < numPolicies ∧ c9aIsSupPol (toReqCall (s, h, c)).2.1 = false :=
    ⟨by rw [hgeq]; exact hh, by rw [hgeq]; exact hnsup⟩
  set i : Fin (policies[(toReqCall (s, h, c)).2.1.val]!).length := reqInstrEquiv hcond inst
  have hpi_mem : (policies[h]!).get (i.cast (by rw [hgeq])) ∈ policies[h]! := List.get_mem _ _
  have hpi := hall _ hpi_mem
  have hsid : ((policies[(toReqCall (s, h, c)).2.1.val]!).get i).shapeId < numJointShapes := by
    have hpol := policies_and_couplings_ok; unfold checkPoliciesAndCouplings at hpol
    simp only [Bool.and_eq_true, beq_iff_eq] at hpol
    have hp := List.all_eq_true.mp hpol.1.2 h (List.mem_range.mpr hh)
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    have hnotSup : ((policies[h]!)[0]!).distPos ≠ -1 := by
      have hsz : policies.size = numPolicies := hpol.1.1.1
      have hlt_sz : (⟨h, h192⟩ : Pol).val < policies.size := by dsimp; omega
      unfold c9aIsSupPol at hnsup; rw [dite_eq_left_of_eq_true (eq_true hlt_sz)] at hnsup
      cases hpl : policies[h] with
      | nil =>
        have hne : (policies[h]!).isEmpty = false := by simpa using hp.1
        have heq_empty : policies[h]! = [] := by rw [getElem!_pos policies h (by omega)]; exact hpl
        rw [heq_empty] at hne; cases hne
      | cons x xs =>
        rw [hpl] at hnsup
        have h0 : (policies[h]!)[0]! = x := by
          rw [getElem!_pos policies h (by omega), hpl]; rfl
        rw [h0]; intro e; simp [e] at hnsup
    have h2 := List.all_eq_true.mp hp.2.2 _ hpi_mem
    simp only [hnotSup, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h2
    simpa [hgeq] using h2.2.1.1.1.1.1.1.1
  refine ⟨⟨⟨((policies[(toReqCall (s, h, c)).2.1.val]!).get i).shapeId, hsid⟩,
    ((policies[(toReqCall (s, h, c)).2.1.val]!).get i).entries, false,
    ((policies[(toReqCall (s, h, c)).2.1.val]!).get i).distPos.toNat, 0, ⟨0, by omega⟩, ⟨1, by omega⟩⟩,
    ?_, rfl, ?_⟩
  · unfold reqDescOf
    rw [dite_eq_left_of_eq_true (eq_true hcond), dite_eq_left_of_eq_true (eq_true hsid)]
  · have hget_eq : ∀ hlt, (jointShapes[((policies[(toReqCall (s, h, c)).2.1.val]!).get i).shapeId]!).get
        ⟨((policies[(toReqCall (s, h, c)).2.1.val]!).get i).distPos.toNat, hlt⟩ =
        (jointShapes[((policies[h]!).get (i.cast (by rw [hgeq]))).shapeId]!)[((policies[h]!).get (i.cast (by rw [hgeq]))).distPos.toNat]! := by
      intro hlt
      have hlt' : ((policies[h]!).get (i.cast (by rw [hgeq]))).distPos.toNat <
          (jointShapes[((policies[h]!).get (i.cast (by rw [hgeq]))).shapeId]!).length := by
        simpa [hgeq] using hlt
      rw [List.get_eq_getElem, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some]
      simp [hgeq]
    dsimp only
    rw [hseq, hget_eq]
    simp only [toReqCall, hcm]
    exact ⟨hpi.1, hpi.2.1, hpi.2.2⟩

lemma cplReqTag_desc {s0 s1 s2 : ℕ} {t : ℕ × ℕ × ℕ} (hchk : checkCplReqTag s0 s1 s2 t = true)
    (inst : C9aReqInstr (toReqCall t).2.1) :
    ∃ d : ReqDesc, ∃ hd : reqDescOf (toReqCall t).2.1 inst = some d,
      ∃ hcpl : d.isCoupled = true,
      let wA := entryWidth ((jointShapes[d.shapeId.val]!).get ⟨d.posJ, (reqDescOf_valid hd).hposJ⟩)
      let wB := entryWidth ((jointShapes[d.shapeId.val]!).get ⟨d.posK, ((reqDescOf_valid hd).hposK hcpl).1⟩)
      (toReqCall t).1 = d.slotA ∧
      wA ≤ slotWidth d.slotA ∧ wB ≤ slotWidth d.slotB ∧
      wA ≤ stateFreePrefix (slotStateOf3 s0 s1 s2 d.slotA) ∧
      wB ≤ stateFreePrefix (slotStateOf3 s0 s1 s2 d.slotB) ∧
      stateMark (slotStateOf3 s0 s1 s2 d.slotA) = some (wA, (toReqCall t).2.2.val != 0) ∧
      (if (toReqCall t).2.2.val = 0 then stateMark (slotStateOf3 s0 s1 s2 d.slotB) = none
       else stateMark (slotStateOf3 s0 s1 s2 d.slotB) = some (wB, (toReqCall t).2.2.val == 2)) := by
  rcases t with ⟨sA, h, kind⟩
  obtain ⟨hh, hsA_eq, hk3, hwA_sl, hwB_sl, hwA_fp, hwB_fp, hmA, hmB, _⟩ := checkCplReqTag_elim hchk
  have h192 : h < 192 := by unfold numActivePols at hh; omega
  have hhm : h % 192 = h := Nat.mod_eq_of_lt h192
  have hkm : kind % 3 = kind := Nat.mod_eq_of_lt hk3
  have hcp := policies_and_couplings_ok; unfold checkPoliciesAndCouplings at hcp
  simp only [Bool.and_eq_true, beq_iff_eq] at hcp
  have hci := List.all_eq_true.mp hcp.2 (h - numPolicies)
    (List.mem_range.mpr (by unfold numPolicies at hh ⊢; unfold numActivePols at hh; unfold numCouplings; omega))
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hci
  have hsid : (couplings[h - numPolicies]!).shapeId < numJointShapes := hci.1.1.1.1.1.1.1.1.1.1.1.1
  have hslots := hci.1.1.1.1.1.1.1.1.1.1.1.2
  have hnot1 : ¬ ((toReqCall (sA, h, kind)).2.1.val < numPolicies ∧ c9aIsSupPol (toReqCall (sA, h, kind)).2.1 = false) := by
    simp [toReqCall, hhm]; omega
  have hcond2 : numPolicies ≤ (toReqCall (sA, h, kind)).2.1.val ∧ (toReqCall (sA, h, kind)).2.1.val < numActivePols := by
    simp [toReqCall, hhm]; exact hh
  let cp := couplings[h - numPolicies]!
  let slA : Slot := if cp.slotA == 1 then ⟨1, by omega⟩ else ⟨2, by omega⟩
  let slB : Slot := if cp.slotB == 1 then ⟨1, by omega⟩ else ⟨2, by omega⟩
  refine ⟨⟨⟨cp.shapeId, hsid⟩, cp.entries, true, cp.posJ, cp.posK, slA, slB⟩, ?_, rfl, ?_⟩
  · unfold reqDescOf
    rw [dite_eq_right_of_eq_false (eq_false hnot1), dite_eq_left_of_eq_true (eq_true hcond2)]
    have hsub : (toReqCall (sA, h, kind)).2.1.val - numPolicies = h - numPolicies := by simp [toReqCall, hhm]
    simp only [hsub, cp, hsid, ↓reduceDIte]; rfl
  · have hsA_sl : (toReqCall (sA, h, kind)).1 = slA := by
      rcases hslots with ⟨h1, _⟩ | ⟨h1, _⟩ <;> (ext; simp [toReqCall, slA, cp, hsA_eq, h1])
    have hgetJ : ∀ hlt, (jointShapes[cp.shapeId]!).get ⟨cp.posJ, hlt⟩ = (jointShapes[cp.shapeId]!)[cp.posJ]! :=
      fun hlt => by rw [List.get_eq_getElem, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    have hgetK : ∀ hlt, (jointShapes[cp.shapeId]!).get ⟨cp.posK, hlt⟩ = (jointShapes[cp.shapeId]!)[cp.posK]! :=
      fun hlt => by rw [List.get_eq_getElem, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    dsimp only; rw [hgetJ, hgetK]
    refine ⟨hsA_sl, hwA_sl, hwB_sl, hwA_fp, hwB_fp, ?_, ?_⟩
    · simp only [toReqCall, hkm]; exact hmA
    · simp only [toReqCall, hkm]
      by_cases hk0 : kind = 0
      · subst hk0; simp only [beq_self_eq_true, ↓reduceIte] at hmB; simp only [↓reduceIte]; exact hmB
      · have hk0f : (kind == 0) = false := beq_false_of_ne hk0
        simp only [hk0f, Bool.false_eq_true, ↓reduceIte] at hmB; simp only [hk0, ↓reduceIte]; exact hmB

private lemma ordReq_support_of_eq {side : Bool} {s0 s1 s2 : ℕ} {t : ℕ × ℕ × ℕ}
    {rc : ReqCall} (hrc : rc = toReqCall t) (hchk : checkOrdReqTag s0 s1 s2 t = true)
    (inst : C9aReqInstr rc.2.1) (w : JointWord (c9aReqParPools rc.2.1 inst))
    (hw : w ∈ c9aJointWords side rc.1 rc.2.1 inst) {c : CopyCoord} (hc : (w.loc c).isSome = true) :
    (∃ g j, c = .slot side rc.1 g j ∧ g.val < stateFreePrefix (slotStateOf3 s0 s1 s2 rc.1)) ∨
    (∃ p g j, c = .reqPriv side rc.1 p g j) := by
  subst hrc
  obtain ⟨d, hd, hord, hw_sl, hw_fp, _⟩ := ordReqTag_desc hchk inst
  rcases c9aJointWords_ord_support hd hord hw_sl hw hc with ⟨g, j, rfl, hglt⟩ | ⟨p, g, j, rfl⟩
  · exact Or.inl ⟨g, j, rfl, lt_of_lt_of_le hglt hw_fp⟩
  · exact Or.inr ⟨p, g, j, rfl⟩

private lemma cplReq_support_of_eq {s0 s1 s2 : ℕ} {t : ℕ × ℕ × ℕ}
    {rc : ReqCall} (hrc : rc = toReqCall t) (hchk : checkCplReqTag s0 s1 s2 t = true)
    (inst : C9aReqInstr rc.2.1) (w : JointWord (c9aReqParPools rc.2.1 inst))
    (hw : w ∈ c9aJointWords true rc.1 rc.2.1 inst) {c : CopyCoord} (hc : (w.loc c).isSome = true) :
    (∃ s : Slot, ∃ g j, c = .slot true s g j ∧ g.val < stateFreePrefix (slotStateOf3 s0 s1 s2 s)) ∨
    (∃ p g j, c = .reqPriv true rc.1 p g j) := by
  subst hrc
  obtain ⟨d, hd, hcpl, hslotA, _, _, hwA_fp, hwB_fp, _, _⟩ := cplReqTag_desc hchk inst
  rcases c9aJointWords_cpl_support hd hcpl hw hc with ⟨g, j, rfl, hlt⟩ | ⟨g, j, rfl, hlt⟩ | ⟨p, g, j, rfl⟩
  · exact Or.inl ⟨d.slotA, g, j, rfl, lt_of_lt_of_le hlt hwA_fp⟩
  · exact Or.inl ⟨d.slotB, g, j, rfl, lt_of_lt_of_le hlt hwB_fp⟩
  · exact Or.inr ⟨p, g, j, by rw [hslotA]⟩

private lemma leftSup_width_le {i : Fin 5} (r : C9aLeftRow i)
    (idx : Fin (c9aLeftSupMarks r).length) :
    Sum.elim c9aSupPolWidth c9aModeWidth ((c9aLeftSupMarks r).get idx).2.1 ≤
      slotWidth ((c9aLeftSupMarks r).get idx).1 := by
  have hp := c9aLeftSupMarks_pol r _ (List.get_mem _ idx)
  cases hsrc : ((c9aLeftSupMarks r).get idx).2.1 with
  | inl g => rw [hsrc] at hp; exact hp.2
  | inr c => rw [hsrc] at hp; exact hp

/-- **Left Piece Disjointness (`BilateralSystem.left_pieces_disjoint`)**! -/
theorem c9a_left_pieces_disjoint {i : Fin 5} (r : C9aLeftRow i)
    (rem : PartialWord CopyCoord) (hrem : rem ∈ leftRowRemCode i r)
    (supPools : Fin (c9aLeftSupMarks r).length → Pool)
    (hsupW : ∀ idx, poolWidth (supPools idx) =
      Sum.elim c9aSupPolWidth c9aModeWidth ((c9aLeftSupMarks r).get idx).2.1)
    (supWords : ∀ idx : Fin (c9aLeftSupMarks r).length, Word5 (poolWidth (supPools idx)))
    (reqInsts : ∀ idx : Fin (c9aLeftReqCalls r).length, C9aReqInstr ((c9aLeftReqCalls r).get idx).2.1)
    (reqWords : ∀ idx : Fin (c9aLeftReqCalls r).length,
      JointWord (c9aReqParPools ((c9aLeftReqCalls r).get idx).2.1 (reqInsts idx)))
    (hreq : ∀ idx, reqWords idx ∈ c9aJointWords false ((c9aLeftReqCalls r).get idx).1
      ((c9aLeftReqCalls r).get idx).2.1 (reqInsts idx)) :
    let supEmbedded : List (PartialWord CopyCoord) :=
      List.ofFn fun idx : Fin (c9aLeftSupMarks r).length =>
        embedSlotPrefix false ((c9aLeftSupMarks r).get idx).1
          (by rw [hsupW idx]; exact leftSup_width_le r idx)
          (supWords idx)
    let reqEmbedded : List (PartialWord CopyCoord) :=
      List.ofFn fun idx : Fin (c9aLeftReqCalls r).length => (reqWords idx).loc
    (rem :: (supEmbedded ++ reqEmbedded)).Pairwise SupportDisjoint := by
  intro supEmbedded reqEmbedded
  have hv := leftRowValidSpec_of i r
  have hnd_all := nodupNat_sound hv.hnd_left
  have hrem_sup := (leftRowRemCode_props i r).2.2.1 rem hrem
  set re := leftRowEntryOf i r
  have hsup_slot : ∀ idx : Fin (c9aLeftSupMarks r).length,
      let sl := ((c9aLeftSupMarks r).get idx).1
      ∀ c, ((embedSlotPrefix false sl
        (by rw [hsupW idx]; exact leftSup_width_le r idx)
        (supWords idx)) c).isSome = true →
        ∃ g j, c = .slot false sl g j ∧ g.val < stateFreePrefix (slotStateOf3 re.s0 re.s1 re.s2 sl) := by
    intro idx sl c hc
    cases c with
    | reqPriv _ _ _ _ _ => simp [embedSlotPrefix] at hc
    | closedPriv _ _ _ _ => simp [embedSlotPrefix] at hc
    | slot b s g j =>
      unfold embedSlotPrefix at hc
      split_ifs at hc with hcond
      · rcases hcond with ⟨rfl, rfl, hglt⟩
        refine ⟨g, j, rfl, ?_⟩
        have hlt_raw : idx.val < re.leftSup.length := by simpa [c9aLeftSupMarks] using idx.isLt
        have hchk := hv.hsup_all _ (List.getElem_mem hlt_raw)
        rcases hraw : re.leftSup[idx.val]'hlt_raw with ⟨s0, h0, a0⟩
        rw [hraw] at hchk
        obtain ⟨hs, _, hcase⟩ := checkSupTag_elim hchk
        have hget_sup : (c9aLeftSupMarks r).get idx = toSupTag (s0, h0, a0) := by
          rw [List.get_eq_getElem]; simp only [c9aLeftSupMarks, List.getElem_map]; exact congrArg toSupTag hraw
        have hseq : sl = ⟨s0, hs⟩ := by
          dsimp only [sl]; rw [hget_sup]; ext; dsimp only [toSupTag]; exact Nat.mod_eq_of_lt hs
        rw [hsupW idx] at hglt
        rcases hcase with ⟨hh, _, _, hfp, _⟩ | ⟨hc_rng, _, hfp, _⟩
        · have h192 : h0 < 192 := by unfold numPolicies at hh; omega
          have hsrc_eq : ((c9aLeftSupMarks r).get idx).2.1 = .inl ⟨h0, h192⟩ := by
            rw [hget_sup]; simp [toSupTag, toSupSrc, h192]
          rw [hsrc_eq] at hglt; dsimp only [Sum.elim] at hglt
          exact lt_of_lt_of_le hglt (by rw [hseq]; exact hfp)
        · have hnot192 : ¬ (h0 < 192) := by omega
          have hmod : (h0 - 192) % numModeClasses = h0 - 192 := Nat.mod_eq_of_lt (by omega)
          have hsrc_eq : ((c9aLeftSupMarks r).get idx).2.1 = .inr ⟨h0 - 192, by omega⟩ := by
            rw [hget_sup]; simp only [toSupTag, toSupSrc, hnot192, ↓reduceDIte]
            apply congrArg Sum.inr; exact Fin.ext hmod
          rw [hsrc_eq] at hglt; dsimp only [Sum.elim] at hglt
          exact lt_of_lt_of_le hglt (by rw [hseq]; exact hfp)
      · simp at hc
  have hreq_slot : ∀ idx : Fin (c9aLeftReqCalls r).length,
      let sl := ((c9aLeftReqCalls r).get idx).1
      ∀ c, ((reqWords idx).loc c).isSome = true →
        (∃ g j, c = .slot false sl g j ∧ g.val < stateFreePrefix (slotStateOf3 re.s0 re.s1 re.s2 sl)) ∨
        (∃ p g j, c = .reqPriv false sl p g j) := by
    intro idx sl c hc
    have hlt_raw : idx.val < re.leftReq.length := by simpa [c9aLeftReqCalls] using idx.isLt
    have hchk := hv.hlreq_all _ (List.getElem_mem hlt_raw)
    have hget_eq : (c9aLeftReqCalls r).get idx = toReqCall (re.leftReq[idx.val]'hlt_raw) := by
      rw [List.get_eq_getElem]; simp only [c9aLeftReqCalls, List.getElem_map]; rfl
    exact ordReq_support_of_eq hget_eq hchk (reqInsts idx) (reqWords idx) (hreq idx) hc
  have hslot_ne_disj : ∀ (w1 w2 : PartialWord CopyCoord) (s1 s2 : Slot), s1 ≠ s2 →
      (∀ c, (w1 c).isSome = true → (∃ g j, c = .slot false s1 g j) ∨ (∃ p g j, c = .reqPriv false s1 p g j)) →
      (∀ c, (w2 c).isSome = true → (∃ g j, c = .slot false s2 g j) ∨ (∃ p g j, c = .reqPriv false s2 p g j)) →
      SupportDisjoint w1 w2 := by
    intro w1 w2 s1 s2 hne h1 h2 c
    cases hc1 : w1 c with
    | none => exact Or.inl rfl
    | some _ => cases hc2 : w2 c with
      | none => exact Or.inr rfl
      | some _ =>
        exfalso
        rcases h1 c (by simp [hc1]) with ⟨g1, j1, rfl⟩ | ⟨p1, g1, j1, rfl⟩
        · rcases h2 (.slot false s1 g1 j1) (by simp [hc2]) with ⟨_, _, heq⟩ | ⟨_, _, _, heq⟩
          · cases heq; exact hne rfl
          · cases heq
        · rcases h2 (.reqPriv false s1 p1 g1 j1) (by simp [hc2]) with ⟨_, _, heq⟩ | ⟨_, _, _, heq⟩
          · cases heq
          · cases heq; exact hne rfl
  have hslot_of_sup_lt : ∀ t ∈ re.leftSup, t.1 < 3 := by
    rintro ⟨s, h, a⟩ ht; exact (checkSupTag_elim (hv.hsup_all _ ht)).1
  have hslot_of_req_lt : ∀ t ∈ re.leftReq, t.1 < 3 := by
    rintro ⟨s, h, c⟩ ht; exact (checkOrdReqTag_elim (hv.hlreq_all _ ht)).1
  have hnd_slots : ((c9aLeftSupMarks r).map Prod.fst ++ (c9aLeftReqCalls r).map Prod.fst).Nodup := by
    have heq : (((c9aLeftSupMarks r).map Prod.fst ++ (c9aLeftReqCalls r).map Prod.fst).map Fin.val) =
        re.leftSup.map Prod.fst ++ re.leftReq.map Prod.fst := by
      rw [List.map_append]; congr 1
      · unfold c9aLeftSupMarks; rw [List.map_map, List.map_map]; apply List.map_congr_left
        intro t ht; simp [toSupTag, Nat.mod_eq_of_lt (hslot_of_sup_lt t ht)]
      · unfold c9aLeftReqCalls; rw [List.map_map, List.map_map]; apply List.map_congr_left
        intro t ht; simp [toReqCall, Nat.mod_eq_of_lt (hslot_of_req_lt t ht)]
    exact List.Nodup.of_map Fin.val (by rwa [heq])
  refine List.Pairwise.cons ?_ ?_
  · intro w hw c
    cases hcr : rem c with
    | none => exact Or.inl rfl
    | some _ => cases hcw : w c with
      | none => exact Or.inr rfl
      | some _ =>
        exfalso
        have hcr' : (rem c).isSome = true := by simp [hcr]
        have hcw' : (w c).isSome = true := by simp [hcw]
        rw [List.mem_append] at hw
        rcases hw with hws | hwr
        · rw [List.mem_ofFn] at hws; rcases hws with ⟨idx, rfl⟩
          rcases hsup_slot idx c hcw' with ⟨g, j, rfl, hlt⟩
          rcases hrem_sup (.slot false ((c9aLeftSupMarks r).get idx).1 g j) hcr' with ⟨s, g', j', heq, hge⟩ | ⟨_, _, _, heq⟩
          · cases heq; omega
          · cases heq
        · rw [List.mem_ofFn] at hwr; rcases hwr with ⟨idx, rfl⟩
          rcases hreq_slot idx c hcw' with ⟨g, j, rfl, hlt⟩ | ⟨p, g, j, rfl⟩
          · rcases hrem_sup (.slot false ((c9aLeftReqCalls r).get idx).1 g j) hcr' with ⟨s, g', j', heq, hge⟩ | ⟨_, _, _, heq⟩
            · cases heq; omega
            · cases heq
          · rcases hrem_sup (.reqPriv false ((c9aLeftReqCalls r).get idx).1 p g j) hcr' with ⟨_, _, _, heq, _⟩ | ⟨_, _, _, heq⟩ <;> cases heq
  · rw [List.nodup_append] at hnd_slots
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · unfold supEmbedded; rw [List.ofFn_eq_map, List.pairwise_map]
      refine (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange _)).imp fun {idx1 idx2} hne => ?_
      have hsne : ((c9aLeftSupMarks r).get idx1).1 ≠ ((c9aLeftSupMarks r).get idx2).1 := by
        intro heq; apply hne
        have hcast := (List.Nodup.get_inj_iff hnd_slots.1).mp
          (by simpa [List.get_eq_getElem] using heq : ((c9aLeftSupMarks r).map Prod.fst).get (idx1.cast (by simp)) =
            ((c9aLeftSupMarks r).map Prod.fst).get (idx2.cast (by simp)))
        exact Fin.ext (by simpa using congrArg Fin.val hcast)
      exact hslot_ne_disj _ _ _ _ hsne
        (fun c hc => Or.inl (let ⟨g, j, h, _⟩ := hsup_slot idx1 c hc; ⟨g, j, h⟩))
        (fun c hc => Or.inl (let ⟨g, j, h, _⟩ := hsup_slot idx2 c hc; ⟨g, j, h⟩))
    · unfold reqEmbedded; rw [List.ofFn_eq_map, List.pairwise_map]
      refine (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange _)).imp fun {idx1 idx2} hne => ?_
      have hsne : ((c9aLeftReqCalls r).get idx1).1 ≠ ((c9aLeftReqCalls r).get idx2).1 := by
        intro heq; apply hne
        have hcast := (List.Nodup.get_inj_iff hnd_slots.2.1).mp
          (by simpa [List.get_eq_getElem] using heq : ((c9aLeftReqCalls r).map Prod.fst).get (idx1.cast (by simp)) =
            ((c9aLeftReqCalls r).map Prod.fst).get (idx2.cast (by simp)))
        exact Fin.ext (by simpa using congrArg Fin.val hcast)
      exact hslot_ne_disj _ _ _ _ hsne
        (fun c hc => by rcases hreq_slot idx1 c hc with ⟨g, j, h, _⟩ | h; exact Or.inl ⟨g, j, h⟩; exact Or.inr h)
        (fun c hc => by rcases hreq_slot idx2 c hc with ⟨g, j, h, _⟩ | h; exact Or.inl ⟨g, j, h⟩; exact Or.inr h)
    · intro w1 hw1 w2 hw2
      rw [List.mem_ofFn] at hw1 hw2
      rcases hw1 with ⟨idx1, rfl⟩; rcases hw2 with ⟨idx2, rfl⟩
      have hsne : ((c9aLeftSupMarks r).get idx1).1 ≠ ((c9aLeftReqCalls r).get idx2).1 :=
        hnd_slots.2.2 _ (List.mem_map.mpr ⟨_, List.get_mem _ idx1, rfl⟩)
          _ (List.mem_map.mpr ⟨_, List.get_mem _ idx2, rfl⟩)
      exact hslot_ne_disj _ _ _ _ hsne
        (fun c hc => Or.inl (let ⟨g, j, h, _⟩ := hsup_slot idx1 c hc; ⟨g, j, h⟩))
        (fun c hc => by rcases hreq_slot idx2 c hc with ⟨g, j, h, _⟩ | h; exact Or.inl ⟨g, j, h⟩; exact Or.inr h)

/-- **Right Piece Disjointness (`BilateralSystem.right_pieces_disjoint`)**! -/
theorem c9a_right_pieces_disjoint {j : Fin 5} (r : C9aRightRow j)
    (rem : PartialWord CopyCoord) (hrem : rem ∈ rightRowRemCode j r)
    (reqInsts : ∀ idx : Fin (c9aRightReqCalls r).length, C9aReqInstr ((c9aRightReqCalls r).get idx).2.1)
    (reqWords : ∀ idx : Fin (c9aRightReqCalls r).length,
      JointWord (c9aReqParPools ((c9aRightReqCalls r).get idx).2.1 (reqInsts idx)))
    (hreq : ∀ idx, reqWords idx ∈ c9aJointWords true ((c9aRightReqCalls r).get idx).1
      ((c9aRightReqCalls r).get idx).2.1 (reqInsts idx)) :
    let reqEmbedded : List (PartialWord CopyCoord) :=
      List.ofFn fun idx : Fin (c9aRightReqCalls r).length => (reqWords idx).loc
    (rem :: reqEmbedded).Pairwise SupportDisjoint := by
  intro reqEmbedded
  have hv := rightRowValidSpec_of j r
  have hr_ok := hv.hrreq_ok
  have hrem_sup := (rightRowRemCode_props j r).2.2.1 rem hrem
  have hnd_slots := c9aRightReqCalls_nodup_slot r
  set re := rightRowEntryOf j r
  cases hrr : re.rightReq with
  | nil =>
    have hlen0 : (c9aRightReqCalls r).length = 0 := by simp [c9aRightReqCalls, re, hrr]
    have hempty : reqEmbedded = [] := by
      unfold reqEmbedded; apply List.eq_nil_of_length_eq_zero; simp [hlen0]
    rw [hempty]; exact List.pairwise_singleton _ _
  | cons t1 rest =>
    cases rest with
    | nil =>
      have hlen1 : (c9aRightReqCalls r).length = 1 := by simp [c9aRightReqCalls, re, hrr]
      let idx0 : Fin (c9aRightReqCalls r).length := ⟨0, by omega⟩
      have hreq1 : reqEmbedded = [(reqWords idx0).loc] := by
        unfold reqEmbedded; apply List.ext_getElem
        · simp [hlen1]
        · intro k h1 h2; have hk0 : k = 0 := by simp at h2; omega
          subst hk0; simp [idx0]
      rw [hreq1]
      refine List.Pairwise.cons ?_ (List.pairwise_singleton _ _)
      intro w hw c; simp only [List.mem_singleton] at hw; subst hw
      cases hcr : rem c with
      | none => exact Or.inl rfl
      | some _ => cases hcw : (reqWords idx0).loc c with
        | none => exact Or.inr rfl
        | some _ =>
          exfalso
          have hcr' : (rem c).isSome = true := by simp [hcr]
          have hcw' : ((reqWords idx0).loc c).isSome = true := by simp [hcw]
          have hget0 : (c9aRightReqCalls r).get idx0 = toReqCall t1 := by
            simp [c9aRightReqCalls, re, hrr, idx0]
          rw [hrr] at hr_ok
          by_cases hge : t1.2.1 ≥ numPolicies
          · simp only [hge, ↓reduceIte] at hr_ok
            rcases cplReq_support_of_eq hget0 hr_ok (reqInsts idx0) (reqWords idx0) (hreq idx0) hcw' with
              ⟨s, g, j', rfl, hlt⟩ | ⟨p, g, j', rfl⟩
            · rcases hrem_sup (.slot true s g j') hcr' with ⟨s', _, _, heq, hge'⟩ | ⟨_, _, _, heq⟩
              · cases heq; omega
              · cases heq
            · rcases hrem_sup (.reqPriv true ((c9aRightReqCalls r).get idx0).1 p g j') hcr' with
                ⟨_, _, _, heq, _⟩ | ⟨_, _, _, heq⟩ <;> cases heq
          · simp only [hge, ↓reduceIte] at hr_ok
            rcases ordReq_support_of_eq hget0 hr_ok (reqInsts idx0) (reqWords idx0) (hreq idx0) hcw' with
              ⟨g, j', rfl, hlt⟩ | ⟨p, g, j', rfl⟩
            · rcases hrem_sup (.slot true ((c9aRightReqCalls r).get idx0).1 g j') hcr' with ⟨s', _, _, heq, hge'⟩ | ⟨_, _, _, heq⟩
              · cases heq; omega
              · cases heq
            · rcases hrem_sup (.reqPriv true ((c9aRightReqCalls r).get idx0).1 p g j') hcr' with
                ⟨_, _, _, heq, _⟩ | ⟨_, _, _, heq⟩ <;> cases heq
    | cons t2 rest2 =>
      rw [hrr] at hr_ok
      have hreq_slot : ∀ idx : Fin (c9aRightReqCalls r).length,
          let sl := ((c9aRightReqCalls r).get idx).1
          ∀ c, ((reqWords idx).loc c).isSome = true →
            (∃ g j', c = .slot true sl g j' ∧ g.val < stateFreePrefix (slotStateOf3 re.s0 re.s1 re.s2 sl)) ∨
            (∃ p g j', c = .reqPriv true sl p g j') := by
        intro idx sl c hc
        have hlt_raw : idx.val < re.rightReq.length := by simpa [c9aRightReqCalls] using idx.isLt
        have hmem_raw : re.rightReq[idx.val]'hlt_raw ∈ t1 :: t2 :: rest2 := by
          rw [← hrr]; exact List.getElem_mem hlt_raw
        have hchk := List.all_eq_true.mp hr_ok _ hmem_raw
        have hget_eq : (c9aRightReqCalls r).get idx = toReqCall (re.rightReq[idx.val]'hlt_raw) := by
          rw [List.get_eq_getElem]; simp only [c9aRightReqCalls, List.getElem_map]; rfl
        exact ordReq_support_of_eq hget_eq hchk (reqInsts idx) (reqWords idx) (hreq idx) hc
      refine List.Pairwise.cons ?_ ?_
      · intro w hw c
        cases hcr : rem c with
        | none => exact Or.inl rfl
        | some _ => cases hcw : w c with
          | none => exact Or.inr rfl
          | some _ =>
            exfalso
            have hcr' : (rem c).isSome = true := by simp [hcr]
            have hcw' : (w c).isSome = true := by simp [hcw]
            rw [List.mem_ofFn] at hw; rcases hw with ⟨idx, rfl⟩
            rcases hreq_slot idx c hcw' with ⟨g, j', rfl, hlt⟩ | ⟨p, g, j', rfl⟩
            · rcases hrem_sup (.slot true ((c9aRightReqCalls r).get idx).1 g j') hcr' with ⟨s, _, _, heq, hge⟩ | ⟨_, _, _, heq⟩
              · cases heq; omega
              · cases heq
            · rcases hrem_sup (.reqPriv true ((c9aRightReqCalls r).get idx).1 p g j') hcr' with
                ⟨_, _, _, heq, _⟩ | ⟨_, _, _, heq⟩ <;> cases heq
      · unfold reqEmbedded; rw [List.ofFn_eq_map, List.pairwise_map]
        refine (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange _)).imp fun {idx1 idx2} hne c => ?_
        have hsne : ((c9aRightReqCalls r).get idx1).1 ≠ ((c9aRightReqCalls r).get idx2).1 := by
          intro heq; apply hne
          have hcast := (List.Nodup.get_inj_iff hnd_slots).mp
            (by simpa [List.get_eq_getElem] using heq : ((c9aRightReqCalls r).map Prod.fst).get (idx1.cast (by simp)) =
              ((c9aRightReqCalls r).map Prod.fst).get (idx2.cast (by simp)))
          exact Fin.ext (by simpa using congrArg Fin.val hcast)
        cases hc1 : (reqWords idx1).loc c with
        | none => exact Or.inl rfl
        | some _ => cases hc2 : (reqWords idx2).loc c with
          | none => exact Or.inr rfl
          | some _ =>
            exfalso
            rcases hreq_slot idx1 c (by simp [hc1]) with ⟨g1, j1, rfl, _⟩ | ⟨p1, g1, j1, rfl⟩
            · rcases hreq_slot idx2 (.slot true ((c9aRightReqCalls r).get idx1).1 g1 j1) (by rw [hc2]; rfl) with
                ⟨_, _, heq, _⟩ | ⟨_, _, _, heq⟩
              · injection heq with _ hs_eq; exact hsne hs_eq
              · cases heq
            · rcases hreq_slot idx2 (.reqPriv true ((c9aRightReqCalls r).get idx1).1 p1 g1 j1) (by rw [hc2]; rfl) with
                ⟨_, _, heq, _⟩ | ⟨_, _, _, heq⟩
              · cases heq
              · injection heq with _ hs_eq; exact hsne hs_eq

/-! ## 4. Separate Left & Right 3-Level State-Trie Comparison -/

def hasReqWitnessB (r1 r2 : List (ℕ × ℕ × ℕ)) : Bool :=
  r1.any fun (s1, g1, c1) => r2.any fun (s2, g2, c2) => s1 == s2 && g1 == g2 && c1 != c2

def hasSupWitnessB : List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ) → Bool
  | [], _ => false
  | _, [] => false
  | (s1, g1, a1) :: t1, (s2, g2, a2) :: t2 =>
    if s1 == s2 && g1 == g2 then
      if a1 != a2 then true else hasSupWitnessB t1 t2
    else false

lemma hasReqWitnessB_sound {r1 r2 : List (ℕ × ℕ × ℕ)}
    (h1 : ∀ t ∈ r1, t.1 < 3 ∧ t.2.1 < 192 ∧ t.2.2 < 3)
    (h2 : ∀ t ∈ r2, t.1 < 3 ∧ t.2.1 < 192 ∧ t.2.2 < 3)
    (hw : hasReqWitnessB r1 r2 = true) :
    HasRequestWitness (r1.map toReqCall) (r2.map toReqCall) := by
  unfold hasReqWitnessB at hw
  rw [List.any_eq_true] at hw; rcases hw with ⟨⟨s1, g1, c1⟩, hm1, hw2⟩
  rw [List.any_eq_true] at hw2; rcases hw2 with ⟨⟨s2, g2, c2⟩, hm2, hcond⟩
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
  rcases hcond with ⟨⟨rfl, rfl⟩, hcne⟩
  have hb1 := h1 (s1, g1, c1) hm1; have hb2 := h2 (s1, g1, c2) hm2
  refine ⟨⟨s1 % 3, Nat.mod_lt _ (by omega)⟩, ⟨g1 % 192, Nat.mod_lt _ (by omega)⟩,
    ⟨c1 % 3, Nat.mod_lt _ (by omega)⟩, ⟨c2 % 3, Nat.mod_lt _ (by omega)⟩,
    List.mem_map.mpr ⟨(s1, g1, c1), hm1, rfl⟩,
    List.mem_map.mpr ⟨(s1, g1, c2), hm2, rfl⟩, ?_⟩
  intro heq; apply hcne
  have := congrArg Fin.val heq
  dsimp at this; rw [Nat.mod_eq_of_lt hb1.2.2, Nat.mod_eq_of_lt hb2.2.2] at this; exact this

lemma hasSupWitnessB_sound :
    ∀ (l1 l2 : List (ℕ × ℕ × ℕ)),
      (∀ t ∈ l1, t.1 < 3 ∧ t.2.2 < 2) →
      (∀ t ∈ l2, t.1 < 3 ∧ t.2.2 < 2) →
      hasSupWitnessB l1 l2 = true →
      HasSupplyWitness (l1.map toSupTag) (l2.map toSupTag)
  | [], _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | (s1, g1, a1) :: t1, (s2, g2, a2) :: t2, hb1, hb2, h => by
    unfold hasSupWitnessB at h
    by_cases hsg : (s1 == s2 && g1 == g2) = true
    · simp only [hsg, ↓reduceIte] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at hsg
      rcases hsg with ⟨rfl, rfl⟩
      by_cases hane : (a1 != a2) = true
      · have hne : a1 ≠ a2 := bne_iff_ne.mp hane
        have h1 := hb1 (s1, g1, a1) List.mem_cons_self
        have h2 := hb2 (s1, g1, a2) List.mem_cons_self
        dsimp only at h1 h2
        refine ⟨0, ⟨s1 % 3, Nat.mod_lt _ (by omega)⟩, toSupSrc g1,
          (a1 == 1), (a2 == 1), fun k hk => by omega, rfl, rfl, ?_⟩
        intro heq
        have ha1 : a1 < 2 := h1.2; have ha2 : a2 < 2 := h2.2
        have : a1 = a2 := by interval_cases a1 <;> interval_cases a2 <;> simp_all
        exact hne this
      · have hanef : (a1 != a2) = false := Bool.eq_false_iff.mpr hane
        simp only [hanef, Bool.false_eq_true, ↓reduceIte] at h
        have haeq : a1 = a2 := by by_contra hne; exact hane (bne_iff_ne.mpr hne)
        subst haeq
        rcases hasSupWitnessB_sound t1 t2 (fun x hx => hb1 x (List.mem_cons_of_mem _ hx))
            (fun x hx => hb2 x (List.mem_cons_of_mem _ hx)) h with
          ⟨idx, s, g, b1, b2, hpre, ht1, ht2, hbne⟩
        refine ⟨idx + 1, s, g, b1, b2, ?_, ht1, ht2, hbne⟩
        intro k hk; cases k with | zero => rfl | succ m => exact hpre m (by omega)
    · have hsgf : (s1 == s2 && g1 == g2) = false := Bool.eq_false_iff.mpr hsg
      simp only [hsgf, Bool.false_eq_true, ↓reduceIte] at h

lemma not_modeCompatible_of_modeIncompatB {m1 m2 : ℕ}
    (hm1 : m1 ≤ 2 * numModeClasses) (hm2 : m2 ≤ 2 * numModeClasses)
    (hin : modeIncompatB m1 m2 = true) :
    ¬ modeCompatible (toModeCond m1) (toModeCond m2) := by
  unfold modeIncompatB at hin
  cases hb1 : Nat.beq m1 0 <;> rw [hb1] at hin
  · cases hb2 : Nat.beq m2 0 <;> rw [hb2] at hin
    · have hm1ne : m1 ≠ 0 := fun e => by subst e; cases hb1
      have hm2ne : m2 ≠ 0 := fun e => by subst e; cases hb2
      change (match Nat.beq ((m1 - 1) / 2) ((m2 - 1) / 2) with
        | false => false
        | true => match Nat.beq ((m1 - 1) % 2) ((m2 - 1) % 2) with | true => false | false => true) = true at hin
      have hdiv : (m1 - 1) / 2 = (m2 - 1) / 2 := by
        cases hd : Nat.beq ((m1 - 1) / 2) ((m2 - 1) / 2)
        · rw [hd] at hin; cases hin
        · exact Nat.beq_eq.mp hd
      have hmod_ne : (m1 - 1) % 2 ≠ (m2 - 1) % 2 := by
        cases hd : Nat.beq ((m1 - 1) / 2) ((m2 - 1) / 2)
        · rw [hd] at hin; cases hin
        · rw [hd] at hin
          cases hm : Nat.beq ((m1 - 1) % 2) ((m2 - 1) % 2)
          · intro e; rw [e] at hm; simp at hm
          · rw [hm] at hin; cases hin
      intro hcompat; apply hcompat
      let c : C9aModeClass := ⟨((m1 - 1) / 2) % numModeClasses, Nat.mod_lt _ (by unfold numModeClasses; omega)⟩
      refine ⟨c, ?_⟩
      have hm1f : (m1 == 0) = false := beq_false_of_ne hm1ne
      have hm2f : (m2 == 0) = false := beq_false_of_ne hm2ne
      unfold toModeCond
      simp only [hm1f, hm2f, Bool.false_eq_true, ↓reduceIte]
      have h1 : (m1 - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
      have h2 : (m2 - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
      interval_cases hr1 : (m1 - 1) % 2 <;> interval_cases hr2 : (m2 - 1) % 2
      · omega
      · left; simp [c, hdiv]
      · right; simp [c, hdiv]
      · omega
    · cases hin
  · cases hin

private lemma listTripleEqB_eq : ∀ {l1 l2 : List (ℕ × ℕ × ℕ)}, listTripleEqB l1 l2 = true → l1 = l2
  | [], [], _ => rfl
  | (a1, b1, c1) :: xs, (a2, b2, c2) :: ys, h => by
    unfold listTripleEqB at h
    cases ha : Nat.beq a1 a2 <;> rw [ha] at h
    · cases h
    · cases hb : Nat.beq b1 b2 <;> rw [hb] at h
      · cases h
      · cases hc : Nat.beq c1 c2 <;> rw [hc] at h
        · cases h
        · rw [Nat.beq_eq.mp ha, Nat.beq_eq.mp hb, Nat.beq_eq.mp hc, listTripleEqB_eq h]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

private lemma listTripleEqBR_eq : ∀ {l1 l2 : List (ℕ × ℕ × ℕ)}, listTripleEqBR l1 l2 = true → l1 = l2
  | [], [], _ => rfl
  | (a1, b1, c1) :: xs, (a2, b2, c2) :: ys, h => by
    unfold listTripleEqBR at h
    cases ha : Nat.beq a1 a2 <;> rw [ha] at h
    · cases h
    · cases hb : Nat.beq b1 b2 <;> rw [hb] at h
      · cases h
      · cases hc : Nat.beq c1 c2 <;> rw [hc] at h
        · cases h
        · rw [Nat.beq_eq.mp ha, Nat.beq_eq.mp hb, Nat.beq_eq.mp hc, listTripleEqBR_eq h]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

private lemma leftRowEntryEqB_eq {a b : LeftRowEntry} (h : leftRowEntryEqB a b = true) : a = b := by
  rcases a with ⟨rid1, s01, s11, s21, mk1, ls1, lr1⟩
  rcases b with ⟨rid2, s02, s12, s22, mk2, ls2, lr2⟩
  unfold leftRowEntryEqB at h
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hls⟩, hlr⟩
  rw [listTripleEqB_eq hls, listTripleEqB_eq hlr]

private lemma rightRowEntryEqB_eq {a b : RightRowEntry} (h : rightRowEntryEqB a b = true) : a = b := by
  rcases a with ⟨rid1, s01, s11, s21, rr1⟩
  rcases b with ⟨rid2, s02, s12, s22, rr2⟩
  unfold rightRowEntryEqB at h
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hrr⟩
  rw [listTripleEqBR_eq hrr]

-- Left trie membership soundness
private lemma listHasS2L_sound {s2 : ℕ} {r : LeftRowEntry} :
    ∀ {m2 : List (ℕ × LeftRowEntry)}, listHasS2L s2 r m2 = true → (s2, r) ∈ m2
  | [], h => by cases h
  | (k, r') :: rest, h => by
    unfold listHasS2L at h
    cases hk : Nat.beq k s2 <;> rw [hk] at h
    · exact List.mem_cons_of_mem _ (listHasS2L_sound h)
    · cases hr : leftRowEntryEqB r' r <;> rw [hr] at h
      · exact List.mem_cons_of_mem _ (listHasS2L_sound h)
      · rw [Nat.beq_eq.mp hk, leftRowEntryEqB_eq hr]; exact List.mem_cons_self

private lemma listHasS1L_sound {s1 s2 : ℕ} {r : LeftRowEntry} :
    ∀ {m1 : List (ℕ × List (ℕ × LeftRowEntry))}, listHasS1L s1 s2 r m1 = true →
      ∃ m2, (s1, m2) ∈ m1 ∧ (s2, r) ∈ m2
  | [], h => by cases h
  | (k, m2) :: rest, h => by
    unfold listHasS1L at h
    cases hk : Nat.beq k s1 <;> rw [hk] at h
    · rcases listHasS1L_sound h with ⟨m2', hm2', h2⟩
      exact ⟨m2', List.mem_cons_of_mem _ hm2', h2⟩
    · rw [Nat.beq_eq.mp hk]; exact ⟨m2, List.mem_cons_self, listHasS2L_sound h⟩

private lemma trieHasLeftRowGo_sound {s0 s1 s2 : ℕ} {r : LeftRowEntry} :
    ∀ {t : LeftBlockTrie}, trieHasLeftRowGo s0 s1 s2 r t = true →
      ∃ m1 m2, (s0, m1) ∈ t ∧ (s1, m2) ∈ m1 ∧ (s2, r) ∈ m2
  | [], h => by cases h
  | (k, m1) :: rest, h => by
    unfold trieHasLeftRowGo at h
    cases hk : Nat.beq k s0 <;> rw [hk] at h
    · rcases trieHasLeftRowGo_sound h with ⟨m1', m2', h0, h1, h2⟩
      exact ⟨m1', m2', List.mem_cons_of_mem _ h0, h1, h2⟩
    · rw [Nat.beq_eq.mp hk]; rcases listHasS1L_sound h with ⟨m2, h1, h2⟩
      exact ⟨m1, m2, List.mem_cons_self, h1, h2⟩

private lemma checkLeftBlockRowsInTrie_sound {t : LeftBlockTrie} :
    ∀ {rows : List LeftRowEntry}, checkLeftBlockRowsInTrie t rows = true →
      ∀ r ∈ rows, ∃ m1 m2, (r.s0, m1) ∈ t ∧ (r.s1, m2) ∈ m1 ∧ (r.s2, r) ∈ m2
  | [], _, _, hr => by cases hr
  | x :: xs, h, r, hr => by
    unfold checkLeftBlockRowsInTrie at h
    cases hx : trieHasLeftRowGo x.s0 x.s1 x.s2 x t <;> rw [hx] at h
    · cases h
    · cases hr with
      | head => exact trieHasLeftRowGo_sound hx
      | tail _ htl => exact checkLeftBlockRowsInTrie_sound h r htl

lemma mem_leftBlockTrieAt (b : Fin 5) (r : C9aLeftRow b) :
    ∃ m1 m2, ((leftRowEntryOf b r).s0, m1) ∈ leftBlockTrieAt b.val ∧
      ((leftRowEntryOf b r).s1, m2) ∈ m1 ∧ ((leftRowEntryOf b r).s2, leftRowEntryOf b r) ∈ m2 := by
  have hmem : leftRowEntryOf b r ∈ (allLeftBlockRows[b.val]!).toList := by
    rw [Array.mem_toList_iff]; exact Array.getElem_mem _
  fin_cases b
  · exact checkLeftBlockRowsInTrie_sound leftRows_in_trie_0 _ hmem
  · exact checkLeftBlockRowsInTrie_sound leftRows_in_trie_1 _ hmem
  · exact checkLeftBlockRowsInTrie_sound leftRows_in_trie_2 _ hmem
  · exact checkLeftBlockRowsInTrie_sound leftRows_in_trie_3 _ hmem
  · exact checkLeftBlockRowsInTrie_sound leftRows_in_trie_4 _ hmem

-- Right trie membership soundness
private lemma listHasS2R_sound {s2 : ℕ} {r : RightRowEntry} :
    ∀ {m2 : List (ℕ × RightRowEntry)}, listHasS2R s2 r m2 = true → (s2, r) ∈ m2
  | [], h => by cases h
  | (k, r') :: rest, h => by
    unfold listHasS2R at h
    cases hk : Nat.beq k s2 <;> rw [hk] at h
    · exact List.mem_cons_of_mem _ (listHasS2R_sound h)
    · cases hr : rightRowEntryEqB r' r <;> rw [hr] at h
      · exact List.mem_cons_of_mem _ (listHasS2R_sound h)
      · rw [Nat.beq_eq.mp hk, rightRowEntryEqB_eq hr]; exact List.mem_cons_self

private lemma listHasS1R_sound {s1 s2 : ℕ} {r : RightRowEntry} :
    ∀ {m1 : List (ℕ × List (ℕ × RightRowEntry))}, listHasS1R s1 s2 r m1 = true →
      ∃ m2, (s1, m2) ∈ m1 ∧ (s2, r) ∈ m2
  | [], h => by cases h
  | (k, m2) :: rest, h => by
    unfold listHasS1R at h
    cases hk : Nat.beq k s1 <;> rw [hk] at h
    · rcases listHasS1R_sound h with ⟨m2', hm2', h2⟩
      exact ⟨m2', List.mem_cons_of_mem _ hm2', h2⟩
    · rw [Nat.beq_eq.mp hk]; exact ⟨m2, List.mem_cons_self, listHasS2R_sound h⟩

private lemma trieHasRightRowGo_sound {s0 s1 s2 : ℕ} {r : RightRowEntry} :
    ∀ {t : RightBlockTrie}, trieHasRightRowGo s0 s1 s2 r t = true →
      ∃ m1 m2, (s0, m1) ∈ t ∧ (s1, m2) ∈ m1 ∧ (s2, r) ∈ m2
  | [], h => by cases h
  | (k, m1) :: rest, h => by
    unfold trieHasRightRowGo at h
    cases hk : Nat.beq k s0 <;> rw [hk] at h
    · rcases trieHasRightRowGo_sound h with ⟨m1', m2', h0, h1, h2⟩
      exact ⟨m1', m2', List.mem_cons_of_mem _ h0, h1, h2⟩
    · rw [Nat.beq_eq.mp hk]; rcases listHasS1R_sound h with ⟨m2, h1, h2⟩
      exact ⟨m1, m2, List.mem_cons_self, h1, h2⟩

private lemma checkRightBlockRowsInTrie_sound {t : RightBlockTrie} :
    ∀ {rows : List RightRowEntry}, checkRightBlockRowsInTrie t rows = true →
      ∀ r ∈ rows, ∃ m1 m2, (r.s0, m1) ∈ t ∧ (r.s1, m2) ∈ m1 ∧ (r.s2, r) ∈ m2
  | [], _, _, hr => by cases hr
  | x :: xs, h, r, hr => by
    unfold checkRightBlockRowsInTrie at h
    cases hx : trieHasRightRowGo x.s0 x.s1 x.s2 x t <;> rw [hx] at h
    · cases h
    · cases hr with
      | head => exact trieHasRightRowGo_sound hx
      | tail _ htl => exact checkRightBlockRowsInTrie_sound h r htl

lemma mem_rightBlockTrieAt (b : Fin 5) (r : C9aRightRow b) :
    ∃ m1 m2, ((rightRowEntryOf b r).s0, m1) ∈ rightBlockTrieAt b.val ∧
      ((rightRowEntryOf b r).s1, m2) ∈ m1 ∧ ((rightRowEntryOf b r).s2, rightRowEntryOf b r) ∈ m2 := by
  have hmem : rightRowEntryOf b r ∈ (allRightBlockRows[b.val]!).toList := by
    rw [Array.mem_toList_iff]; exact Array.getElem_mem _
  fin_cases b
  · exact checkRightBlockRowsInTrie_sound rightRows_in_trie_0 _ hmem
  · exact checkRightBlockRowsInTrie_sound rightRows_in_trie_1 _ hmem
  · exact checkRightBlockRowsInTrie_sound rightRows_in_trie_2 _ hmem
  · exact checkRightBlockRowsInTrie_sound rightRows_in_trie_3 _ hmem
  · exact checkRightBlockRowsInTrie_sound rightRows_in_trie_4 _ hmem

private lemma hasReqB2_implies {s1 g1 c1 : ℕ} :
    ∀ {r2 : List (ℕ × ℕ × ℕ)}, hasReqB2 s1 g1 c1 r2 = true →
      r2.any (fun (s2, g2, c2) => s1 == s2 && g1 == g2 && c1 != c2) = true
  | [], h => by cases h
  | (s2, g2, c2) :: rest, h => by
    unfold hasReqB2 at h; rw [List.any_cons]
    cases hs : Nat.beq s1 s2 <;> rw [hs] at h
    · simp [hasReqB2_implies h]
    · cases hg : Nat.beq g1 g2 <;> rw [hg] at h
      · simp [hasReqB2_implies h]
      · cases hc : Nat.beq c1 c2 <;> rw [hc] at h
        · have hne : c1 ≠ c2 := fun e => by subst e; simp at hc
          simp [Nat.beq_eq.mp hs, Nat.beq_eq.mp hg, hne]
        · simp [hasReqB2_implies h]

private lemma hasReqB_implies :
    ∀ {r1 r2 : List (ℕ × ℕ × ℕ)}, hasReqB r1 r2 = true → hasReqWitnessB r1 r2 = true
  | [], _, h => by cases h
  | (s1, g1, c1) :: rest, r2, h => by
    unfold hasReqB at h; unfold hasReqWitnessB; rw [List.any_cons]
    cases h2 : hasReqB2 s1 g1 c1 r2 <;> rw [h2] at h
    · exact Bool.or_eq_true_iff.mpr (Or.inr (hasReqB_implies h))
    · exact Bool.or_eq_true_iff.mpr (Or.inl (hasReqB2_implies h2))

private lemma hasReqB2R_implies {s1 g1 c1 : ℕ} :
    ∀ {r2 : List (ℕ × ℕ × ℕ)}, hasReqB2R s1 g1 c1 r2 = true →
      r2.any (fun (s2, g2, c2) => s1 == s2 && g1 == g2 && c1 != c2) = true
  | [], h => by cases h
  | (s2, g2, c2) :: rest, h => by
    unfold hasReqB2R at h; rw [List.any_cons]
    cases hs : Nat.beq s1 s2 <;> rw [hs] at h
    · simp [hasReqB2R_implies h]
    · cases hg : Nat.beq g1 g2 <;> rw [hg] at h
      · simp [hasReqB2R_implies h]
      · cases hc : Nat.beq c1 c2 <;> rw [hc] at h
        · have hne : c1 ≠ c2 := fun e => by subst e; simp at hc
          simp [Nat.beq_eq.mp hs, Nat.beq_eq.mp hg, hne]
        · simp [hasReqB2R_implies h]

private lemma hasReqBR_implies :
    ∀ {r1 r2 : List (ℕ × ℕ × ℕ)}, hasReqBR r1 r2 = true → hasReqWitnessB r1 r2 = true
  | [], _, h => by cases h
  | (s1, g1, c1) :: rest, r2, h => by
    unfold hasReqBR at h; unfold hasReqWitnessB; rw [List.any_cons]
    cases h2 : hasReqB2R s1 g1 c1 r2 <;> rw [h2] at h
    · exact Bool.or_eq_true_iff.mpr (Or.inr (hasReqBR_implies h))
    · exact Bool.or_eq_true_iff.mpr (Or.inl (hasReqB2R_implies h2))

private lemma hasSupB_implies :
    ∀ {l1 l2 : List (ℕ × ℕ × ℕ)}, hasSupB l1 l2 = true → hasSupWitnessB l1 l2 = true
  | [], _, h => by cases h
  | _ :: _, [], h => by cases h
  | (s1, g1, a1) :: t1, (s2, g2, a2) :: t2, h => by
    unfold hasSupB at h; unfold hasSupWitnessB
    cases hs : Nat.beq s1 s2 <;> rw [hs] at h
    · cases h
    · cases hg : Nat.beq g1 g2 <;> rw [hg] at h
      · cases h
      · rw [Nat.beq_eq.mp hs, Nat.beq_eq.mp hg]
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
        cases ha : Nat.beq a1 a2 <;> rw [ha] at h
        · have hne : a1 ≠ a2 := fun e => by subst e; simp at ha
          simp [hne]
        · rw [Nat.beq_eq.mp ha]; simp [hasSupB_implies h]

-- Left trie soundness chain
private lemma checkLM2b_sound {mask2 : ℕ} {ra : LeftRowEntry} :
    ∀ {m2b : List (ℕ × LeftRowEntry)}, checkLM2b mask2 ra m2b = true →
      ∀ {s2b : ℕ} {rb : LeftRowEntry}, (s2b, rb) ∈ m2b → ra.rowId ≠ rb.rowId →
        modeIncompatB ra.modeKind rb.modeKind = true ∨
        FastLookup.fastBit mask2 s2b = true ∨
        hasReqWitnessB ra.leftReq rb.leftReq = true ∨
        hasSupWitnessB ra.leftSup rb.leftSup = true
  | [], _, _, _, hm, _ => by cases hm
  | (s2b0, rb0) :: rest, h, s2b, rb, hm, hne => by
    unfold checkLM2b at h
    cases hid : Nat.beq ra.rowId rb0.rowId <;> rw [hid] at h
    · cases hmi : modeIncompatB ra.modeKind rb0.modeKind <;> rw [hmi] at h
      · cases hfb : FastLookup.fastBit mask2 s2b0 <;> rw [hfb] at h
        · cases hlr : hasReqB ra.leftReq rb0.leftReq <;> rw [hlr] at h
          · cases hls : hasSupB ra.leftSup rb0.leftSup <;> rw [hls] at h
            · cases h
            · cases hm with
              | head => exact Or.inr (Or.inr (Or.inr (hasSupB_implies hls)))
              | tail _ htl => exact checkLM2b_sound h htl hne
          · cases hm with
            | head => exact Or.inr (Or.inr (Or.inl (hasReqB_implies hlr)))
            | tail _ htl => exact checkLM2b_sound h htl hne
        · cases hm with
          | head => exact Or.inr (Or.inl hfb)
          | tail _ htl => exact checkLM2b_sound h htl hne
      · cases hm with
        | head => exact Or.inl hmi
        | tail _ htl => exact checkLM2b_sound h htl hne
    · cases hm with
      | head => exact absurd (Nat.beq_eq.mp hid) hne
      | tail _ htl => exact checkLM2b_sound h htl hne

private lemma checkLM2a_sound {m2b : List (ℕ × LeftRowEntry)} :
    ∀ {m2a : List (ℕ × LeftRowEntry)}, checkLM2a m2b m2a = true →
      ∀ {s2a s2b : ℕ} {ra rb : LeftRowEntry}, (s2a, ra) ∈ m2a → (s2b, rb) ∈ m2b → ra.rowId ≠ rb.rowId →
        modeIncompatB ra.modeKind rb.modeKind = true ∨
        FastLookup.fastBit (disjMaskAt s2a) s2b = true ∨
        hasReqWitnessB ra.leftReq rb.leftReq = true ∨
        hasSupWitnessB ra.leftSup rb.leftSup = true
  | [], _, _, _, _, _, hm, _, _ => by cases hm
  | (s2a0, ra0) :: rest, h, s2a, s2b, ra, rb, hma, hmb, hne => by
    unfold checkLM2a at h
    cases hc : checkLM2b (disjMaskAt s2a0) ra0 m2b <;> rw [hc] at h
    · cases h
    · cases hma with
      | head => exact checkLM2b_sound hc hmb hne
      | tail _ htl => exact checkLM2a_sound h htl hmb hne

private lemma checkLM1b_sound {mask1 : ℕ} {m2a : List (ℕ × LeftRowEntry)} :
    ∀ {m1b : List (ℕ × List (ℕ × LeftRowEntry))}, checkLM1b mask1 m2a m1b = true →
      ∀ {s1b : ℕ} {m2b : List (ℕ × LeftRowEntry)}, (s1b, m2b) ∈ m1b →
        FastLookup.fastBit mask1 s1b = true ∨ checkLM2a m2b m2a = true
  | [], _, _, _, hm => by cases hm
  | (s1b0, m2b0) :: rest, h, s1b, m2b, hm => by
    unfold checkLM1b at h
    cases hfb : FastLookup.fastBit mask1 s1b0 <;> rw [hfb] at h
    · cases hc : checkLM2a m2b0 m2a <;> rw [hc] at h
      · cases h
      · cases hm with | head => exact Or.inr hc | tail _ htl => exact checkLM1b_sound h htl
    · cases hm with | head => exact Or.inl hfb | tail _ htl => exact checkLM1b_sound h htl

private lemma checkLM1a_sound {m1b : List (ℕ × List (ℕ × LeftRowEntry))} :
    ∀ {m1a : List (ℕ × List (ℕ × LeftRowEntry))}, checkLM1a m1b m1a = true →
      ∀ {s1a s1b : ℕ} {m2a m2b : List (ℕ × LeftRowEntry)}, (s1a, m2a) ∈ m1a → (s1b, m2b) ∈ m1b →
        FastLookup.fastBit (disjMaskAt s1a) s1b = true ∨ checkLM2a m2b m2a = true
  | [], _, _, _, _, _, hm, _ => by cases hm
  | (s1a0, m2a0) :: rest, h, s1a, s1b, m2a, m2b, hma, hmb => by
    unfold checkLM1a at h
    cases hc : checkLM1b (disjMaskAt s1a0) m2a0 m1b <;> rw [hc] at h
    · cases h
    · cases hma with | head => exact checkLM1b_sound hc hmb | tail _ htl => exact checkLM1a_sound h htl hmb

private lemma checkLM0b_sound {mask0 : ℕ} {m1a : List (ℕ × List (ℕ × LeftRowEntry))} :
    ∀ {t2 : LeftBlockTrie}, checkLM0b mask0 m1a t2 = true →
      ∀ {s0b : ℕ} {m1b : List (ℕ × List (ℕ × LeftRowEntry))}, (s0b, m1b) ∈ t2 →
        FastLookup.fastBit mask0 s0b = true ∨ checkLM1a m1b m1a = true
  | [], _, _, _, hm => by cases hm
  | (s0b0, m1b0) :: rest, h, s0b, m1b, hm => by
    unfold checkLM0b at h
    cases hfb : FastLookup.fastBit mask0 s0b0 <;> rw [hfb] at h
    · cases hc : checkLM1a m1b0 m1a <;> rw [hc] at h
      · cases h
      · cases hm with | head => exact Or.inr hc | tail _ htl => exact checkLM0b_sound h htl
    · cases hm with | head => exact Or.inl hfb | tail _ htl => exact checkLM0b_sound h htl

private lemma checkLeftTrieDirect_sound {t2 : LeftBlockTrie} :
    ∀ {t1 : LeftBlockTrie}, checkLeftTrieDirect t2 t1 = true →
      ∀ {s0a s0b : ℕ} {m1a m1b : List (ℕ × List (ℕ × LeftRowEntry))},
        (s0a, m1a) ∈ t1 → (s0b, m1b) ∈ t2 →
        FastLookup.fastBit (disjMaskAt s0a) s0b = true ∨ checkLM1a m1b m1a = true
  | [], _, _, _, _, _, hm, _ => by cases hm
  | (s0a0, m1a0) :: rest, h, s0a, s0b, m1a, m1b, hma, hmb => by
    unfold checkLeftTrieDirect at h
    cases hc : checkLM0b (disjMaskAt s0a0) m1a0 t2 <;> rw [hc] at h
    · cases h
    · cases hma with | head => exact checkLM0b_sound hc hmb | tail _ htl => exact checkLeftTrieDirect_sound h htl hmb

private lemma checkLeftTrieSelf_sound :
    ∀ {t : LeftBlockTrie}, checkLeftTrieSelf t = true →
      ∀ {s0a s0b : ℕ} {m1a m1b : List (ℕ × List (ℕ × LeftRowEntry))},
        (s0a, m1a) ∈ t → (s0b, m1b) ∈ t →
        (FastLookup.fastBit (disjMaskAt s0a) s0b = true ∨ checkLM1a m1b m1a = true) ∨
        (FastLookup.fastBit (disjMaskAt s0b) s0a = true ∨ checkLM1a m1a m1b = true)
  | [], _, _, _, _, _, hm, _ => by cases hm
  | (s0h, m1h) :: rest, h, s0a, s0b, m1a, m1b, hma, hmb => by
    unfold checkLeftTrieSelf at h
    cases hc : checkLM0b (disjMaskAt s0h) m1h ((s0h, m1h) :: rest) <;> rw [hc] at h
    · cases h
    · cases hma with
      | head => exact Or.inl (checkLM0b_sound hc hmb)
      | tail _ htla =>
        cases hmb with
        | head => exact Or.inr (checkLM0b_sound hc (List.mem_cons_of_mem _ htla))
        | tail _ htlb => exact checkLeftTrieSelf_sound h htla htlb

-- Right trie soundness chain
private lemma checkRM2b_sound {mask2 : ℕ} {ra : RightRowEntry} :
    ∀ {m2b : List (ℕ × RightRowEntry)}, checkRM2b mask2 ra m2b = true →
      ∀ {s2b : ℕ} {rb : RightRowEntry}, (s2b, rb) ∈ m2b → ra.rowId ≠ rb.rowId →
        FastLookup.fastBit mask2 s2b = true ∨ hasReqWitnessB ra.rightReq rb.rightReq = true
  | [], _, _, _, hm, _ => by cases hm
  | (s2b0, rb0) :: rest, h, s2b, rb, hm, hne => by
    unfold checkRM2b at h
    cases hid : Nat.beq ra.rowId rb0.rowId <;> rw [hid] at h
    · cases hfb : FastLookup.fastBit mask2 s2b0 <;> rw [hfb] at h
      · cases hrr : hasReqBR ra.rightReq rb0.rightReq <;> rw [hrr] at h
        · cases h
        · cases hm with
          | head => exact Or.inr (hasReqBR_implies hrr)
          | tail _ htl => exact checkRM2b_sound h htl hne
      · cases hm with
        | head => exact Or.inl hfb
        | tail _ htl => exact checkRM2b_sound h htl hne
    · cases hm with
      | head => exact absurd (Nat.beq_eq.mp hid) hne
      | tail _ htl => exact checkRM2b_sound h htl hne

private lemma checkRM2a_sound {m2b : List (ℕ × RightRowEntry)} :
    ∀ {m2a : List (ℕ × RightRowEntry)}, checkRM2a m2b m2a = true →
      ∀ {s2a s2b : ℕ} {ra rb : RightRowEntry}, (s2a, ra) ∈ m2a → (s2b, rb) ∈ m2b → ra.rowId ≠ rb.rowId →
        FastLookup.fastBit (disjMaskAt s2a) s2b = true ∨ hasReqWitnessB ra.rightReq rb.rightReq = true
  | [], _, _, _, _, _, hm, _, _ => by cases hm
  | (s2a0, ra0) :: rest, h, s2a, s2b, ra, rb, hma, hmb, hne => by
    unfold checkRM2a at h
    cases hc : checkRM2b (disjMaskAt s2a0) ra0 m2b <;> rw [hc] at h
    · cases h
    · cases hma with | head => exact checkRM2b_sound hc hmb hne | tail _ htl => exact checkRM2a_sound h htl hmb hne

private lemma checkRM1b_sound {mask1 : ℕ} {m2a : List (ℕ × RightRowEntry)} :
    ∀ {m1b : List (ℕ × List (ℕ × RightRowEntry))}, checkRM1b mask1 m2a m1b = true →
      ∀ {s1b : ℕ} {m2b : List (ℕ × RightRowEntry)}, (s1b, m2b) ∈ m1b →
        FastLookup.fastBit mask1 s1b = true ∨ checkRM2a m2b m2a = true
  | [], _, _, _, hm => by cases hm
  | (s1b0, m2b0) :: rest, h, s1b, m2b, hm => by
    unfold checkRM1b at h
    cases hfb : FastLookup.fastBit mask1 s1b0 <;> rw [hfb] at h
    · cases hc : checkRM2a m2b0 m2a <;> rw [hc] at h
      · cases h
      · cases hm with | head => exact Or.inr hc | tail _ htl => exact checkRM1b_sound h htl
    · cases hm with | head => exact Or.inl hfb | tail _ htl => exact checkRM1b_sound h htl

private lemma checkRM1a_sound {m1b : List (ℕ × List (ℕ × RightRowEntry))} :
    ∀ {m1a : List (ℕ × List (ℕ × RightRowEntry))}, checkRM1a m1b m1a = true →
      ∀ {s1a s1b : ℕ} {m2a m2b : List (ℕ × RightRowEntry)}, (s1a, m2a) ∈ m1a → (s1b, m2b) ∈ m1b →
        FastLookup.fastBit (disjMaskAt s1a) s1b = true ∨ checkRM2a m2b m2a = true
  | [], _, _, _, _, _, hm, _ => by cases hm
  | (s1a0, m2a0) :: rest, h, s1a, s1b, m2a, m2b, hma, hmb => by
    unfold checkRM1a at h
    cases hc : checkRM1b (disjMaskAt s1a0) m2a0 m1b <;> rw [hc] at h
    · cases h
    · cases hma with | head => exact checkRM1b_sound hc hmb | tail _ htl => exact checkRM1a_sound h htl hmb

private lemma checkRM0b_sound {mask0 : ℕ} {m1a : List (ℕ × List (ℕ × RightRowEntry))} :
    ∀ {t2 : RightBlockTrie}, checkRM0b mask0 m1a t2 = true →
      ∀ {s0b : ℕ} {m1b : List (ℕ × List (ℕ × RightRowEntry))}, (s0b, m1b) ∈ t2 →
        FastLookup.fastBit mask0 s0b = true ∨ checkRM1a m1b m1a = true
  | [], _, _, _, hm => by cases hm
  | (s0b0, m1b0) :: rest, h, s0b, m1b, hm => by
    unfold checkRM0b at h
    cases hfb : FastLookup.fastBit mask0 s0b0 <;> rw [hfb] at h
    · cases hc : checkRM1a m1b0 m1a <;> rw [hc] at h
      · cases h
      · cases hm with | head => exact Or.inr hc | tail _ htl => exact checkRM0b_sound h htl
    · cases hm with | head => exact Or.inl hfb | tail _ htl => exact checkRM0b_sound h htl

private lemma checkRightTrieDirect_sound {t2 : RightBlockTrie} :
    ∀ {t1 : RightBlockTrie}, checkRightTrieDirect t2 t1 = true →
      ∀ {s0a s0b : ℕ} {m1a m1b : List (ℕ × List (ℕ × RightRowEntry))},
        (s0a, m1a) ∈ t1 → (s0b, m1b) ∈ t2 →
        FastLookup.fastBit (disjMaskAt s0a) s0b = true ∨ checkRM1a m1b m1a = true
  | [], _, _, _, _, _, hm, _ => by cases hm
  | (s0a0, m1a0) :: rest, h, s0a, s0b, m1a, m1b, hma, hmb => by
    unfold checkRightTrieDirect at h
    cases hc : checkRM0b (disjMaskAt s0a0) m1a0 t2 <;> rw [hc] at h
    · cases h
    · cases hma with | head => exact checkRM0b_sound hc hmb | tail _ htl => exact checkRightTrieDirect_sound h htl hmb

private lemma checkRightTrieSelf_sound :
    ∀ {t : RightBlockTrie}, checkRightTrieSelf t = true →
      ∀ {s0a s0b : ℕ} {m1a m1b : List (ℕ × List (ℕ × RightRowEntry))},
        (s0a, m1a) ∈ t → (s0b, m1b) ∈ t →
        (FastLookup.fastBit (disjMaskAt s0a) s0b = true ∨ checkRM1a m1b m1a = true) ∨
        (FastLookup.fastBit (disjMaskAt s0b) s0a = true ∨ checkRM1a m1a m1b = true)
  | [], _, _, _, _, _, hm, _ => by cases hm
  | (s0h, m1h) :: rest, h, s0a, s0b, m1a, m1b, hma, hmb => by
    unfold checkRightTrieSelf at h
    cases hc : checkRM0b (disjMaskAt s0h) m1h ((s0h, m1h) :: rest) <;> rw [hc] at h
    · cases h
    · cases hma with
      | head => exact Or.inl (checkRM0b_sound hc hmb)
      | tail _ htla =>
        cases hmb with
        | head => exact Or.inr (checkRM0b_sound hc (List.mem_cons_of_mem _ htla))
        | tail _ htlb => exact checkRightTrieSelf_sound h htla htlb

private lemma modeIncompatB_symm (m1 m2 : ℕ) : modeIncompatB m1 m2 = modeIncompatB m2 m1 := by
  unfold modeIncompatB
  cases h1 : Nat.beq m1 0 <;> cases h2 : Nat.beq m2 0
  · change (match Nat.beq ((m1 - 1) / 2) ((m2 - 1) / 2) with
      | false => false
      | true => match Nat.beq ((m1 - 1) % 2) ((m2 - 1) % 2) with | true => false | false => true) =
      (match Nat.beq ((m2 - 1) / 2) ((m1 - 1) / 2) with
      | false => false
      | true => match Nat.beq ((m2 - 1) % 2) ((m1 - 1) % 2) with | true => false | false => true)
    have hd : Nat.beq ((m1 - 1) / 2) ((m2 - 1) / 2) = Nat.beq ((m2 - 1) / 2) ((m1 - 1) / 2) := by
      cases ha : Nat.beq ((m1 - 1) / 2) ((m2 - 1) / 2)
      · cases hb : Nat.beq ((m2 - 1) / 2) ((m1 - 1) / 2)
        · rfl
        · rw [Nat.beq_eq.mp hb] at ha; simp at ha
      · rw [Nat.beq_eq.mp ha]; simp
    have hm : Nat.beq ((m1 - 1) % 2) ((m2 - 1) % 2) = Nat.beq ((m2 - 1) % 2) ((m1 - 1) % 2) := by
      cases ha : Nat.beq ((m1 - 1) % 2) ((m2 - 1) % 2)
      · cases hb : Nat.beq ((m2 - 1) % 2) ((m1 - 1) % 2)
        · rfl
        · rw [Nat.beq_eq.mp hb] at ha; simp at ha
      · rw [Nat.beq_eq.mp ha]; simp
    rw [hd, hm]
  · rfl
  · rfl
  · rfl

private lemma hasReqWitnessB_symm {x y : List (ℕ × ℕ × ℕ)} (h : hasReqWitnessB x y = true) :
    hasReqWitnessB y x = true := by
  unfold hasReqWitnessB at h ⊢
  rw [List.any_eq_true] at h; rcases h with ⟨⟨s1, g1, c1⟩, hm1, h2⟩
  rw [List.any_eq_true] at h2; rcases h2 with ⟨⟨s2, g2, c2⟩, hm2, hc⟩
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
  rw [List.any_eq_true]; refine ⟨(s2, g2, c2), hm2, ?_⟩
  rw [List.any_eq_true]; refine ⟨(s1, g1, c1), hm1, ?_⟩
  simp [hc.1.1.symm, hc.1.2.symm, Ne.symm hc.2]

private lemma hasSupWitnessB_symm : ∀ {x y : List (ℕ × ℕ × ℕ)}, hasSupWitnessB x y = true → hasSupWitnessB y x = true
  | [], _, h => by simp [hasSupWitnessB] at h
  | _ :: _, [], h => by simp [hasSupWitnessB] at h
  | (s1, g1, a1) :: xs, (s2, g2, a2) :: ys, h => by
    unfold hasSupWitnessB at h ⊢
    by_cases hsg : (s1 == s2 && g1 == g2) = true
    · simp only [hsg, ↓reduceIte] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at hsg; rcases hsg with ⟨rfl, rfl⟩
      by_cases hne : (a1 != a2) = true
      · simp [Ne.symm (bne_iff_ne.mp hne)]
      · have hnef : (a1 != a2) = false := Bool.eq_false_iff.mpr hne
        simp only [hnef, Bool.false_eq_true, ↓reduceIte] at h
        have ha : a1 = a2 := by by_contra hn; exact hne (bne_iff_ne.mpr hn)
        subst ha; simp [hasSupWitnessB_symm h]
    · have hsgf : (s1 == s2 && g1 == g2) = false := Bool.eq_false_iff.mpr hsg
      simp only [hsgf, Bool.false_eq_true, ↓reduceIte] at h

lemma left_trie_pair_verdict {b₁ b₂ : Fin 5} (r₁ : C9aLeftRow b₁) (r₂ : C9aLeftRow b₂)
    (hne : (leftRowEntryOf b₁ r₁).rowId ≠ (leftRowEntryOf b₂ r₂).rowId)
    (hedge : b₁ = b₂ ∨ blockEdge b₁ b₂ = true) :
    let re₁ := leftRowEntryOf b₁ r₁
    let re₂ := leftRowEntryOf b₂ r₂
    modeIncompatB re₁.modeKind re₂.modeKind = true ∨
    disjBit re₁.s0 re₂.s0 = true ∨ disjBit re₁.s1 re₂.s1 = true ∨ disjBit re₁.s2 re₂.s2 = true ∨
    hasReqWitnessB re₁.leftReq re₂.leftReq = true ∨ hasSupWitnessB re₁.leftSup re₂.leftSup = true := by
  dsimp only
  have hmk_disj : ∀ {x y : ℕ}, x < numStates → y < numStates →
      FastLookup.fastBit (disjMaskAt x) y = true → disjBit x y = true := fun hx hy hf => by
    unfold disjBit; simp [Nat.blt_eq, hx, hy, hf]
  have hstep : ∀ (a b : Fin 5) (ra : C9aLeftRow a) (rb : C9aLeftRow b)
      {m1a m2a m1b m2b},
      ((leftRowEntryOf a ra).s1, m2a) ∈ m1a → ((leftRowEntryOf a ra).s2, leftRowEntryOf a ra) ∈ m2a →
      ((leftRowEntryOf b rb).s1, m2b) ∈ m1b → ((leftRowEntryOf b rb).s2, leftRowEntryOf b rb) ∈ m2b →
      (FastLookup.fastBit (disjMaskAt (leftRowEntryOf a ra).s0) (leftRowEntryOf b rb).s0 = true ∨
        checkLM1a m1b m1a = true) →
      (leftRowEntryOf a ra).rowId ≠ (leftRowEntryOf b rb).rowId →
      modeIncompatB (leftRowEntryOf a ra).modeKind (leftRowEntryOf b rb).modeKind = true ∨
      disjBit (leftRowEntryOf a ra).s0 (leftRowEntryOf b rb).s0 = true ∨
      disjBit (leftRowEntryOf a ra).s1 (leftRowEntryOf b rb).s1 = true ∨
      disjBit (leftRowEntryOf a ra).s2 (leftRowEntryOf b rb).s2 = true ∨
      hasReqWitnessB (leftRowEntryOf a ra).leftReq (leftRowEntryOf b rb).leftReq = true ∨
      hasSupWitnessB (leftRowEntryOf a ra).leftSup (leftRowEntryOf b rb).leftSup = true := by
    intro a b ra rb m1a m2a m1b m2b h1a h2a h1b h2b h0 hne'
    have hva := leftRowValidSpec_of a ra; have hvb := leftRowValidSpec_of b rb
    rcases h0 with hd0 | hm1
    · exact Or.inr (Or.inl (hmk_disj hva.hs0 hvb.hs0 hd0))
    · rcases checkLM1a_sound hm1 h1a h1b with hd1 | hm2
      · exact Or.inr (Or.inr (Or.inl (hmk_disj hva.hs1 hvb.hs1 hd1)))
      · rcases checkLM2a_sound hm2 h2a h2b hne' with hmi | hd2 | hrw | hsw
        · exact Or.inl hmi
        · exact Or.inr (Or.inr (Or.inr (Or.inl (hmk_disj hva.hs2 hvb.hs2 hd2))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hrw))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hsw))))
  have hextract : ∀ (a b : Fin 5) (ra : C9aLeftRow a) (rb : C9aLeftRow b),
      checkLeftTrieDirect (leftBlockTrieAt b.val) (leftBlockTrieAt a.val) = true →
      (leftRowEntryOf a ra).rowId ≠ (leftRowEntryOf b rb).rowId →
      modeIncompatB (leftRowEntryOf a ra).modeKind (leftRowEntryOf b rb).modeKind = true ∨
      disjBit (leftRowEntryOf a ra).s0 (leftRowEntryOf b rb).s0 = true ∨
      disjBit (leftRowEntryOf a ra).s1 (leftRowEntryOf b rb).s1 = true ∨
      disjBit (leftRowEntryOf a ra).s2 (leftRowEntryOf b rb).s2 = true ∨
      hasReqWitnessB (leftRowEntryOf a ra).leftReq (leftRowEntryOf b rb).leftReq = true ∨
      hasSupWitnessB (leftRowEntryOf a ra).leftSup (leftRowEntryOf b rb).leftSup = true := by
    intro a b ra rb htp hne'
    obtain ⟨m1a, m2a, h0a, h1a, h2a⟩ := mem_leftBlockTrieAt a ra
    obtain ⟨m1b, m2b, h0b, h1b, h2b⟩ := mem_leftBlockTrieAt b rb
    exact hstep a b ra rb h1a h2a h1b h2b (checkLeftTrieDirect_sound htp h0a h0b) hne'
  have hflip_verdict :
      (modeIncompatB (leftRowEntryOf b₂ r₂).modeKind (leftRowEntryOf b₁ r₁).modeKind = true ∨
       disjBit (leftRowEntryOf b₂ r₂).s0 (leftRowEntryOf b₁ r₁).s0 = true ∨
       disjBit (leftRowEntryOf b₂ r₂).s1 (leftRowEntryOf b₁ r₁).s1 = true ∨
       disjBit (leftRowEntryOf b₂ r₂).s2 (leftRowEntryOf b₁ r₁).s2 = true ∨
       hasReqWitnessB (leftRowEntryOf b₂ r₂).leftReq (leftRowEntryOf b₁ r₁).leftReq = true ∨
       hasSupWitnessB (leftRowEntryOf b₂ r₂).leftSup (leftRowEntryOf b₁ r₁).leftSup = true) →
      (modeIncompatB (leftRowEntryOf b₁ r₁).modeKind (leftRowEntryOf b₂ r₂).modeKind = true ∨
       disjBit (leftRowEntryOf b₁ r₁).s0 (leftRowEntryOf b₂ r₂).s0 = true ∨
       disjBit (leftRowEntryOf b₁ r₁).s1 (leftRowEntryOf b₂ r₂).s1 = true ∨
       disjBit (leftRowEntryOf b₁ r₁).s2 (leftRowEntryOf b₂ r₂).s2 = true ∨
       hasReqWitnessB (leftRowEntryOf b₁ r₁).leftReq (leftRowEntryOf b₂ r₂).leftReq = true ∨
       hasSupWitnessB (leftRowEntryOf b₁ r₁).leftSup (leftRowEntryOf b₂ r₂).leftSup = true) := fun hv => by
    rcases hv with hmi | h0 | h1 | h2 | hrw | hsw
    · exact Or.inl (by rwa [modeIncompatB_symm])
    · exact Or.inr (Or.inl (by rwa [disjBit_symm]))
    · exact Or.inr (Or.inr (Or.inl (by rwa [disjBit_symm])))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rwa [disjBit_symm]))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hasReqWitnessB_symm hrw)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hasSupWitnessB_symm hsw)))))
  have hflip : checkLeftTrieDirect (leftBlockTrieAt b₁.val) (leftBlockTrieAt b₂.val) = true → _ := fun htp =>
    hflip_verdict (hextract b₂ b₁ r₂ r₁ htp (Ne.symm hne))
  have hself : ∀ (hb : b₁ = b₂), checkLeftTrieSelf (leftBlockTrieAt b₁.val) = true →
      (modeIncompatB (leftRowEntryOf b₁ r₁).modeKind (leftRowEntryOf b₂ r₂).modeKind = true ∨
       disjBit (leftRowEntryOf b₁ r₁).s0 (leftRowEntryOf b₂ r₂).s0 = true ∨
       disjBit (leftRowEntryOf b₁ r₁).s1 (leftRowEntryOf b₂ r₂).s1 = true ∨
       disjBit (leftRowEntryOf b₁ r₁).s2 (leftRowEntryOf b₂ r₂).s2 = true ∨
       hasReqWitnessB (leftRowEntryOf b₁ r₁).leftReq (leftRowEntryOf b₂ r₂).leftReq = true ∨
       hasSupWitnessB (leftRowEntryOf b₁ r₁).leftSup (leftRowEntryOf b₂ r₂).leftSup = true) := fun hb hts => by
    subst hb
    obtain ⟨m1a, m2a, h0a, h1a, h2a⟩ := mem_leftBlockTrieAt b₁ r₁
    obtain ⟨m1b, m2b, h0b, h1b, h2b⟩ := mem_leftBlockTrieAt b₁ r₂
    rcases checkLeftTrieSelf_sound hts h0a h0b with hfwd | hrev
    · exact hstep b₁ b₁ r₁ r₂ h1a h2a h1b h2b hfwd hne
    · exact hflip_verdict (hstep b₁ b₁ r₂ r₁ h1b h2b h1a h2a hrev (Ne.symm hne))
  fin_cases b₁ <;> fin_cases b₂
  · exact hself rfl leftTriePair_00
  · exact hextract _ _ r₁ r₂ leftTriePair_01 hne
  · exfalso; revert hedge; decide
  · exact hextract _ _ r₁ r₂ leftTriePair_03 hne
  · exfalso; revert hedge; decide
  · exact hflip leftTriePair_01
  · exact hself rfl leftTriePair_11
  · exfalso; revert hedge; decide
  · exfalso; revert hedge; decide
  · exact hextract _ _ r₁ r₂ leftTriePair_14 hne
  · exfalso; revert hedge; decide
  · exfalso; revert hedge; decide
  · exact hself rfl leftTriePair_22
  · exact hextract _ _ r₁ r₂ leftTriePair_23 hne
  · exact hextract _ _ r₁ r₂ leftTriePair_24 hne
  · exact hflip leftTriePair_03
  · exfalso; revert hedge; decide
  · exact hflip leftTriePair_23
  · exact hself rfl leftTriePair_33
  · exfalso; revert hedge; decide
  · exfalso; revert hedge; decide
  · exact hflip leftTriePair_14
  · exact hflip leftTriePair_24
  · exfalso; revert hedge; decide
  · exact hself rfl leftTriePair_44

lemma right_trie_pair_verdict {b₁ b₂ : Fin 5} (r₁ : C9aRightRow b₁) (r₂ : C9aRightRow b₂)
    (hne : (rightRowEntryOf b₁ r₁).rowId ≠ (rightRowEntryOf b₂ r₂).rowId)
    (hedge : b₁ = b₂ ∨ blockEdge b₁ b₂ = true) :
    let re₁ := rightRowEntryOf b₁ r₁
    let re₂ := rightRowEntryOf b₂ r₂
    disjBit re₁.s0 re₂.s0 = true ∨ disjBit re₁.s1 re₂.s1 = true ∨ disjBit re₁.s2 re₂.s2 = true ∨
    hasReqWitnessB re₁.rightReq re₂.rightReq = true := by
  dsimp only
  have hmk_disj : ∀ {x y : ℕ}, x < numStates → y < numStates →
      FastLookup.fastBit (disjMaskAt x) y = true → disjBit x y = true := fun hx hy hf => by
    unfold disjBit; simp [Nat.blt_eq, hx, hy, hf]
  have hstep : ∀ (a b : Fin 5) (ra : C9aRightRow a) (rb : C9aRightRow b)
      {m1a m2a m1b m2b},
      ((rightRowEntryOf a ra).s1, m2a) ∈ m1a → ((rightRowEntryOf a ra).s2, rightRowEntryOf a ra) ∈ m2a →
      ((rightRowEntryOf b rb).s1, m2b) ∈ m1b → ((rightRowEntryOf b rb).s2, rightRowEntryOf b rb) ∈ m2b →
      (FastLookup.fastBit (disjMaskAt (rightRowEntryOf a ra).s0) (rightRowEntryOf b rb).s0 = true ∨
        checkRM1a m1b m1a = true) →
      (rightRowEntryOf a ra).rowId ≠ (rightRowEntryOf b rb).rowId →
      disjBit (rightRowEntryOf a ra).s0 (rightRowEntryOf b rb).s0 = true ∨
      disjBit (rightRowEntryOf a ra).s1 (rightRowEntryOf b rb).s1 = true ∨
      disjBit (rightRowEntryOf a ra).s2 (rightRowEntryOf b rb).s2 = true ∨
      hasReqWitnessB (rightRowEntryOf a ra).rightReq (rightRowEntryOf b rb).rightReq = true := by
    intro a b ra rb m1a m2a m1b m2b h1a h2a h1b h2b h0 hne'
    have hva := rightRowValidSpec_of a ra; have hvb := rightRowValidSpec_of b rb
    rcases h0 with hd0 | hm1
    · exact Or.inl (hmk_disj hva.hs0 hvb.hs0 hd0)
    · rcases checkRM1a_sound hm1 h1a h1b with hd1 | hm2
      · exact Or.inr (Or.inl (hmk_disj hva.hs1 hvb.hs1 hd1))
      · rcases checkRM2a_sound hm2 h2a h2b hne' with hd2 | hrw
        · exact Or.inr (Or.inr (Or.inl (hmk_disj hva.hs2 hvb.hs2 hd2)))
        · exact Or.inr (Or.inr (Or.inr hrw))
  have hextract : ∀ (a b : Fin 5) (ra : C9aRightRow a) (rb : C9aRightRow b),
      checkRightTrieDirect (rightBlockTrieAt b.val) (rightBlockTrieAt a.val) = true →
      (rightRowEntryOf a ra).rowId ≠ (rightRowEntryOf b rb).rowId →
      disjBit (rightRowEntryOf a ra).s0 (rightRowEntryOf b rb).s0 = true ∨
      disjBit (rightRowEntryOf a ra).s1 (rightRowEntryOf b rb).s1 = true ∨
      disjBit (rightRowEntryOf a ra).s2 (rightRowEntryOf b rb).s2 = true ∨
      hasReqWitnessB (rightRowEntryOf a ra).rightReq (rightRowEntryOf b rb).rightReq = true := by
    intro a b ra rb htp hne'
    obtain ⟨m1a, m2a, h0a, h1a, h2a⟩ := mem_rightBlockTrieAt a ra
    obtain ⟨m1b, m2b, h0b, h1b, h2b⟩ := mem_rightBlockTrieAt b rb
    exact hstep a b ra rb h1a h2a h1b h2b (checkRightTrieDirect_sound htp h0a h0b) hne'
  have hflip_verdict :
      (disjBit (rightRowEntryOf b₂ r₂).s0 (rightRowEntryOf b₁ r₁).s0 = true ∨
       disjBit (rightRowEntryOf b₂ r₂).s1 (rightRowEntryOf b₁ r₁).s1 = true ∨
       disjBit (rightRowEntryOf b₂ r₂).s2 (rightRowEntryOf b₁ r₁).s2 = true ∨
       hasReqWitnessB (rightRowEntryOf b₂ r₂).rightReq (rightRowEntryOf b₁ r₁).rightReq = true) →
      (disjBit (rightRowEntryOf b₁ r₁).s0 (rightRowEntryOf b₂ r₂).s0 = true ∨
       disjBit (rightRowEntryOf b₁ r₁).s1 (rightRowEntryOf b₂ r₂).s1 = true ∨
       disjBit (rightRowEntryOf b₁ r₁).s2 (rightRowEntryOf b₂ r₂).s2 = true ∨
       hasReqWitnessB (rightRowEntryOf b₁ r₁).rightReq (rightRowEntryOf b₂ r₂).rightReq = true) := fun hv => by
    rcases hv with h0 | h1 | h2 | hrw
    · exact Or.inl (by rwa [disjBit_symm])
    · exact Or.inr (Or.inl (by rwa [disjBit_symm]))
    · exact Or.inr (Or.inr (Or.inl (by rwa [disjBit_symm])))
    · exact Or.inr (Or.inr (Or.inr (hasReqWitnessB_symm hrw)))
  have hflip : checkRightTrieDirect (rightBlockTrieAt b₁.val) (rightBlockTrieAt b₂.val) = true → _ := fun htp =>
    hflip_verdict (hextract b₂ b₁ r₂ r₁ htp (Ne.symm hne))
  have hself : ∀ (hb : b₁ = b₂), checkRightTrieSelf (rightBlockTrieAt b₁.val) = true →
      (disjBit (rightRowEntryOf b₁ r₁).s0 (rightRowEntryOf b₂ r₂).s0 = true ∨
       disjBit (rightRowEntryOf b₁ r₁).s1 (rightRowEntryOf b₂ r₂).s1 = true ∨
       disjBit (rightRowEntryOf b₁ r₁).s2 (rightRowEntryOf b₂ r₂).s2 = true ∨
       hasReqWitnessB (rightRowEntryOf b₁ r₁).rightReq (rightRowEntryOf b₂ r₂).rightReq = true) := fun hb hts => by
    subst hb
    obtain ⟨m1a, m2a, h0a, h1a, h2a⟩ := mem_rightBlockTrieAt b₁ r₁
    obtain ⟨m1b, m2b, h0b, h1b, h2b⟩ := mem_rightBlockTrieAt b₁ r₂
    rcases checkRightTrieSelf_sound hts h0a h0b with hfwd | hrev
    · exact hstep b₁ b₁ r₁ r₂ h1a h2a h1b h2b hfwd hne
    · exact hflip_verdict (hstep b₁ b₁ r₂ r₁ h1b h2b h1a h2a hrev (Ne.symm hne))
  fin_cases b₁ <;> fin_cases b₂
  · exact hself rfl rightTriePair_00
  · exact hextract _ _ r₁ r₂ rightTriePair_01 hne
  · exfalso; revert hedge; decide
  · exact hextract _ _ r₁ r₂ rightTriePair_03 hne
  · exfalso; revert hedge; decide
  · exact hflip rightTriePair_01
  · exact hself rfl rightTriePair_11
  · exfalso; revert hedge; decide
  · exfalso; revert hedge; decide
  · exact hextract _ _ r₁ r₂ rightTriePair_14 hne
  · exfalso; revert hedge; decide
  · exfalso; revert hedge; decide
  · exact hself rfl rightTriePair_22
  · exact hextract _ _ r₁ r₂ rightTriePair_23 hne
  · exact hextract _ _ r₁ r₂ rightTriePair_24 hne
  · exact hflip rightTriePair_03
  · exfalso; revert hedge; decide
  · exact hflip rightTriePair_23
  · exact hself rfl rightTriePair_33
  · exfalso; revert hedge; decide
  · exfalso; revert hedge; decide
  · exact hflip rightTriePair_14
  · exact hflip rightTriePair_24
  · exfalso; revert hedge; decide
  · exact hself rfl rightTriePair_44

private lemma ordReq_Q_sep_of_eq {side : Bool} {s0 s1 s2 : ℕ} {t : ℕ × ℕ × ℕ}
    {rc : ReqCall} (hrc : rc = toReqCall t) (hchk : checkOrdReqTag s0 s1 s2 t = true)
    {s : Slot} (hts : t.1 = s.val) (htc : t.2.2 = 1)
    {wm : ℕ} (hmark : stateMark (slotStateOf3 s0 s1 s2 s) = some (wm, true)) (hwm : 0 + wm ≤ slotWidth s)
    {v : Fin wm → Fin 5 → Fin 7} (hv_even : InEvenSet seedEven seedOdd v)
    (inst : C9aReqInstr rc.2.1) (w : JointWord (c9aReqParPools rc.2.1 inst))
    (hw : w ∈ c9aJointWords side rc.1 rc.2.1 inst)
    (hkind : c9aJointKind side rc.1 w = rc.2.2) :
    PWSeparated w.loc (embedSlotSlice side s 0 hwm (fun p => some (v p.1 p.2))) := by
  subst hrc
  obtain ⟨d, hd, hord, _, _, hm_d⟩ := ordReqTag_desc hchk inst
  rcases t with ⟨sl0, h0, c0⟩
  dsimp only at hts htc
  have hs' : sl0 < 3 := (checkOrdReqTag_elim hchk).1
  have hseq : (toReqCall (sl0, h0, c0)).1 = s := by ext; simp [toReqCall, hts]
  rw [hseq, hmark] at hm_d
  injection hm_d with hp_d
  have hwm_eq := (Prod.mk.inj hp_d).1
  have hkind1 : c9aJointKind side (toReqCall (sl0, h0, c0)).1 w = ⟨1, by omega⟩ := by
    rw [hkind]; ext; simp [toReqCall, htc]
  have hsep := c9aJointWords_Q_sep_even hd hw (by simpa using hwm)
    (Or.inl ⟨hord, hseq.symm, hwm_eq, hkind1⟩) hv_even
  exact (congrArg (PWSeparated w.loc) (embedSlotSlice_zero_eq side s (by simpa using hwm) (fun p => some (v p.1 p.2)))).mpr hsep

private lemma cplReq_Q_sep_of_eq {s0 s1 s2 sA h kind : ℕ}
    {rc : ReqCall} (hrc : rc = toReqCall (sA, h, kind)) (hchk : checkCplReqTag s0 s1 s2 (sA, h, kind) = true)
    {s : Slot} {wm : ℕ} (hmark : stateMark (slotStateOf3 s0 s1 s2 s) = some (wm, true)) (hwm : 0 + wm ≤ slotWidth s)
    (hcov : (s.val = (couplings[h - numPolicies]!).slotA ∧ (kind = 1 ∨ kind = 2)) ∨
            (s.val = (couplings[h - numPolicies]!).slotB ∧ kind = 2))
    {v : Fin wm → Fin 5 → Fin 7} (hv_even : InEvenSet seedEven seedOdd v)
    (inst : C9aReqInstr rc.2.1) (w : JointWord (c9aReqParPools rc.2.1 inst))
    (hw : w ∈ c9aJointWords true rc.1 rc.2.1 inst)
    (hkind : c9aJointKind true rc.1 w = rc.2.2) :
    PWSeparated w.loc (embedSlotSlice true s 0 hwm (fun p => some (v p.1 p.2))) := by
  subst hrc
  obtain ⟨d, hd, hcpl, _, _, _, _, _, hmA, hmB⟩ := cplReqTag_desc hchk inst
  obtain ⟨hh_rng, _⟩ := checkCplReqTag_elim hchk
  have h192 : h < 192 := by unfold numActivePols at hh_rng; omega
  have hcp_slt : (couplings[h - numPolicies]!).slotA = d.slotA.val ∧
      (couplings[h - numPolicies]!).slotB = d.slotB.val := by
    unfold reqDescOf at hd
    have hhm : h % 192 = h := Nat.mod_eq_of_lt h192
    have hnot1 : ¬ ((toReqCall (sA, h, kind)).2.1.val < numPolicies ∧ c9aIsSupPol (toReqCall (sA, h, kind)).2.1 = false) := by
      simp [toReqCall, hhm]; omega
    have hcond2 : numPolicies ≤ (toReqCall (sA, h, kind)).2.1.val ∧ (toReqCall (sA, h, kind)).2.1.val < numActivePols := by
      simp [toReqCall, hhm]; exact hh_rng
    rw [dite_eq_right_of_eq_false (eq_false hnot1), dite_eq_left_of_eq_true (eq_true hcond2)] at hd
    dsimp only at hd
    by_cases hsid : (couplings[(toReqCall (sA, h, kind)).2.1.val - numPolicies]!).shapeId < numJointShapes
    · rw [dite_eq_left_of_eq_true (eq_true hsid)] at hd
      injection hd with hd_eq; subst hd_eq
      have hsub : (toReqCall (sA, h, kind)).2.1.val - numPolicies = h - numPolicies := by simp [toReqCall, hhm]
      dsimp only; rw [hsub]
      have hpol := policies_and_couplings_ok; unfold checkPoliciesAndCouplings at hpol
      simp only [Bool.and_eq_true] at hpol
      have hci := List.all_eq_true.mp hpol.2 (h - numPolicies)
        (List.mem_range.mpr (by unfold numPolicies at hh_rng ⊢; unfold numActivePols at hh_rng; unfold numCouplings; omega))
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hci
      rcases hci.1.1.1.1.1.1.1.1.1.1.1.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    · rw [dite_eq_right_of_eq_false (eq_false hsid)] at hd; cases hd
  rcases hcov with ⟨hsA', hk12⟩ | ⟨hsB', hk2⟩
  · have hseq : s = d.slotA := Fin.ext (by omega)
    rw [← hseq, hmark] at hmA; injection hmA with hpA
    have hwm_eq := (Prod.mk.inj hpA).1
    have hk_fin : c9aJointKind true (toReqCall (sA, h, kind)).1 w = ⟨1, by omega⟩ ∨
        c9aJointKind true (toReqCall (sA, h, kind)).1 w = ⟨2, by omega⟩ := by
      rw [hkind]; rcases hk12 with rfl | rfl
      · left; ext; simp [toReqCall]
      · right; ext; simp [toReqCall]
    have hsep := c9aJointWords_Q_sep_even hd hw (by simpa using hwm)
      (Or.inr (Or.inl ⟨hcpl, hseq, hwm_eq, hk_fin⟩)) hv_even
    exact (congrArg (PWSeparated w.loc) (embedSlotSlice_zero_eq true s (by simpa using hwm) (fun p => some (v p.1 p.2)))).mpr hsep
  · subst hk2
    have hseq : s = d.slotB := Fin.ext (by omega)
    have hk0_ne : (toReqCall (sA, h, 2)).2.2.val ≠ 0 := by simp [toReqCall]
    simp only [hk0_ne, ↓reduceIte] at hmB
    rw [← hseq, hmark] at hmB; injection hmB with hpB
    have hwm_eq := (Prod.mk.inj hpB).1
    have hk_fin : c9aJointKind true (toReqCall (sA, h, 2)).1 w = ⟨2, by omega⟩ := by
      rw [hkind]; ext; simp [toReqCall]
    have hsep := c9aJointWords_Q_sep_even hd hw (by simpa using hwm)
      (Or.inr (Or.inr ⟨hcpl, hseq, hwm_eq, hk_fin⟩)) hv_even
    exact (congrArg (PWSeparated w.loc) (embedSlotSlice_zero_eq true s (by simpa using hwm) (fun p => some (v p.1 p.2)))).mpr hsep

lemma left_merged_matches_state {i : Fin 5} (r : C9aLeftRow i)
    (rem : PartialWord CopyCoord) (hrem : rem ∈ leftRowRemCode i r)
    (sp : Fin (c9aLeftSupMarks r).length → Pool)
    (hsw : ∀ idx, poolWidth (sp idx) = Sum.elim c9aSupPolWidth c9aModeWidth ((c9aLeftSupMarks r).get idx).2.1)
    (sw : ∀ idx, Word5 (poolWidth (sp idx)))
    (hrole : ∀ idx, c9aHasRole (sp idx) ((c9aLeftSupMarks r).get idx).2.2 (sw idx))
    (ri : ∀ idx : Fin (c9aLeftReqCalls r).length, C9aReqInstr ((c9aLeftReqCalls r).get idx).2.1)
    (rw_ : ∀ idx, JointWord (c9aReqParPools _ (ri idx)))
    (hrw : ∀ idx, rw_ idx ∈ c9aJointWords false ((c9aLeftReqCalls r).get idx).1 _ (ri idx) ∧
            c9aJointKind false ((c9aLeftReqCalls r).get idx).1 (rw_ idx) = ((c9aLeftReqCalls r).get idx).2.2)
    (s : Slot) :
    let w_full := mergePWList (rem ::
      (List.ofFn fun idx => embedSlotPrefix false ((c9aLeftSupMarks r).get idx).1
        (by rw [hsw idx]; exact leftSup_width_le r idx) (sw idx)) ++
      (List.ofFn fun idx => (rw_ idx).loc))
    SlotMatchesState false s (slotStateOf3 (leftRowEntryOf i r).s0 (leftRowEntryOf i r).s1 (leftRowEntryOf i r).s2 s) 0 w_full := by
  intro w_full
  have hpw := c9a_left_pieces_disjoint r rem hrem sp hsw sw ri rw_ (fun idx => (hrw idx).1)
  have hv := leftRowValidSpec_of i r
  set re := leftRowEntryOf i r
  have hs_lt : slotStateOf3 re.s0 re.s1 re.s2 s < numStates := by
    fin_cases s <;> [exact hv.hs0; exact hv.hs1; exact hv.hs2]
  have hs_w : 0 + stateWidthAt (slotStateOf3 re.s0 re.s1 re.s2 s) ≤ slotWidth s := by
    fin_cases s <;> dsimp only [slotStateOf3, slotWidth]
    · have := hv.hw0; omega
    · have := hv.hw1; omega
    · have := hv.hw2; omega
  obtain ⟨w_s, hw_s, hag_s⟩ :=
    remCode3_slot_agrees false re.s0 re.s1 re.s2 hv.hs0 hv.hs1 hv.hs2 hv.hw0 hv.hw1 hv.hw2 hv.hnc0 hv.hnc2
      hrem (agreesOn_mergePWList_of_mem hpw List.mem_cons_self) s hs_w
  apply (remCode_props false s (slotStateOf3 re.s0 re.s1 re.s2 s) hs_lt 0 hs_w).2.2.2 w_s hw_s w_full hag_s
  intro wm hmark hwm v hv_even
  have hcov := hv.hcov_left s
  rw [hmark] at hcov
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hcov
  rcases hcov with ⟨t, ht_mem, hts, hta⟩ | ⟨t, ht_mem, hts, htc⟩
  · rw [List.mem_iff_get] at ht_mem; rcases ht_mem with ⟨idx_raw, rfl⟩
    let idx : Fin (c9aLeftSupMarks r).length := idx_raw.cast (by simp [c9aLeftSupMarks, re])
    have hchk := hv.hsup_all _ (List.get_mem _ idx_raw)
    rcases hraw : re.leftSup.get idx_raw with ⟨s0, h0, a0⟩
    rw [hraw] at hchk hts hta
    dsimp only at hts hta
    obtain ⟨hs', _, hcase⟩ := checkSupTag_elim hchk
    have hget_sup : (c9aLeftSupMarks r).get idx = toSupTag (s0, h0, a0) := by
      rw [← hraw]; simp only [c9aLeftSupMarks, idx, List.get_eq_getElem, List.getElem_map]; rfl
    have hseq : ((c9aLeftSupMarks r).get idx).1 = s := by
      rw [hget_sup]; ext; simp [toSupTag, hts]
    have hreq_a : ((c9aLeftSupMarks r).get idx).2.2 = true := by
      rw [hget_sup]; simp [toSupTag, hta]
    have hsl_eq : (⟨s0, hs'⟩ : Slot) = s := Fin.ext hts
    have hweq : poolWidth (sp idx) = wm := by
      rw [hsw idx]
      rcases hcase with ⟨hh, _, _, _, hmk⟩ | ⟨hc_rng, _, _, hmk⟩
      · have h192 : h0 < 192 := by unfold numPolicies at hh; omega
        have hsrc_eq : ((c9aLeftSupMarks r).get idx).2.1 = .inl ⟨h0, h192⟩ := by
          rw [hget_sup]; simp [toSupTag, toSupSrc, h192]
        rw [hsrc_eq]; dsimp only [Sum.elim]
        exact (hmk wm (by rw [hsl_eq]; exact hmark)).2.symm
      · have hnot192 : ¬ (h0 < 192) := by omega
        have hmod : (h0 - 192) % numModeClasses = h0 - 192 := Nat.mod_eq_of_lt (by omega)
        have hsrc_eq : ((c9aLeftSupMarks r).get idx).2.1 = .inr ⟨h0 - 192, by omega⟩ := by
          rw [hget_sup]; simp only [toSupTag, toSupSrc, hnot192, ↓reduceDIte]; apply congrArg Sum.inr; exact Fin.ext hmod
        rw [hsrc_eq]; dsimp only [Sum.elim]
        exact (hmk wm (by rw [hsl_eq]; exact hmark)).2.symm
    have hsep_w : PWSeparated (sw idx) (fun p => some (v (p.1.cast hweq) p.2)) := by
      have hr := hrole idx; rw [hreq_a] at hr
      exact hr (fun g => v (g.cast hweq)) (by
        have : ∀ {w1 w2 : ℕ} (e : w1 = w2) (v : Fin w1 → Fin 5 → Fin 7),
            InEvenSet seedEven seedOdd v → InEvenSet seedEven seedOdd (fun g : Fin w2 => v (g.cast e.symm)) := by
          intro w1 w2 e v h; subst e; exact h
        exact this hweq.symm v hv_even)
    have hsep_p := pwSeparated_embedSlotPrefix false ((c9aLeftSupMarks r).get idx).1
      (by rw [hsw idx]; exact leftSup_width_le r idx) hsep_w
    have hm_piece : embedSlotPrefix false ((c9aLeftSupMarks r).get idx).1
        (by rw [hsw idx]; exact leftSup_width_le r idx) (sw idx) ∈
        rem :: (List.ofFn fun idx' => embedSlotPrefix false ((c9aLeftSupMarks r).get idx').1
          (by rw [hsw idx']; exact leftSup_width_le r idx') (sw idx')) ++
          (List.ofFn fun idx' => (rw_ idx').loc) :=
      List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨idx, rfl⟩))
    refine pwSeparated_of_agreesOn (agreesOn_mergePWList_of_mem hpw hm_piece) ?_ hsep_p
    intro c val hval
    cases c with
    | slot b' s' g j =>
      unfold embedSlotPrefix at hval; unfold embedSlotSlice
      split_ifs at hval with hcnd
      rcases hcnd with ⟨rfl, rfl, hglt⟩
      rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, hseq, Nat.zero_le _, by omega⟩)]
      simpa using hval
    | _ => simp [embedSlotPrefix] at hval
  · rw [List.mem_iff_get] at ht_mem; rcases ht_mem with ⟨idx_raw, rfl⟩
    let idx : Fin (c9aLeftReqCalls r).length := idx_raw.cast (by simp [c9aLeftReqCalls, re])
    have hchk := hv.hlreq_all _ (List.get_mem _ idx_raw)
    have hget_eq : (c9aLeftReqCalls r).get idx = toReqCall (re.leftReq.get idx_raw) := by
      simp only [c9aLeftReqCalls, idx, List.get_eq_getElem, List.getElem_map]; rfl
    have hsep_loc := ordReq_Q_sep_of_eq hget_eq hchk hts htc hmark hwm hv_even
      (ri idx) (rw_ idx) (hrw idx).1 (hrw idx).2
    have hm_piece : (rw_ idx).loc ∈
        rem :: (List.ofFn fun idx' => embedSlotPrefix false ((c9aLeftSupMarks r).get idx').1
          (by rw [hsw idx']; exact leftSup_width_le r idx') (sw idx')) ++
          (List.ofFn fun idx' => (rw_ idx').loc) :=
      List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨idx, rfl⟩))
    exact pwSeparated_of_agreesOn (agreesOn_mergePWList_of_mem hpw hm_piece) (agreesOn_refl _) hsep_loc

lemma right_merged_matches_state {j : Fin 5} (r : C9aRightRow j)
    (rem : PartialWord CopyCoord) (hrem : rem ∈ rightRowRemCode j r)
    (ri : ∀ idx : Fin (c9aRightReqCalls r).length, C9aReqInstr ((c9aRightReqCalls r).get idx).2.1)
    (rw_ : ∀ idx, JointWord (c9aReqParPools _ (ri idx)))
    (hrw : ∀ idx, rw_ idx ∈ c9aJointWords true ((c9aRightReqCalls r).get idx).1 _ (ri idx) ∧
            c9aJointKind true ((c9aRightReqCalls r).get idx).1 (rw_ idx) = ((c9aRightReqCalls r).get idx).2.2)
    (s : Slot) :
    let w_full := mergePWList (rem :: List.ofFn fun idx => (rw_ idx).loc)
    SlotMatchesState true s (slotStateOf3 (rightRowEntryOf j r).s0 (rightRowEntryOf j r).s1 (rightRowEntryOf j r).s2 s) 0 w_full := by
  intro w_full
  have hpw := c9a_right_pieces_disjoint r rem hrem ri rw_ (fun idx => (hrw idx).1)
  have hv := rightRowValidSpec_of j r
  set re := rightRowEntryOf j r
  have hs_lt : slotStateOf3 re.s0 re.s1 re.s2 s < numStates := by
    fin_cases s <;> [exact hv.hs0; exact hv.hs1; exact hv.hs2]
  have hs_w : 0 + stateWidthAt (slotStateOf3 re.s0 re.s1 re.s2 s) ≤ slotWidth s := by
    fin_cases s <;> dsimp only [slotStateOf3, slotWidth]
    · have := hv.hw0; omega
    · have := hv.hw1; omega
    · have := hv.hw2; omega
  obtain ⟨w_s, hw_s, hag_s⟩ :=
    remCode3_slot_agrees true re.s0 re.s1 re.s2 hv.hs0 hv.hs1 hv.hs2 hv.hw0 hv.hw1 hv.hw2 hv.hnc0 hv.hnc2
      hrem (agreesOn_mergePWList_of_mem hpw List.mem_cons_self) s hs_w
  apply (remCode_props true s (slotStateOf3 re.s0 re.s1 re.s2 s) hs_lt 0 hs_w).2.2.2 w_s hw_s w_full hag_s
  intro wm hmark hwm v hv_even
  have hcov := hv.hcov_right s
  rw [hmark] at hcov
  have hr_ok := hv.hrreq_ok
  have hord_case : ∀ (idx_raw : Fin re.rightReq.length),
      checkOrdReqTag re.s0 re.s1 re.s2 (re.rightReq.get idx_raw) = true →
      (re.rightReq.get idx_raw).1 = s.val →
      (re.rightReq.get idx_raw).2.2 = 1 →
      PWSeparated w_full (embedSlotSlice true s 0 hwm (fun p => some (v p.1 p.2))) := by
    intro idx_raw hchk hts htc
    let idx : Fin (c9aRightReqCalls r).length := idx_raw.cast (by simp [c9aRightReqCalls, re])
    have hget_eq : (c9aRightReqCalls r).get idx = toReqCall (re.rightReq.get idx_raw) := by
      simp only [c9aRightReqCalls, idx, List.get_eq_getElem, List.getElem_map]; rfl
    have hsep_loc := ordReq_Q_sep_of_eq hget_eq hchk hts htc hmark hwm hv_even
      (ri idx) (rw_ idx) (hrw idx).1 (hrw idx).2
    have hm_piece : (rw_ idx).loc ∈ rem :: List.ofFn fun idx' => (rw_ idx').loc :=
      List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨idx, rfl⟩)
    exact pwSeparated_of_agreesOn (agreesOn_mergePWList_of_mem hpw hm_piece) (agreesOn_refl _) hsep_loc
  cases hrr : re.rightReq with
  | nil => rw [hrr] at hcov; simp at hcov
  | cons t1 rest =>
    cases rest with
    | nil =>
      rw [hrr] at hcov hr_ok
      rcases t1 with ⟨sA, h, kind⟩
      by_cases hge : h ≥ numPolicies
      · simp only [hge, ↓reduceIte] at hcov hr_ok
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcov
        let idx : Fin (c9aRightReqCalls r).length := ⟨0, by simp [c9aRightReqCalls, re, hrr]⟩
        have hget0 : (c9aRightReqCalls r).get idx = toReqCall (sA, h, kind) := by
          simp [c9aRightReqCalls, re, hrr, idx]
        have hsep := cplReq_Q_sep_of_eq hget0 hr_ok hmark hwm hcov hv_even
          (ri idx) (rw_ idx) (hrw idx).1 (hrw idx).2
        have hm_piece : (rw_ idx).loc ∈ rem :: List.ofFn fun idx' => (rw_ idx').loc :=
          List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨idx, rfl⟩)
        exact pwSeparated_of_agreesOn (agreesOn_mergePWList_of_mem hpw hm_piece) (agreesOn_refl _) hsep
      · simp only [hge, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hcov hr_ok
        exact hord_case ⟨0, by simp [hrr]⟩ (by simpa [hrr] using hr_ok)
          (by simpa [hrr] using hcov.1) (by simpa [hrr] using hcov.2)
    | cons t2 rest2 =>
      rw [hrr] at hcov hr_ok
      rw [List.any_eq_true] at hcov
      rcases hcov with ⟨t, ht_mem, hcond⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have hmem' : t ∈ re.rightReq := by rw [hrr]; exact ht_mem
      rw [List.mem_iff_get] at hmem'
      rcases hmem' with ⟨idx_raw, hget⟩
      have hchk := List.all_eq_true.mp hr_ok t ht_mem
      rw [← hget] at hchk hcond
      exact hord_case idx_raw hchk hcond.1 hcond.2

/-- **Master Left Comparison Theorem (`BilateralSystem.left_comparison`, mode-aware)**! -/
theorem c9a_left_comparison {i₁ i₂ : Fin 5} (r₁ : C9aLeftRow i₁) (r₂ : C9aLeftRow i₂)
    (hpair : (i₁ = i₂ ∧ HEq r₁ r₂ → False) ∧ (i₁ = i₂ ∨ blockEdge i₁ i₂ = true) ∧
      modeCompatible (c9aLeftModeCond r₁) (c9aLeftModeCond r₂)) :
    HasRequestWitness (c9aLeftReqCalls r₁) (c9aLeftReqCalls r₂) ∨
    HasSupplyWitness (c9aLeftSupMarks r₁) (c9aLeftSupMarks r₂) ∨
    (∀ (rem₁ : PartialWord CopyCoord), rem₁ ∈ leftRowRemCode i₁ r₁ →
     ∀ (rem₂ : PartialWord CopyCoord), rem₂ ∈ leftRowRemCode i₂ r₂ →
     ∀ (sp₁ : Fin (c9aLeftSupMarks r₁).length → Pool)
       (hsw₁ : ∀ idx, poolWidth (sp₁ idx) = Sum.elim c9aSupPolWidth c9aModeWidth ((c9aLeftSupMarks r₁).get idx).2.1)
       (sw₁ : ∀ idx, Word5 (poolWidth (sp₁ idx))),
       (∀ idx, c9aHasRole (sp₁ idx) ((c9aLeftSupMarks r₁).get idx).2.2 (sw₁ idx)) →
     ∀ (sp₂ : Fin (c9aLeftSupMarks r₂).length → Pool)
       (hsw₂ : ∀ idx, poolWidth (sp₂ idx) = Sum.elim c9aSupPolWidth c9aModeWidth ((c9aLeftSupMarks r₂).get idx).2.1)
       (sw₂ : ∀ idx, Word5 (poolWidth (sp₂ idx))),
       (∀ idx, c9aHasRole (sp₂ idx) ((c9aLeftSupMarks r₂).get idx).2.2 (sw₂ idx)) →
     ∀ (ri₁ : ∀ idx : Fin (c9aLeftReqCalls r₁).length, C9aReqInstr ((c9aLeftReqCalls r₁).get idx).2.1)
       (rw₁ : ∀ idx, JointWord (c9aReqParPools _ (ri₁ idx))),
       (∀ idx, rw₁ idx ∈ c9aJointWords false ((c9aLeftReqCalls r₁).get idx).1 _ (ri₁ idx) ∧
               c9aJointKind false ((c9aLeftReqCalls r₁).get idx).1 (rw₁ idx) = ((c9aLeftReqCalls r₁).get idx).2.2) →
     ∀ (ri₂ : ∀ idx : Fin (c9aLeftReqCalls r₂).length, C9aReqInstr ((c9aLeftReqCalls r₂).get idx).2.1)
       (rw₂ : ∀ idx, JointWord (c9aReqParPools _ (ri₂ idx))),
       (∀ idx, rw₂ idx ∈ c9aJointWords false ((c9aLeftReqCalls r₂).get idx).1 _ (ri₂ idx) ∧
               c9aJointKind false ((c9aLeftReqCalls r₂).get idx).1 (rw₂ idx) = ((c9aLeftReqCalls r₂).get idx).2.2) →
     PWSeparated
       (mergePWList (rem₁ ::
         (List.ofFn fun idx => embedSlotPrefix false ((c9aLeftSupMarks r₁).get idx).1
           (by rw [hsw₁ idx]; exact leftSup_width_le r₁ idx) (sw₁ idx)) ++
         (List.ofFn fun idx => (rw₁ idx).loc)))
       (mergePWList (rem₂ ::
         (List.ofFn fun idx => embedSlotPrefix false ((c9aLeftSupMarks r₂).get idx).1
           (by rw [hsw₂ idx]; exact leftSup_width_le r₂ idx) (sw₂ idx)) ++
         (List.ofFn fun idx => (rw₂ idx).loc)))) := by
  have hne : (leftRowEntryOf i₁ r₁).rowId ≠ (leftRowEntryOf i₂ r₂).rowId :=
    fun e => hpair.1 ((leftRowId_eq_iff i₁ i₂ r₁ r₂).mp e)
  have hv1 := leftRowValidSpec_of i₁ r₁
  have hv2 := leftRowValidSpec_of i₂ r₂
  have hm1_le : (leftRowEntryOf i₁ r₁).modeKind ≤ 2 * numModeClasses := by
    have h := hv1.hmode_shape; unfold checkModeShape at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
  have hm2_le : (leftRowEntryOf i₂ r₂).modeKind ≤ 2 * numModeClasses := by
    have h := hv2.hmode_shape; unfold checkModeShape at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
  have hbounds_sup : ∀ (b : Fin 5) (r : C9aLeftRow b),
      ∀ t ∈ (leftRowEntryOf b r).leftSup, t.1 < 3 ∧ t.2.2 < 2 := by
    rintro b r ⟨s, h, a⟩ ht
    obtain ⟨hs, ha, _⟩ := checkSupTag_elim ((leftRowValidSpec_of b r).hsup_all _ ht)
    exact ⟨hs, ha⟩
  have hbounds_req : ∀ (b : Fin 5) (r : C9aLeftRow b),
      ∀ t ∈ (leftRowEntryOf b r).leftReq, t.1 < 3 ∧ t.2.1 < 192 ∧ t.2.2 < 3 := by
    rintro b r ⟨s, h, c⟩ ht
    obtain ⟨hs, hh, _, hc, _⟩ := checkOrdReqTag_elim ((leftRowValidSpec_of b r).hlreq_all _ ht)
    dsimp only; unfold numPolicies at hh; exact ⟨hs, by omega, by omega⟩
  rcases left_trie_pair_verdict r₁ r₂ hne hpair.2.1 with hmi | hd0 | hd1 | hd2 | hreqw | hsupw
  · exact absurd hpair.2.2 (not_modeCompatible_of_modeIncompatB hm1_le hm2_le hmi)
  · right; right
    intro rem₁ hrem₁ rem₂ hrem₂ sp₁ hsw₁ sw₁ hr₁ sp₂ hsw₂ sw₂ hr₂ ri₁ rw₁ hrw₁ ri₂ rw₂ hrw₂
    exact disjBit_sound _ _ _ rfl hd0 false ⟨0, by omega⟩ 0
      (by show 0 + _ ≤ 7; have := hv1.hw0; omega)
      (left_merged_matches_state r₁ rem₁ hrem₁ sp₁ hsw₁ sw₁ hr₁ ri₁ rw₁ hrw₁ ⟨0, by omega⟩)
      (left_merged_matches_state r₂ rem₂ hrem₂ sp₂ hsw₂ sw₂ hr₂ ri₂ rw₂ hrw₂ ⟨0, by omega⟩)
  · right; right
    intro rem₁ hrem₁ rem₂ hrem₂ sp₁ hsw₁ sw₁ hr₁ sp₂ hsw₂ sw₂ hr₂ ri₁ rw₁ hrw₁ ri₂ rw₂ hrw₂
    exact disjBit_sound _ _ _ rfl hd1 false ⟨1, by omega⟩ 0
      (by show 0 + _ ≤ 13; have := hv1.hw1; omega)
      (left_merged_matches_state r₁ rem₁ hrem₁ sp₁ hsw₁ sw₁ hr₁ ri₁ rw₁ hrw₁ ⟨1, by omega⟩)
      (left_merged_matches_state r₂ rem₂ hrem₂ sp₂ hsw₂ sw₂ hr₂ ri₂ rw₂ hrw₂ ⟨1, by omega⟩)
  · right; right
    intro rem₁ hrem₁ rem₂ hrem₂ sp₁ hsw₁ sw₁ hr₁ sp₂ hsw₂ sw₂ hr₂ ri₁ rw₁ hrw₁ ri₂ rw₂ hrw₂
    exact disjBit_sound _ _ _ rfl hd2 false ⟨2, by omega⟩ 0
      (by show 0 + _ ≤ 10; have := hv1.hw2; omega)
      (left_merged_matches_state r₁ rem₁ hrem₁ sp₁ hsw₁ sw₁ hr₁ ri₁ rw₁ hrw₁ ⟨2, by omega⟩)
      (left_merged_matches_state r₂ rem₂ hrem₂ sp₂ hsw₂ sw₂ hr₂ ri₂ rw₂ hrw₂ ⟨2, by omega⟩)
  · left; exact hasReqWitnessB_sound (hbounds_req i₁ r₁) (hbounds_req i₂ r₂) hreqw
  · right; left; exact hasSupWitnessB_sound _ _ (hbounds_sup i₁ r₁) (hbounds_sup i₂ r₂) hsupw

/-- **Master Right Comparison Theorem (`BilateralSystem.right_comparison`)**! -/
theorem c9a_right_comparison {j₁ j₂ : Fin 5} (r₁ : C9aRightRow j₁) (r₂ : C9aRightRow j₂)
    (hpair : (j₁ = j₂ ∧ HEq r₁ r₂ → False) ∧ (j₁ = j₂ ∨ blockEdge j₁ j₂ = true)) :
    HasRequestWitness (c9aRightReqCalls r₁) (c9aRightReqCalls r₂) ∨
    (∀ (rem₁ : PartialWord CopyCoord), rem₁ ∈ rightRowRemCode j₁ r₁ →
     ∀ (rem₂ : PartialWord CopyCoord), rem₂ ∈ rightRowRemCode j₂ r₂ →
     ∀ (ri₁ : ∀ idx : Fin (c9aRightReqCalls r₁).length, C9aReqInstr ((c9aRightReqCalls r₁).get idx).2.1)
       (rw₁ : ∀ idx, JointWord (c9aReqParPools _ (ri₁ idx))),
       (∀ idx, rw₁ idx ∈ c9aJointWords true ((c9aRightReqCalls r₁).get idx).1 _ (ri₁ idx) ∧
               c9aJointKind true ((c9aRightReqCalls r₁).get idx).1 (rw₁ idx) = ((c9aRightReqCalls r₁).get idx).2.2) →
     ∀ (ri₂ : ∀ idx : Fin (c9aRightReqCalls r₂).length, C9aReqInstr ((c9aRightReqCalls r₂).get idx).2.1)
       (rw₂ : ∀ idx, JointWord (c9aReqParPools _ (ri₂ idx))),
       (∀ idx, rw₂ idx ∈ c9aJointWords true ((c9aRightReqCalls r₂).get idx).1 _ (ri₂ idx) ∧
               c9aJointKind true ((c9aRightReqCalls r₂).get idx).1 (rw₂ idx) = ((c9aRightReqCalls r₂).get idx).2.2) →
     PWSeparated
       (mergePWList (rem₁ :: List.ofFn fun idx => (rw₁ idx).loc))
       (mergePWList (rem₂ :: List.ofFn fun idx => (rw₂ idx).loc))) := by
  have hne : (rightRowEntryOf j₁ r₁).rowId ≠ (rightRowEntryOf j₂ r₂).rowId :=
    fun e => hpair.1 ((rightRowId_eq_iff j₁ j₂ r₁ r₂).mp e)
  have hbounds_req : ∀ (b : Fin 5) (r : C9aRightRow b),
      ∀ t ∈ (rightRowEntryOf b r).rightReq, t.1 < 3 ∧ t.2.1 < 192 ∧ t.2.2 < 3 := by
    rintro b r ⟨s, h, c⟩ ht
    have hr_ok := (rightRowValidSpec_of b r).hrreq_ok
    cases hrr : (rightRowEntryOf b r).rightReq with
    | nil => rw [hrr] at ht; cases ht
    | cons t1 rest =>
      cases rest with
      | nil =>
        rw [hrr] at ht hr_ok; simp only [List.mem_singleton] at ht; subst ht
        by_cases hge : h ≥ numPolicies
        · simp only [hge, ↓reduceIte] at hr_ok
          obtain ⟨hh, hsA, hk3, _⟩ := checkCplReqTag_elim hr_ok
          have hcp := policies_and_couplings_ok; unfold checkPoliciesAndCouplings at hcp
          simp only [Bool.and_eq_true] at hcp
          have hci := List.all_eq_true.mp hcp.2 (h - numPolicies)
            (List.mem_range.mpr (by unfold numPolicies at hh ⊢; unfold numActivePols at hh; unfold numCouplings; omega))
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hci
          have hlt3 : s < 3 := by rcases hci.1.1.1.1.1.1.1.1.1.1.1.2 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
          dsimp only; unfold numActivePols at hh; exact ⟨hlt3, by omega, hk3⟩
        · simp only [hge, ↓reduceIte] at hr_ok
          obtain ⟨hs, hh, _, hc, _⟩ := checkOrdReqTag_elim hr_ok
          dsimp only; unfold numPolicies at hh; exact ⟨hs, by omega, by omega⟩
      | cons t2 rest2 =>
        rw [hrr] at ht hr_ok
        obtain ⟨hs, hh, _, hc, _⟩ := checkOrdReqTag_elim (List.all_eq_true.mp hr_ok _ ht)
        dsimp only; unfold numPolicies at hh; exact ⟨hs, by omega, by omega⟩
  have hv1 := rightRowValidSpec_of j₁ r₁
  rcases right_trie_pair_verdict r₁ r₂ hne hpair.2 with hd0 | hd1 | hd2 | hreqw
  · right
    intro rem₁ hrem₁ rem₂ hrem₂ ri₁ rw₁ hrw₁ ri₂ rw₂ hrw₂
    exact disjBit_sound _ _ _ rfl hd0 true ⟨0, by omega⟩ 0
      (by show 0 + _ ≤ 7; have := hv1.hw0; omega)
      (right_merged_matches_state r₁ rem₁ hrem₁ ri₁ rw₁ hrw₁ ⟨0, by omega⟩)
      (right_merged_matches_state r₂ rem₂ hrem₂ ri₂ rw₂ hrw₂ ⟨0, by omega⟩)
  · right
    intro rem₁ hrem₁ rem₂ hrem₂ ri₁ rw₁ hrw₁ ri₂ rw₂ hrw₂
    exact disjBit_sound _ _ _ rfl hd1 true ⟨1, by omega⟩ 0
      (by show 0 + _ ≤ 13; have := hv1.hw1; omega)
      (right_merged_matches_state r₁ rem₁ hrem₁ ri₁ rw₁ hrw₁ ⟨1, by omega⟩)
      (right_merged_matches_state r₂ rem₂ hrem₂ ri₂ rw₂ hrw₂ ⟨1, by omega⟩)
  · right
    intro rem₁ hrem₁ rem₂ hrem₂ ri₁ rw₁ hrw₁ ri₂ rw₂ hrw₂
    exact disjBit_sound _ _ _ rfl hd2 true ⟨2, by omega⟩ 0
      (by show 0 + _ ≤ 10; have := hv1.hw2; omega)
      (right_merged_matches_state r₁ rem₁ hrem₁ ri₁ rw₁ hrw₁ ⟨2, by omega⟩)
      (right_merged_matches_state r₂ rem₂ hrem₂ ri₂ rw₂ hrw₂ ⟨2, by omega⟩)
  · left; exact hasReqWitnessB_sound (hbounds_req j₁ r₁) (hbounds_req j₂ r₂) hreqw

end C9aShannon.Blocks
