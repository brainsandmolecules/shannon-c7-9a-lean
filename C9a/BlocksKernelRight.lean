module

public import C9a.GrammarData
public import C9a.BlocksData
public import C9a.BlockTrieDataRight

@[expose] public section

namespace C9aShannon.BlocksKernelRight

open C9aShannon C9aShannon.FastLookup C9aShannon.GrammarData
open C9aShannon.BlocksData C9aShannon.BlockTrieDataRight

/-!
# Pillar 5a (Right): Pure Kernel Verification of All 6,155 Right Block Rows & 10 Pairwise State Tries
-/

def checkRightRowIdsUnique : Bool :=
  (allRightBlockRows.size == 5) &&
  let flat := rightBlockRows0.toList ++ rightBlockRows1.toList ++ rightBlockRows2.toList ++
              rightBlockRows3.toList ++ rightBlockRows4.toList
  (flat.map RightRowEntry.rowId == List.range flat.length)

theorem right_row_ids_unique_ok : checkRightRowIdsUnique = true := by decide +kernel

def listTripleEqBR : List (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool
  | [], [] => true
  | (a1, b1, c1) :: xs, (a2, b2, c2) :: ys =>
    match Nat.beq a1 a2 with
    | true =>
      match Nat.beq b1 b2 with
      | true =>
        match Nat.beq c1 c2 with
        | true => listTripleEqBR xs ys
        | false => false
      | false => false
    | false => false
  | _, _ => false

def rightRowEntryEqB (a b : RightRowEntry) : Bool :=
  Nat.beq a.rowId b.rowId && Nat.beq a.s0 b.s0 && Nat.beq a.s1 b.s1 && Nat.beq a.s2 b.s2 &&
  listTripleEqBR a.rightReq b.rightReq

def listHasS2R (s2 : Nat) (r : RightRowEntry) : List (Nat × RightRowEntry) → Bool
  | [] => false
  | (k, r') :: rest =>
    match Nat.beq k s2 with
    | true =>
      match rightRowEntryEqB r' r with
      | true => true
      | false => listHasS2R s2 r rest
    | false => listHasS2R s2 r rest

def listHasS1R (s1 s2 : Nat) (r : RightRowEntry) : List (Nat × List (Nat × RightRowEntry)) → Bool
  | [] => false
  | (k, m2) :: rest =>
    match Nat.beq k s1 with
    | true => listHasS2R s2 r m2
    | false => listHasS1R s1 s2 r rest

def trieHasRightRowGo (s0 s1 s2 : Nat) (r : RightRowEntry) : RightBlockTrie → Bool
  | [] => false
  | (k, m1) :: rest =>
    match Nat.beq k s0 with
    | true => listHasS1R s1 s2 r m1
    | false => trieHasRightRowGo s0 s1 s2 r rest

def checkRightBlockRowsInTrie (t : RightBlockTrie) : List RightRowEntry → Bool
  | [] => true
  | r :: rs =>
    match trieHasRightRowGo r.s0 r.s1 r.s2 r t with
    | true => checkRightBlockRowsInTrie t rs
    | false => false

theorem rightRows_in_trie_0 : checkRightBlockRowsInTrie rightBlockTrie0 rightBlockRows0.toList = true := by decide +kernel
theorem rightRows_in_trie_1 : checkRightBlockRowsInTrie rightBlockTrie1 rightBlockRows1.toList = true := by decide +kernel
theorem rightRows_in_trie_2 : checkRightBlockRowsInTrie rightBlockTrie2 rightBlockRows2.toList = true := by decide +kernel
theorem rightRows_in_trie_3 : checkRightBlockRowsInTrie rightBlockTrie3 rightBlockRows3.toList = true := by decide +kernel
theorem rightRows_in_trie_4 : checkRightBlockRowsInTrie rightBlockTrie4 rightBlockRows4.toList = true := by decide +kernel

def hasReqB2R (s1 g1 c1 : Nat) : List (Nat × Nat × Nat) → Bool
  | [] => false
  | (s2, g2, c2) :: rest =>
    match Nat.beq s1 s2 with
    | true =>
      match Nat.beq g1 g2 with
      | true =>
        match Nat.beq c1 c2 with
        | true => hasReqB2R s1 g1 c1 rest
        | false => true
      | false => hasReqB2R s1 g1 c1 rest
    | false => hasReqB2R s1 g1 c1 rest

def hasReqBR : List (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool
  | [], _ => false
  | (s1, g1, c1) :: rest, r2 =>
    match hasReqB2R s1 g1 c1 r2 with
    | true => true
    | false => hasReqBR rest r2

def checkRM2b (mask2 : Nat) (ra : RightRowEntry) : List (Nat × RightRowEntry) → Bool
  | [] => true
  | (s2b, rb) :: rest =>
    match Nat.beq ra.rowId rb.rowId with
    | true => checkRM2b mask2 ra rest
    | false =>
      match FastLookup.fastBit mask2 s2b with
      | true => checkRM2b mask2 ra rest
      | false =>
        match hasReqBR ra.rightReq rb.rightReq with
        | true => checkRM2b mask2 ra rest
        | false => false

def checkRM2a (m2b : List (Nat × RightRowEntry)) : List (Nat × RightRowEntry) → Bool
  | [] => true
  | (s2a, ra) :: rest =>
    match checkRM2b (disjMaskAt s2a) ra m2b with
    | true => checkRM2a m2b rest
    | false => false

def checkRM1b (mask1 : Nat) (m2a : List (Nat × RightRowEntry)) : List (Nat × List (Nat × RightRowEntry)) → Bool
  | [] => true
  | (s1b, m2b) :: rest =>
    match FastLookup.fastBit mask1 s1b with
    | true => checkRM1b mask1 m2a rest
    | false =>
      match checkRM2a m2b m2a with
      | true => checkRM1b mask1 m2a rest
      | false => false

def checkRM1a (m1b : List (Nat × List (Nat × RightRowEntry))) : List (Nat × List (Nat × RightRowEntry)) → Bool
  | [] => true
  | (s1a, m2a) :: rest =>
    match checkRM1b (disjMaskAt s1a) m2a m1b with
    | true => checkRM1a m1b rest
    | false => false

def checkRM0b (mask0 : Nat) (m1a : List (Nat × List (Nat × RightRowEntry))) : RightBlockTrie → Bool
  | [] => true
  | (s0b, m1b) :: rest =>
    match FastLookup.fastBit mask0 s0b with
    | true => checkRM0b mask0 m1a rest
    | false =>
      match checkRM1a m1b m1a with
      | true => checkRM0b mask0 m1a rest
      | false => false

def checkRightTrieDirect (t2 : RightBlockTrie) : RightBlockTrie → Bool
  | [] => true
  | (s0a, m1a) :: rest =>
    match checkRM0b (disjMaskAt s0a) m1a t2 with
    | true => checkRightTrieDirect t2 rest
    | false => false

def checkRightTrieSelf : RightBlockTrie → Bool
  | [] => true
  | (s0a, m1a) :: rest =>
    match checkRM0b (disjMaskAt s0a) m1a ((s0a, m1a) :: rest) with
    | true => checkRightTrieSelf rest
    | false => false

theorem rightTriePair_00 : checkRightTrieSelf rightBlockTrie0 = true := by decide +kernel
theorem rightTriePair_01 : checkRightTrieDirect rightBlockTrie1 rightBlockTrie0 = true := by decide +kernel
theorem rightTriePair_03 : checkRightTrieDirect rightBlockTrie3 rightBlockTrie0 = true := by decide +kernel
theorem rightTriePair_11 : checkRightTrieSelf rightBlockTrie1 = true := by decide +kernel
theorem rightTriePair_14 : checkRightTrieDirect rightBlockTrie4 rightBlockTrie1 = true := by decide +kernel
theorem rightTriePair_22 : checkRightTrieSelf rightBlockTrie2 = true := by decide +kernel
theorem rightTriePair_23 : checkRightTrieDirect rightBlockTrie3 rightBlockTrie2 = true := by decide +kernel
theorem rightTriePair_24 : checkRightTrieDirect rightBlockTrie4 rightBlockTrie2 = true := by decide +kernel
theorem rightTriePair_33 : checkRightTrieSelf rightBlockTrie3 = true := by decide +kernel
theorem rightTriePair_44 : checkRightTrieSelf rightBlockTrie4 = true := by decide +kernel

end C9aShannon.BlocksKernelRight
