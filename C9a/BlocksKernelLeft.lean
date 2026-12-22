module

public import C9a.GrammarData
public import C9a.BlocksData
public import C9a.BlockTrieDataLeft

@[expose] public section

namespace C9aShannon.BlocksKernelLeft

open C9aShannon C9aShannon.FastLookup C9aShannon.GrammarData
open C9aShannon.BlocksData C9aShannon.BlockTrieDataLeft

/-!
# Pillar 5a (Left): Pure Kernel Verification of All 6,809 Left Block Rows & 10 Pairwise State Tries
-/

def checkLeftRowIdsUnique : Bool :=
  (allLeftBlockRows.size == 5) &&
  let flat := leftBlockRows0.toList ++ leftBlockRows1.toList ++ leftBlockRows2.toList ++
              leftBlockRows3.toList ++ leftBlockRows4.toList
  (flat.map LeftRowEntry.rowId == List.range flat.length)

theorem left_row_ids_unique_ok : checkLeftRowIdsUnique = true := by decide +kernel

def listTripleEqB : List (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool
  | [], [] => true
  | (a1, b1, c1) :: xs, (a2, b2, c2) :: ys =>
    match Nat.beq a1 a2 with
    | true =>
      match Nat.beq b1 b2 with
      | true =>
        match Nat.beq c1 c2 with
        | true => listTripleEqB xs ys
        | false => false
      | false => false
    | false => false
  | _, _ => false

def leftRowEntryEqB (a b : LeftRowEntry) : Bool :=
  Nat.beq a.rowId b.rowId && Nat.beq a.s0 b.s0 && Nat.beq a.s1 b.s1 && Nat.beq a.s2 b.s2 &&
  Nat.beq a.modeKind b.modeKind &&
  listTripleEqB a.leftSup b.leftSup && listTripleEqB a.leftReq b.leftReq

def listHasS2L (s2 : Nat) (r : LeftRowEntry) : List (Nat × LeftRowEntry) → Bool
  | [] => false
  | (k, r') :: rest =>
    match Nat.beq k s2 with
    | true =>
      match leftRowEntryEqB r' r with
      | true => true
      | false => listHasS2L s2 r rest
    | false => listHasS2L s2 r rest

def listHasS1L (s1 s2 : Nat) (r : LeftRowEntry) : List (Nat × List (Nat × LeftRowEntry)) → Bool
  | [] => false
  | (k, m2) :: rest =>
    match Nat.beq k s1 with
    | true => listHasS2L s2 r m2
    | false => listHasS1L s1 s2 r rest

def trieHasLeftRowGo (s0 s1 s2 : Nat) (r : LeftRowEntry) : LeftBlockTrie → Bool
  | [] => false
  | (k, m1) :: rest =>
    match Nat.beq k s0 with
    | true => listHasS1L s1 s2 r m1
    | false => trieHasLeftRowGo s0 s1 s2 r rest

def checkLeftBlockRowsInTrie (t : LeftBlockTrie) : List LeftRowEntry → Bool
  | [] => true
  | r :: rs =>
    match trieHasLeftRowGo r.s0 r.s1 r.s2 r t with
    | true => checkLeftBlockRowsInTrie t rs
    | false => false

theorem leftRows_in_trie_0 : checkLeftBlockRowsInTrie leftBlockTrie0 leftBlockRows0.toList = true := by decide +kernel
theorem leftRows_in_trie_1 : checkLeftBlockRowsInTrie leftBlockTrie1 leftBlockRows1.toList = true := by decide +kernel
theorem leftRows_in_trie_2 : checkLeftBlockRowsInTrie leftBlockTrie2 leftBlockRows2.toList = true := by decide +kernel
theorem leftRows_in_trie_3 : checkLeftBlockRowsInTrie leftBlockTrie3 leftBlockRows3.toList = true := by decide +kernel
theorem leftRows_in_trie_4 : checkLeftBlockRowsInTrie leftBlockTrie4 leftBlockRows4.toList = true := by decide +kernel

/-- Direct-primitive mode incompatibility check (`off c` vs `on c` for same class `c`). -/
def modeIncompatB (m1 m2 : Nat) : Bool :=
  match Nat.beq m1 0 with
  | true => false
  | false =>
    match Nat.beq m2 0 with
    | true => false
    | false =>
      let x1 := Nat.sub m1 1
      let x2 := Nat.sub m2 1
      match Nat.beq (Nat.div x1 2) (Nat.div x2 2) with
      | false => false
      | true =>
        match Nat.beq (Nat.mod x1 2) (Nat.mod x2 2) with
        | true => false
        | false => true

def hasReqB2 (s1 g1 c1 : Nat) : List (Nat × Nat × Nat) → Bool
  | [] => false
  | (s2, g2, c2) :: rest =>
    match Nat.beq s1 s2 with
    | true =>
      match Nat.beq g1 g2 with
      | true =>
        match Nat.beq c1 c2 with
        | true => hasReqB2 s1 g1 c1 rest
        | false => true
      | false => hasReqB2 s1 g1 c1 rest
    | false => hasReqB2 s1 g1 c1 rest

def hasReqB : List (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool
  | [], _ => false
  | (s1, g1, c1) :: rest, r2 =>
    match hasReqB2 s1 g1 c1 r2 with
    | true => true
    | false => hasReqB rest r2

def hasSupB : List (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool
  | [], _ => false
  | _, [] => false
  | (s1, g1, a1) :: t1, (s2, g2, a2) :: t2 =>
    match Nat.beq s1 s2 with
    | true =>
      match Nat.beq g1 g2 with
      | true =>
        match Nat.beq a1 a2 with
        | true => hasSupB t1 t2
        | false => true
      | false => false
    | false => false

def checkLM2b (mask2 : Nat) (ra : LeftRowEntry) : List (Nat × LeftRowEntry) → Bool
  | [] => true
  | (s2b, rb) :: rest =>
    match Nat.beq ra.rowId rb.rowId with
    | true => checkLM2b mask2 ra rest
    | false =>
      match modeIncompatB ra.modeKind rb.modeKind with
      | true => checkLM2b mask2 ra rest
      | false =>
        match FastLookup.fastBit mask2 s2b with
        | true => checkLM2b mask2 ra rest
        | false =>
          match hasReqB ra.leftReq rb.leftReq with
          | true => checkLM2b mask2 ra rest
          | false =>
            match hasSupB ra.leftSup rb.leftSup with
            | true => checkLM2b mask2 ra rest
            | false => false

def checkLM2a (m2b : List (Nat × LeftRowEntry)) : List (Nat × LeftRowEntry) → Bool
  | [] => true
  | (s2a, ra) :: rest =>
    match checkLM2b (disjMaskAt s2a) ra m2b with
    | true => checkLM2a m2b rest
    | false => false

def checkLM1b (mask1 : Nat) (m2a : List (Nat × LeftRowEntry)) : List (Nat × List (Nat × LeftRowEntry)) → Bool
  | [] => true
  | (s1b, m2b) :: rest =>
    match FastLookup.fastBit mask1 s1b with
    | true => checkLM1b mask1 m2a rest
    | false =>
      match checkLM2a m2b m2a with
      | true => checkLM1b mask1 m2a rest
      | false => false

def checkLM1a (m1b : List (Nat × List (Nat × LeftRowEntry))) : List (Nat × List (Nat × LeftRowEntry)) → Bool
  | [] => true
  | (s1a, m2a) :: rest =>
    match checkLM1b (disjMaskAt s1a) m2a m1b with
    | true => checkLM1a m1b rest
    | false => false

def checkLM0b (mask0 : Nat) (m1a : List (Nat × List (Nat × LeftRowEntry))) : LeftBlockTrie → Bool
  | [] => true
  | (s0b, m1b) :: rest =>
    match FastLookup.fastBit mask0 s0b with
    | true => checkLM0b mask0 m1a rest
    | false =>
      match checkLM1a m1b m1a with
      | true => checkLM0b mask0 m1a rest
      | false => false

def checkLeftTrieDirect (t2 : LeftBlockTrie) : LeftBlockTrie → Bool
  | [] => true
  | (s0a, m1a) :: rest =>
    match checkLM0b (disjMaskAt s0a) m1a t2 with
    | true => checkLeftTrieDirect t2 rest
    | false => false

def checkLeftTrieSelf : LeftBlockTrie → Bool
  | [] => true
  | (s0a, m1a) :: rest =>
    match checkLM0b (disjMaskAt s0a) m1a ((s0a, m1a) :: rest) with
    | true => checkLeftTrieSelf rest
    | false => false

theorem leftTriePair_00 : checkLeftTrieSelf leftBlockTrie0 = true := by decide +kernel
theorem leftTriePair_01 : checkLeftTrieDirect leftBlockTrie1 leftBlockTrie0 = true := by decide +kernel
theorem leftTriePair_03 : checkLeftTrieDirect leftBlockTrie3 leftBlockTrie0 = true := by decide +kernel
theorem leftTriePair_11 : checkLeftTrieSelf leftBlockTrie1 = true := by decide +kernel
theorem leftTriePair_14 : checkLeftTrieDirect leftBlockTrie4 leftBlockTrie1 = true := by decide +kernel
theorem leftTriePair_22 : checkLeftTrieSelf leftBlockTrie2 = true := by decide +kernel
theorem leftTriePair_23 : checkLeftTrieDirect leftBlockTrie3 leftBlockTrie2 = true := by decide +kernel
theorem leftTriePair_24 : checkLeftTrieDirect leftBlockTrie4 leftBlockTrie2 = true := by decide +kernel
theorem leftTriePair_33 : checkLeftTrieSelf leftBlockTrie3 = true := by decide +kernel
theorem leftTriePair_44 : checkLeftTrieSelf leftBlockTrie4 = true := by decide +kernel

end C9aShannon.BlocksKernelLeft
