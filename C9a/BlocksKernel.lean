module

public import C9a.GrammarData
public import C9a.BlocksData
public import C9a.BlockTrieData
import C9a.GrammarProof

@[expose] public section

namespace C9aShannon.BlocksKernel

open C9aShannon C9aShannon.FastLookup C9aShannon.GrammarData
open C9aShannon.BlocksData C9aShannon.BlockTrieData

/-!
# Pillar 5a: Pure Kernel Verification of All 6,329 Block Rows & 10 Pairwise State Tries

Separates the 16 `decide +kernel` checks (unique row IDs, 5 block trie membership checks,
and 10 pairwise/diagonal 3-level state-trie separation checks) from the Mathlib-heavy
proof plumbing in `C9a/BlocksProof.lean`.
-/

def checkRowIdsUnique : Bool :=
  (allBlockRows.size == 5) &&
  let flat := blockRows0.toList ++ blockRows1.toList ++ blockRows2.toList ++
              blockRows3.toList ++ blockRows4.toList
  (flat.map RowEntry.rowId == List.range flat.length)

theorem row_ids_unique_ok : checkRowIdsUnique = true := by decide +kernel

/-- Direct-primitive list equality for tag lists `(s, g, c)`. -/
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

def rowEntryEqB (a b : RowEntry) : Bool :=
  Nat.beq a.rowId b.rowId && Nat.beq a.s0 b.s0 && Nat.beq a.s1 b.s1 && Nat.beq a.s2 b.s2 &&
  listTripleEqB a.leftSup b.leftSup && listTripleEqB a.leftReq b.leftReq &&
  listTripleEqB a.rightReq b.rightReq

/-- Direct-primitive 3-level membership check in a literal pre-grouped `BlockTrie`. -/
def listHasS2 (s2 : Nat) (r : RowEntry) : List (Nat × RowEntry) → Bool
  | [] => false
  | (k, r') :: rest =>
    match Nat.beq k s2 with
    | true =>
      match rowEntryEqB r' r with
      | true => true
      | false => listHasS2 s2 r rest
    | false => listHasS2 s2 r rest

def listHasS1 (s1 s2 : Nat) (r : RowEntry) : List (Nat × List (Nat × RowEntry)) → Bool
  | [] => false
  | (k, m2) :: rest =>
    match Nat.beq k s1 with
    | true => listHasS2 s2 r m2
    | false => listHasS1 s1 s2 r rest

def trieHasRowGo (s0 s1 s2 : Nat) (r : RowEntry) : BlockTrie → Bool
  | [] => false
  | (k, m1) :: rest =>
    match Nat.beq k s0 with
    | true => listHasS1 s1 s2 r m1
    | false => trieHasRowGo s0 s1 s2 r rest

def checkBlockRowsInTrie (t : BlockTrie) : List RowEntry → Bool
  | [] => true
  | r :: rs =>
    match trieHasRowGo r.s0 r.s1 r.s2 r t with
    | true => checkBlockRowsInTrie t rs
    | false => false

theorem rows_in_trie_0 : checkBlockRowsInTrie blockTrie0 blockRows0.toList = true := by decide +kernel
theorem rows_in_trie_1 : checkBlockRowsInTrie blockTrie1 blockRows1.toList = true := by decide +kernel
theorem rows_in_trie_2 : checkBlockRowsInTrie blockTrie2 blockRows2.toList = true := by decide +kernel
theorem rows_in_trie_3 : checkBlockRowsInTrie blockTrie3 blockRows3.toList = true := by decide +kernel
theorem rows_in_trie_4 : checkBlockRowsInTrie blockTrie4 blockRows4.toList = true := by decide +kernel

/-- Zero-closure direct-primitive request and supply witness checkers for fast kernel evaluation. -/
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

/-- Zero-closure structural trie pair checker (fast, thunk-free in Lean 4, `con-ron`, and `nanoda`). -/
def checkM2b (mask2 : Nat) (ra : RowEntry) : List (Nat × RowEntry) → Bool
  | [] => true
  | (s2b, rb) :: rest =>
    match Nat.beq ra.rowId rb.rowId with
    | true => checkM2b mask2 ra rest
    | false =>
      match FastLookup.fastBit mask2 s2b with
      | true => checkM2b mask2 ra rest
      | false =>
        match hasReqB ra.rightReq rb.rightReq with
        | false => false
        | true =>
          match hasReqB ra.leftReq rb.leftReq with
          | true => checkM2b mask2 ra rest
          | false =>
            match hasSupB ra.leftSup rb.leftSup with
            | true => checkM2b mask2 ra rest
            | false => false

def checkM2a (m2b : List (Nat × RowEntry)) : List (Nat × RowEntry) → Bool
  | [] => true
  | (s2a, ra) :: rest =>
    match checkM2b (disjMaskAt s2a) ra m2b with
    | true => checkM2a m2b rest
    | false => false

def checkM1b (mask1 : Nat) (m2a : List (Nat × RowEntry)) : List (Nat × List (Nat × RowEntry)) → Bool
  | [] => true
  | (s1b, m2b) :: rest =>
    match FastLookup.fastBit mask1 s1b with
    | true => checkM1b mask1 m2a rest
    | false =>
      match checkM2a m2b m2a with
      | true => checkM1b mask1 m2a rest
      | false => false

def checkM1a (m1b : List (Nat × List (Nat × RowEntry))) : List (Nat × List (Nat × RowEntry)) → Bool
  | [] => true
  | (s1a, m2a) :: rest =>
    match checkM1b (disjMaskAt s1a) m2a m1b with
    | true => checkM1a m1b rest
    | false => false

def checkM0b (mask0 : Nat) (m1a : List (Nat × List (Nat × RowEntry))) : BlockTrie → Bool
  | [] => true
  | (s0b, m1b) :: rest =>
    match FastLookup.fastBit mask0 s0b with
    | true => checkM0b mask0 m1a rest
    | false =>
      match checkM1a m1b m1a with
      | true => checkM0b mask0 m1a rest
      | false => false

def checkTrieDirect (t2 : BlockTrie) : BlockTrie → Bool
  | [] => true
  | (s0a, m1a) :: rest =>
    match checkM0b (disjMaskAt s0a) m1a t2 with
    | true => checkTrieDirect t2 rest
    | false => false

/-- Upper-triangular diagonal self-check: halves the work on all 5 diagonal pairs `(b, b)`! -/
def checkTrieSelf : BlockTrie → Bool
  | [] => true
  | (s0a, m1a) :: rest =>
    match checkM0b (disjMaskAt s0a) m1a ((s0a, m1a) :: rest) with
    | true => checkTrieSelf rest
    | false => false

theorem triePair_00 : checkTrieSelf blockTrie0 = true := by decide +kernel
theorem triePair_11 : checkTrieSelf blockTrie1 = true := by decide +kernel
theorem triePair_22 : checkTrieSelf blockTrie2 = true := by decide +kernel
theorem triePair_33 : checkTrieSelf blockTrie3 = true := by decide +kernel
theorem triePair_44 : checkTrieSelf blockTrie4 = true := by decide +kernel
theorem triePair_01 : checkTrieDirect blockTrie1 blockTrie0 = true := by decide +kernel
theorem triePair_03 : checkTrieDirect blockTrie3 blockTrie0 = true := by decide +kernel
theorem triePair_14 : checkTrieDirect blockTrie4 blockTrie1 = true := by decide +kernel
theorem triePair_23 : checkTrieDirect blockTrie3 blockTrie2 = true := by decide +kernel
theorem triePair_24 : checkTrieDirect blockTrie4 blockTrie2 = true := by decide +kernel

end C9aShannon.BlocksKernel
