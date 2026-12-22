module

public import C9a.DAGData

@[expose] public section

namespace C9aShannon.RefDAGSepCheck

open C9aShannon C9aShannon.DAGData C9aShannon.FastLookup

/-!
# Pillar 4a-Check1: Pure-Kernel Verification of All 10,333 Minimal Public-DAG `sepTableT` Pairs
-/

def fastRefWidth (r : Int) : Nat :=
  if r < 0 then (-r).toNat else dagWidthsT.get r.toNat

def fastLeafSep (i j : Nat) : Bool :=
  Nat.blt i numLeaves && Nat.blt j numLeaves && fastBit (leafSepMaskT.get i) j

def fastPairSep (a c : Int) : Bool :=
  if a < 0 || c < 0 then false
  else Nat.blt a.toNat numNodes && Nat.blt c.toNat numNodes &&
    fastBit (sepTableT.get a.toNat) c.toNat

def fastPairsBounded (bound : Nat) (ps : List (Int × Int)) : Bool :=
  ps.all fun (a, b) =>
    decide (-9 ≤ a) && decide (a < (bound : Int)) &&
    decide (-9 ≤ b) && decide (b < (bound : Int))

def fastCheckSepCell (i j : Nat) : Bool :=
  decide (i ≠ j) && (dagWidthsT.get i == dagWidthsT.get j) &&
  match dagNodesT.get i, dagNodesT.get j with
  | NodeSpec.leaf li, NodeSpec.leaf lj => fastLeafSep li lj
  | NodeSpec.prod ps, NodeSpec.prod qs =>
    fastPairsBounded i ps && fastPairsBounded j qs &&
    ps.all (fun p => qs.all fun q =>
      (fastRefWidth p.1 == fastRefWidth q.1) && (fastRefWidth p.2 == fastRefWidth q.2) &&
      (fastPairSep p.1 q.1 || fastPairSep p.2 q.2))
  | _, _ => false

/-- Check symmetry, irreflexivity, and `fastCheckSepCell i j` (for `j < i`) over all set bits. -/
def fastCheckSepTableSlice (lo hi : Nat) : Bool :=
  (List.range (hi - lo)).all fun off =>
    let i := lo + off
    allSetBits 11 (sepTableT.get i) 0 fun j =>
      Nat.blt j numNodes &&
      fastBit (sepTableT.get j) i &&
      (if Nat.blt j i then fastCheckSepCell i j else Nat.blt i j)

theorem sep_table_0_ok : fastCheckSepTableSlice 0 331 = true := by decide +kernel
theorem sep_table_1_ok : fastCheckSepTableSlice 331 662 = true := by decide +kernel
theorem sep_table_2_ok : fastCheckSepTableSlice 662 993 = true := by decide +kernel
theorem sep_table_3_ok : fastCheckSepTableSlice 993 1324 = true := by decide +kernel

end C9aShannon.RefDAGSepCheck
