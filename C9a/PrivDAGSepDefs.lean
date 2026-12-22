module

public import C9a.DAGData
public import C9a.PrivDAGData

@[expose] public section

namespace C9aShannon.PrivDAGSep

open C9aShannon C9aShannon.DAGData C9aShannon.PrivDAGData C9aShannon.FastLookup

def pFastRefWidth (r : Int) : Nat :=
  if r < 0 then (-r).toNat else privWidthsT.get r.toNat

def pFastNodeSep (a c : Nat) : Bool :=
  Nat.blt a numPrivNodes && Nat.blt c numPrivNodes &&
    fastBit (privSepTableT.get a) c

def pFastPairSep (a c : Int) : Bool :=
  if a < 0 || c < 0 then false
  else pFastNodeSep a.toNat c.toNat

def pFastPairsBounded (bound : Nat) (ps : List (Int × Int)) : Bool :=
  ps.all fun (a, b) =>
    decide (-15 ≤ a) && decide (a < (bound : Int)) &&
    decide (-15 ≤ b) && decide (b < (bound : Int))

def pIsRootEdge (a b : Nat) : Bool :=
  DAGData.rootEdges.any fun p => (p.1 == a && p.2 == b) || (p.1 == b && p.2 == a)

def pFastLeafSep (f1 : Bool) (l1 : Nat) (f2 : Bool) (l2 : Nat) : Bool :=
  (f1 == f2) && decide (l1 < 11) && decide (l2 < 11) &&
  if f1 then pIsRootEdge (flipLbl[l1]!) (flipLbl[l2]!) else pIsRootEdge l1 l2

def pFastCheckSepCell (i j : Nat) : Bool :=
  decide (i ≠ j) && (privWidthsT.get i == privWidthsT.get j) &&
  match privNodesT.get i, privNodesT.get j with
  | .leaf f1 l1, .leaf f2 l2 => pFastLeafSep f1 l1 f2 l2
  | .union cs, _ => cs.all (fun c => decide (c < i) && pFastNodeSep c j)
  | _, .union ds => ds.all (fun d => decide (d < j) && pFastNodeSep i d)
  | .prod ps, .prod qs =>
    pFastPairsBounded i ps && pFastPairsBounded j qs &&
    ps.all (fun p => qs.all fun q =>
      (pFastRefWidth p.1 == pFastRefWidth q.1) && (pFastRefWidth p.2 == pFastRefWidth q.2) &&
      (pFastPairSep p.1 q.1 || pFastPairSep p.2 q.2))
  | _, _ => false

def pFastCheckSepSlice (lo hi : Nat) : Bool :=
  (List.range (hi - lo)).all fun off =>
    let i := lo + off
    allSetBits 12 (privSepTableT.get i) 0 fun j =>
      Nat.blt j numPrivNodes &&
      fastBit (privSepTableT.get j) i &&
      (if Nat.blt j i then pFastCheckSepCell i j else Nat.blt i j)

end C9aShannon.PrivDAGSep
