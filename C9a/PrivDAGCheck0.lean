module

public import C9a.DAGData
public import C9a.PrivDAGData

@[expose] public section

namespace C9aShannon.PrivDAGCheck

open C9aShannon C9aShannon.DAGData C9aShannon.PrivDAGData C9aShannon.FastLookup

def pWidth (i : Nat) : Nat := privWidthsT.get i
def pNode (i : Nat) : PrivNodeSpec := privNodesT.get i
def pPolyAt (i : Nat) : Poly := privPolyT.get i

def pRefWidth (r : Int) : Nat :=
  if r < 0 then (-r).toNat else pWidth r.toNat

def pRefPoly (r : Int) : Poly :=
  if r < 0 then [(0, 1)] else pPolyAt r.toNat

def pPairSep (a c : Int) : Bool :=
  if a < 0 || c < 0 then false
  else Nat.blt a.toNat numPrivNodes && Nat.blt c.toNat numPrivNodes &&
    fastBit (privSepTableT.get a.toNat) c.toNat

def pNodeSep (a c : Nat) : Bool :=
  Nat.blt a numPrivNodes && Nat.blt c numPrivNodes &&
    fastBit (privSepTableT.get a) c

def pCheckUnionDisj : List Nat → Bool
  | [] => true
  | c :: rest => rest.all (fun c' => pNodeSep c c') && pCheckUnionDisj rest

def pCheckPairsDisj : List (Int × Int) → Bool
  | [] => true
  | (a, b) :: rest =>
    rest.all (fun (c, d) => pPairSep a c || pPairSep b d) && pCheckPairsDisj rest

def pLeafTotalPoly (isFlip : Bool) (lbl : Nat) : Poly :=
  let l := if isFlip then flipLbl[lbl]! else lbl
  (DAGData.dagHistT.get ((DAGData.rootMaps[0]!).2[l]!)).total

def pCheckNodeValid (idx : Nat) : Bool :=
  let w := pWidth idx
  let p := pPolyAt idx
  match pNode idx with
  | .leaf isFlip lbl =>
    decide (lbl < 11) && (w == 1) && (p == pLeafTotalPoly isFlip lbl)
  | .union [] => false
  | .union (c0 :: rest) =>
    let cs := c0 :: rest
    cs.all (fun c => decide (c < idx) && (pWidth c == w)) &&
    decide (1 ≤ w) && decide (w ≤ 15) &&
    pCheckUnionDisj cs &&
    (p == cs.foldr (fun c acc => polyAdd (pPolyAt c) acc) [])
  | .prod [] => false
  | .prod ((a0, b0) :: rest) =>
    let okRef (r : Int) : Bool := decide (-15 ≤ r) && decide (r < (idx : Int))
    if !(okRef a0 && okRef b0) then false
    else
      let wL := pRefWidth a0
      let wR := pRefWidth b0
      let ps := (a0, b0) :: rest
      let okAll := ps.all fun (a, b) =>
        okRef a && okRef b && (pRefWidth a == wL) && (pRefWidth b == wR) &&
        decide (0 < pRefWidth a) && decide (0 < pRefWidth b)
      let compP := ps.foldr (fun (a, b) acc =>
        polyAdd (polyMul (pRefPoly a) (pRefPoly b)) acc) []
      okAll && (w == wL + wR) && decide (1 ≤ w) && decide (w ≤ 15) &&
      pCheckPairsDisj ps && (p == compP)

def pCheckNodesSlice (lo hi : Nat) : Bool :=
  (List.range (hi - lo)).all fun off => pCheckNodeValid (lo + off)

def pCheckRoots : Bool :=
  (privTreeWidths.size == 30) && (privRoots.size == 30) && (privEdgeMats.size == 30) &&
  (flipLbl.size == 11) && (List.range 11).all (fun i => decide (flipLbl[i]! < 11)) &&
  (List.range 30).all fun t =>
    let w := privTreeWidths[t]!
    let rt := privRoots[t]!
    let em := privEdgeMats[t]!
    decide (1 ≤ w) && decide (w ≤ 15) && (rt.size == 13) && (em.size == 13) &&
    (List.range 13).all (fun lbl => decide (rt[lbl]! < numPrivNodes) && (pWidth (rt[lbl]!) == w)) &&
    (List.range 13).all fun a =>
      (List.range 13).all fun b =>
        if fastBit (em[a]!) b then pNodeSep (rt[a]!) (rt[b]!) else true

theorem priv_nodes_valid_0 : pCheckNodesSlice 0 414 = true := by decide +kernel
theorem priv_nodes_valid_1 : pCheckNodesSlice 414 828 = true := by decide +kernel
theorem priv_nodes_valid_2 : pCheckNodesSlice 828 1242 = true := by decide +kernel
theorem priv_nodes_valid_3 : pCheckNodesSlice 1242 1656 = true := by decide +kernel
theorem priv_nodes_valid_4 : pCheckNodesSlice 1656 2070 = true := by decide +kernel
theorem priv_nodes_valid_5 : pCheckNodesSlice 2070 2484 = true := by decide +kernel
theorem priv_nodes_valid_6 : pCheckNodesSlice 2484 2898 = true := by decide +kernel
theorem priv_nodes_valid_7 : pCheckNodesSlice 2898 3308 = true := by decide +kernel

theorem priv_roots_ok : pCheckRoots = true := by decide +kernel

end C9aShannon.PrivDAGCheck
