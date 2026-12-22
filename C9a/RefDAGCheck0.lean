module

public import C9a.FactorsProof
public import C9a.DAGData

@[expose] public section

namespace C9aShannon.RefDAGCheck

open C9aShannon C9aShannon.Factors C9aShannon.DAGData C9aShannon.FastLookup

/-!
# Pillar 4a-Check0: Pure-Kernel Verification of 127 Leaves, 1,324 DAG Nodes, and 9×13 Root Maps
-/

/-- Irreducible-after-verification wrappers so dependent types never unfold `T8` data trees. -/
def dagWidth (i : ℕ) : ℕ := dagWidthsT.get i
def dagNode (i : ℕ) : NodeSpec := dagNodesT.get i
def dagHistAt (i : ℕ) : Hist4Poly := dagHistT.get i

def refWidth (r : Int) : ℕ :=
  if r < 0 then (-r).toNat else dagWidth r.toNat

def refHist (r : Int) : Hist4Poly :=
  if r < 0 then ⟨[], [], [], [(0, 1)]⟩ else dagHistAt r.toNat

/-- O(1) symmetric leaf-separation lookup backed by `leafSepMaskT`. -/
def leafSepBool (i j : ℕ) : Bool :=
  Nat.blt i numLeaves && Nat.blt j numLeaves && fastBit (leafSepMaskT.get i) j

/-- O(1) symmetric DAG-node separation lookup backed by `sepTableT`. -/
def pairSepFromTable (a c : Int) : Bool :=
  if a < 0 || c < 0 then false
  else Nat.blt a.toNat numNodes && Nat.blt c.toNat numNodes &&
    fastBit (sepTableT.get a.toNat) c.toNat

def pairsBounded (bound : ℕ) (ps : List (Int × Int)) : Bool :=
  ps.all fun (a, b) =>
    decide (-9 ≤ a) && decide (a < (bound : Int)) &&
    decide (-9 ≤ b) && decide (b < (bound : Int))

def checkNodeWidthAndHist (idx : ℕ) : Bool :=
  let w := dagWidth idx
  let h := dagHistAt idx
  match dagNode idx with
  | NodeSpec.leaf l =>
    decide (l < numLeaves) && (w == 1) && (h == hist4OfCounts (dagLeafHist4[l]!))
  | NodeSpec.prod [] => false
  | NodeSpec.prod ((a0, b0) :: rest) =>
    let okRef (r : Int) : Bool := decide (-9 ≤ r) && decide (r < (idx : Int))
    if !(okRef a0 && okRef b0) then false
    else
      let wL := refWidth a0
      let wR := refWidth b0
      let okAll := ((a0, b0) :: rest).all fun (a, b) =>
        okRef a && okRef b && (refWidth a == wL) && (refWidth b == wR) &&
        decide (0 < refWidth a) && decide (0 < refWidth b)
      let compH := ((a0, b0) :: rest).foldr (fun (a, b) acc =>
        ((refHist a).conv (refHist b)).add acc) ⟨[], [], [], []⟩
      okAll && (w == wL + wR) && decide (1 ≤ w) && decide (w ≤ 9) && (h == compH)

def checkPairsDisjoint : List (Int × Int) → Bool
  | [] => true
  | (a, b) :: rest =>
    rest.all (fun (c, d) => pairSepFromTable a c || pairSepFromTable b d) &&
    checkPairsDisjoint rest

def checkNodesSlice (lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all fun off =>
    let i := lo + off
    checkNodeWidthAndHist i &&
    match dagNode i with
    | NodeSpec.leaf _ => true
    | NodeSpec.prod ps => checkPairsDisjoint ps

def leafBitMasks : Array ℕ := allLeaves.map (fun pts => buildMask pts 0)

def checkLeafIndepSlice (lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all fun d => checkLeafIndep (allLeaves[lo + d]!)

def checkLeafSepSlice (lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all fun d =>
    let i := lo + d
    let nhd := buildNhdMask (allLeaves[i]!) 0
    let row := leafSepMaskT.get i
    allSetBits 7 row 0 fun j =>
      Nat.blt j numLeaves && ((nhd &&& leafBitMasks[j]!) == 0)

def checkRootMaps : Bool :=
  (rootMaps.size == 9) &&
  (List.range 9).all fun k =>
    let (w, mp) := rootMaps[k]!
    (w == k + 1) && (mp.size == 13) &&
    (List.range 13).all (fun lbl => decide (mp[lbl]! < numNodes) && (dagWidth (mp[lbl]!) == k + 1)) &&
    rootEdges.all fun (a, b) =>
      decide (a < 13) && decide (b < 13) &&
      pairSepFromTable (mp[a]! : Int) (mp[b]! : Int) &&
      pairSepFromTable (mp[b]! : Int) (mp[a]! : Int)

theorem dagLeaves_indep_0 : checkLeafIndepSlice 0 32 = true := by decide +kernel
theorem dagLeaves_indep_1 : checkLeafIndepSlice 32 64 = true := by decide +kernel
theorem dagLeaves_indep_2 : checkLeafIndepSlice 64 96 = true := by decide +kernel
theorem dagLeaves_indep_3 : checkLeafIndepSlice 96 127 = true := by decide +kernel

theorem leafSep_ok_0 : checkLeafSepSlice 0 32 = true := by decide +kernel
theorem leafSep_ok_1 : checkLeafSepSlice 32 64 = true := by decide +kernel
theorem leafSep_ok_2 : checkLeafSepSlice 64 96 = true := by decide +kernel
theorem leafSep_ok_3 : checkLeafSepSlice 96 127 = true := by decide +kernel

theorem leafBitMasks_eq :
    ∀ k : Fin 127, leafBitMasks[k.val]! = buildMask (allLeaves[k.val]!) 0 := by decide +kernel

theorem dagLeafHist4_ok :
    (List.range 127).all (fun i => computeHist4 (allLeaves[i]!) == dagLeafHist4[i]!) = true := by
  decide +kernel

theorem nodes_valid_0 : checkNodesSlice 0 331 = true := by decide +kernel
theorem nodes_valid_1 : checkNodesSlice 331 662 = true := by decide +kernel
theorem nodes_valid_2 : checkNodesSlice 662 993 = true := by decide +kernel
theorem nodes_valid_3 : checkNodesSlice 993 1324 = true := by decide +kernel

theorem all_root_maps_ok : checkRootMaps = true := by decide +kernel

end C9aShannon.RefDAGCheck
