module

public import C9a.FastLookup
public import C9a.PolyData
public import C9a.DAGData
public import C9a.Side9Data
public import C9a.PrivDAGData
public import C9a.JointData
public import C9a.GrammarData
public import C9a.BlocksData
public import C9a.BilateralBalance
public import C9a.AggDataTypes
public import C9a.AggShapeData0
public import C9a.AggShapeData1
public import C9a.AggShapeData2
public import C9a.AggShapeData3
public import C9a.AggIndexData

@[expose] public section

namespace C9aShannon.AggKernel

open C9aShannon C9aShannon.FastLookup C9aShannon.PrivDAGData
open C9aShannon.JointData C9aShannon.GrammarData C9aShannon.BlocksData
open C9aShannon.AggData C9aShannon.AggShapeData C9aShannon.AggIndexData

/-!
# Pillar 6a: Zero-Mathlib Kernel Aggregation & Kronecker Polynomial Helpers (`C9a/AggKernelCommon.lean`)

Pure-Lean (zero Mathlib) shared definitions for the parallel Layer 3 verification shards:
- `C9a/AggKernelShapes0..3.lean`: 384 shape tables (4 x 96)
- `C9a/AggKernelBlocks0..4.lean`: 5 blocks' Kronecker-packed left & right bins
- `C9a/AggKernelReq.lean`: `vPowData`, `150x3` `reqSumVecAt`, `rightBlockVecData0..4`, `bucket_sigs_ok`
- `C9a/AggKernelList0..7.lean`: all 1,045 signatures' exact bilinear 73-vector equality
-/

/-! ## 1. Bottom-Up Thunk-Free `T8` Lookup Helpers, `vPowData`, & Fast Accessors -/

/-- Pack consecutive groups of 8 `T8` trees into parent `.node`s in one linear bottom-up pass. -/
def pack8 {α : Type} (defT : T8 α) : List (T8 α) → List (T8 α)
  | [] => []
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest =>
    .node a0 a1 a2 a3 a4 a5 a6 a7 :: pack8 defT rest
  | [a0] => [.node a0 defT defT defT defT defT defT defT]
  | [a0, a1] => [.node a0 a1 defT defT defT defT defT defT]
  | [a0, a1, a2] => [.node a0 a1 a2 defT defT defT defT defT]
  | [a0, a1, a2, a3] => [.node a0 a1 a2 a3 defT defT defT defT]
  | [a0, a1, a2, a3, a4] => [.node a0 a1 a2 a3 a4 defT defT defT]
  | [a0, a1, a2, a3, a4, a5] => [.node a0 a1 a2 a3 a4 a5 defT defT]
  | [a0, a1, a2, a3, a4, a5, a6] => [.node a0 a1 a2 a3 a4 a5 a6 defT]

def t8Child {α : Type} : T8 α → Nat → T8 α
  | .leaf v, _ => .leaf v
  | .node c0 c1 c2 c3 c4 c5 c6 c7, k =>
    match k with
    | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3
    | 4 => c4 | 5 => c5 | 6 => c6 | _ => c7

def t8Leaf {α : Type} (defVal : α) : T8 α → α
  | .leaf v => v
  | .node c0 _ _ _ _ _ _ _ => t8Leaf defVal c0

/-- Depth-3 MSB-first lookup (indices `0..511`) on a `b8OfList3` tree. -/
def b8Get3 {α : Type} (defVal : α) (t : T8 α) (i : Nat) : α :=
  let t1 := t8Child t (Nat.div i 64)
  let r1 := Nat.mod i 64
  let t2 := t8Child t1 (Nat.div r1 8)
  let t3 := t8Child t2 (Nat.mod r1 8)
  t8Leaf defVal t3

/-- Depth-4 MSB-first lookup (indices `0..4095`) on a `b8OfList4` tree. -/
def b8Get4 {α : Type} (defVal : α) (t : T8 α) (i : Nat) : α :=
  let t1 := t8Child t (Nat.div i 512)
  let r1 := Nat.mod i 512
  let t2 := t8Child t1 (Nat.div r1 64)
  let r2 := Nat.mod r1 64
  let t3 := t8Child t2 (Nat.div r2 8)
  let t4 := t8Child t3 (Nat.mod r2 8)
  t8Leaf defVal t4

/-- Build a depth-3 bottom-up MSB-first `T8 α` (`0..511`) in 3 linear `pack8` passes. -/
def b8OfList3 {α : Type} (defVal : α) (xs : List α) : T8 α :=
  let d0 := T8.leaf defVal
  let l0 := xs.map T8.leaf
  let l1 := pack8 d0 l0
  let d1 := T8.node d0 d0 d0 d0 d0 d0 d0 d0
  let l2 := pack8 d1 l1
  let d2 := T8.node d1 d1 d1 d1 d1 d1 d1 d1
  match pack8 d2 l2 with
  | t :: _ => t
  | [] => d2

/-- Build a depth-4 bottom-up MSB-first `T8 α` (`0..4095`) in 4 linear `pack8` passes. -/
def b8OfList4 {α : Type} (defVal : α) (xs : List α) : T8 α :=
  let d0 := T8.leaf defVal
  let l0 := xs.map T8.leaf
  let l1 := pack8 d0 l0
  let d1 := T8.node d0 d0 d0 d0 d0 d0 d0 d0
  let l2 := pack8 d1 l1
  let d2 := T8.node d1 d1 d1 d1 d1 d1 d1 d1
  let l3 := pack8 d2 l2
  let d3 := T8.node d2 d2 d2 d2 d2 d2 d2 d2
  match pack8 d3 l3 with
  | t :: _ => t
  | [] => d3

def wtPolyFastSum (vt : T8 Nat) : Poly → Nat
  | [] => 0
  | (d, c) :: rest => b8Get3 0 vt d * c + wtPolyFastSum vt rest

def wtPolyFast (vt : T8 Nat) (p : Poly) : Nat := wtPolyFastSum vt p / c9aShift

def reqSumVecAt (g c : Nat) : Nat × List Nat :=
  b8Get3 (0, C9a.Bilateral.zeros72) reqSumVecT (3 * g + c)

def getShapeTableFast (s : Nat) : List (List (Option Bool) × Poly) :=
  let q := Nat.div s 96
  let r := Nat.mod s 96
  match q with
  | 0 => b8Get3 [] shapeTablesData0 r
  | 1 => b8Get3 [] shapeTablesData1 r
  | 2 => b8Get3 [] shapeTablesData2 r
  | _ => b8Get3 [] shapeTablesData3 r

/-! ## 2. Zero-Mathlib Mirrors of Shape Tables, Policies, Modes & Descriptors -/

def seedXPowHistB : Nat → Hist4Poly
  | 0 => ⟨[], [(0, 1)], [], []⟩
  | 1 => ⟨[], [(1, 322)], [(1, 45)], []⟩
  | m + 2 => (seedXPowHistB (m + 1)).conv ⟨[], [(1, 322)], [(1, 45)], []⟩

def rowsetForShapeB (sid : Nat) : List (List (Option Nat)) :=
  rowsets[shapeRowsetId[sid]!]!

def entryRolePolysB (k : Int) (o : Option Nat) : List (Option Bool × Poly) :=
  if k > 18 then
    let p := match o with
      | none => [(0, 1)]
      | some a => privPolyT.get ((privRoots[(k - 19).toNat]!)[a]!)
    if p.isEmpty then [] else [(none, p)]
  else
    match o with
    | none => [(none, [(0, 1)])]
    | some a =>
      let h := DAGData.dagHistT.get ((DAGData.rootMaps[(k - 1).toNat]!).2[a]!)
      let p0 := h.roleP
      let p1 := h.roleQ
      (if p0.isEmpty then [] else [(some false, p0)]) ++
      (if p1.isEmpty then [] else [(some true, p1)])

def addRolePolyB (roles : List (Option Bool)) (p : Poly) :
    List (List (Option Bool) × Poly) → List (List (Option Bool) × Poly)
  | [] => [(roles, p)]
  | (r, q) :: rest =>
    if r == roles then (r, polyAdd q p) :: rest
    else (r, q) :: addRolePolyB roles p rest

def rowRolePolysB : List (Int × Option Nat) → List (List (Option Bool) × Poly)
  | [] => [([], [(0, 1)])]
  | (k, o) :: rest =>
    let tail := rowRolePolysB rest
    (entryRolePolysB k o).foldr (fun (b, p) acc =>
      tail.foldr (fun (rs, q) acc2 =>
        addRolePolyB (b :: rs) (polyMul p q) acc2) acc) []

def computeShapeTableB (sid : Nat) : List (List (Option Bool) × Poly) :=
  let sh := jointShapes[sid]!
  if sh.length == 1 then
    let k := sh[0]!
    if k < 0 then [([some false], [(0, 1)])]
    else if k == 1 then [([some false], [(1, 322)]), ([some true], [(1, 45)])]
    else if k == 9 then [([some false], Side9Data.side9PolyP), ([some true], Side9Data.side9PolyQ)]
    else
      let h := seedXPowHistB (k - 9).toNat
      [([some false], h.roleP), ([some true], h.roleQ)]
  else
    (rowsetForShapeB sid).foldr (fun r acc =>
      (rowRolePolysB (sh.zip r)).foldr (fun (rs, p) acc2 => addRolePolyB rs p acc2) acc) []

def isPubPoolEntryB (e : Int) : Bool :=
  decide ((1 ≤ e ∧ e ≤ 18) ∨ (101 ≤ e ∧ e ≤ 118))

def poolOfEntryNat (e : Int) : Nat :=
  if e ≤ 18 then e.toNat - 1 else e.toNat - 83

def entryOfPoolNat (k : Nat) : Int :=
  if k < 18 then (k + 1 : Int) else (k + 83 : Int)

def isSupPolB (h : Nat) : Bool :=
  if hh : h < policies.size then
    match policies[h] with
    | inst :: _ => inst.distPos == -1
    | [] => false
  else false

def supProbNumB (h k : Nat) : Nat :=
  if hh : h < policies.size then
    (policies[h]).foldl (fun acc inst =>
      if inst.distPos == -1 && inst.entries == [entryOfPoolNat k] then acc + inst.probNum else acc) 0
  else 0

def modeProbNumB (cid k l : Nat) : Nat :=
  if hc : cid < modeClasses.size then
    (modeClasses[cid]).pairs.foldl (fun acc (pk, pl, n) =>
      if pk == k && pl == l then acc + n else acc) 0
  else 0

def modeRowSumNumB (cid k : Nat) : Nat :=
  if hc : cid < modeClasses.size then
    (modeClasses[cid]).pairs.foldl (fun acc (pk, _, n) =>
      if pk == k then acc + n else acc) 0
  else 0

def modeTotalNumB (cid : Nat) : Nat :=
  if hc : cid < modeClasses.size then
    (modeClasses[cid]).pairs.foldl (fun acc (_, _, n) => acc + n) 0
  else 0

def modePartnerPolB (cid : Nat) : Nat :=
  if hc : cid < modeClasses.size then (modeClasses[cid]).partnerPol else 0

/-! ## 3. Kronecker-Packed Exact Block Bin Verification (`B = 2^544`) -/

def nodupB {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.any (· == x)) && nodupB xs

def kroneckerK : Nat := 544
def kroneckerLim : Nat := Nat.shiftLeft 1 kroneckerK

def packPoly : Poly → Nat
  | [] => 0
  | (d, c) :: rest => Nat.add (Nat.shiftLeft c (Nat.mul d kroneckerK)) (packPoly rest)

def polyEval1 : Poly → Nat
  | [] => 0
  | (_, c) :: rest => Nat.add c (polyEval1 rest)

def statePackT : T8 (Nat × Nat) :=
  b8OfList4 (0, 0) ((List.range numStates).map fun s =>
    let p := statePolyAt s
    (packPoly p, polyEval1 p))

def supScaleExp (lb : LeftBin) : Nat :=
  if lb.modeKind == 0 then lb.supKey.length else 1

def checkLeftBinModeShape (lb : LeftBin) : Bool :=
  decide (lb.modeKind ≤ 2 * numModeClasses) &&
  if lb.modeKind == 0 then
    lb.supKey.all fun p => decide (p.1 < numPolicies) && isSupPolB p.1 && decide (p.2 < 2)
  else
    let x := lb.modeKind - 1
    let cid := x / 2
    let ppol := modePartnerPolB cid
    if x % 2 == 0 then
      match lb.supKey with
      | [] => true
      | [(h0, a0)] => (h0 == ppol) && decide (a0 < 2)
      | _ => false
    else
      match lb.supKey with
      | [(h0, a0)] => (h0 == ppol) && (a0 == 0)
      | [(h0, a0), (h1, a1)] => (h0 == ppol) && (a0 == 1) && (h1 == 192 + cid) && decide (a1 < 2)
      | _ => false

/-- Helper: combine two `List.all` checks over concatenated lists. -/
theorem list_all_append_of {α : Type} {p : α → Bool} {xs ys : List α}
    (hx : xs.all p = true) (hy : ys.all p = true) :
    (xs ++ ys).all p = true := by
  rw [List.all_append, hx, hy]; rfl

theorem list_all_append2_tail {α : Type} {p : α → Bool} {a b rest : List α}
    (h : (a ++ b).all p = true) (hr : rest.all p = true) :
    (a ++ (b ++ rest)).all p = true := by
  simp only [List.all_append, Bool.and_eq_true] at h hr ⊢
  exact ⟨h.1, h.2, hr⟩

theorem list_all_append3_tail {α : Type} {p : α → Bool} {a b c rest : List α}
    (h : (a ++ (b ++ c)).all p = true) (hr : rest.all p = true) :
    (a ++ (b ++ (c ++ rest))).all p = true := by
  simp only [List.all_append, Bool.and_eq_true] at h hr ⊢
  exact ⟨h.1, h.2.1, h.2.2, hr⟩

/-- Helper: split a `List.range (a + b)` `List.all` check into two smaller sub-lemmas. -/
theorem list_all_range_split (p : Nat → Bool) (a b : Nat)
    (h1 : (List.range a).all p = true)
    (h2 : (List.range b).all (fun i => p (i + a)) = true) :
    (List.range (a + b)).all p = true := by
  rw [List.all_eq_true] at h1 h2 ⊢
  intro x hx
  rw [List.mem_range] at hx
  by_cases hlt : x < a
  · exact h1 x (List.mem_range.mpr hlt)
  · have hsub : x - a < b := by omega
    have := h2 (x - a) (List.mem_range.mpr hsub)
    have heq : x - a + a = x := by omega
    rwa [heq] at this

/-- Helper: split a zipped slice `((xs.drop off).take (a + b)).zip ...` into two sub-lemmas. -/
theorem list_all_zip_slice_split {α β : Type} (p : α × β → Bool) (xs : List α) (ys : List β)
    (off a b : Nat)
    (h1 : (((xs.drop off).take a).zip ((ys.drop off).take a)).all p = true)
    (h2 : (((xs.drop (off + a)).take b).zip ((ys.drop (off + a)).take b)).all p = true) :
    (((xs.drop off).take (a + b)).zip ((ys.drop off).take (a + b))).all p = true := by
  have heqX : (xs.drop off).take (a + b) = (xs.drop off).take a ++ (xs.drop (off + a)).take b := by
    rw [List.take_add, List.drop_drop, Nat.add_comm]
  have heqY : (ys.drop off).take (a + b) = (ys.drop off).take a ++ (ys.drop (off + a)).take b := by
    rw [List.take_add, List.drop_drop, Nat.add_comm]
  rw [heqX, heqY]
  rw [List.all_eq_true] at h1 h2 ⊢
  intro pair hmem
  rw [List.mem_iff_getElem] at hmem
  rcases hmem with ⟨k, hk, rfl⟩
  simp only [List.length_zip, List.length_append, List.length_take, List.length_drop] at hk
  by_cases hka : k < a
  · have hk1 : k < (((xs.drop off).take a).zip ((ys.drop off).take a)).length := by
      simp only [List.length_zip, List.length_take, List.length_drop]; omega
    have h1x : k < ((xs.drop off).take a).length := by simp; omega
    have h1y : k < ((ys.drop off).take a).length := by simp; omega
    have hget : (((xs.drop off).take a ++ (xs.drop (off + a)).take b).zip
        ((ys.drop off).take a ++ (ys.drop (off + a)).take b))[k] =
        (((xs.drop off).take a).zip ((ys.drop off).take a))[k]'hk1 := by
      simp only [List.getElem_zip]
      exact Prod.ext (List.getElem_append_left h1x) (List.getElem_append_left h1y)
    rw [hget]
    exact h1 _ (List.getElem_mem hk1)
  · have hk2 : k - a < (((xs.drop (off + a)).take b).zip ((ys.drop (off + a)).take b)).length := by
      simp only [List.length_zip, List.length_take, List.length_drop]; omega
    have hl1 : ((xs.drop off).take a).length = a := by simp; omega
    have hl2 : ((ys.drop off).take a).length = a := by simp; omega
    have hgeX : ((xs.drop off).take a).length ≤ k := by omega
    have hgeY : ((ys.drop off).take a).length ≤ k := by omega
    have hget : (((xs.drop off).take a ++ (xs.drop (off + a)).take b).zip
        ((ys.drop off).take a ++ (ys.drop (off + a)).take b))[k] =
        (((xs.drop (off + a)).take b).zip ((ys.drop (off + a)).take b))[k - a]'hk2 := by
      simp only [List.getElem_zip]
      exact Prod.ext
        (by rw [List.getElem_append_right hgeX]; simp only [hl1])
        (by rw [List.getElem_append_right hgeY]; simp only [hl2])
    rw [hget]
    exact h2 _ (List.getElem_mem hk2)

def leftRowRawT (b : Nat) : T8 LeftRowEntry :=
  b8OfList4 default (allLeftBlockRows[b]!).toList

def rightRowRawT (b : Nat) : T8 RightRowEntry :=
  b8OfList4 default (allRightBlockRows[b]!).toList

def leftRowPackVal (lrowT : T8 LeftRowEntry) (spT : T8 (Nat × Nat)) (idx : Nat) : Nat :=
  let r := b8Get4 default lrowT idx
  let p0 := b8Get4 (0, 0) spT r.s0
  let p1 := b8Get4 (0, 0) spT r.s1
  let p2 := b8Get4 (0, 0) spT r.s2
  Nat.mul (Nat.mul p0.1 p1.1) p2.1

def leftRowEval1Val (lrowT : T8 LeftRowEntry) (spT : T8 (Nat × Nat)) (idx : Nat) : Nat :=
  let r := b8Get4 default lrowT idx
  let p0 := b8Get4 (0, 0) spT r.s0
  let p1 := b8Get4 (0, 0) spT r.s1
  let p2 := b8Get4 (0, 0) spT r.s2
  Nat.mul (Nat.mul p0.2 p1.2) p2.2

def rightRowPackVal (rrowT : T8 RightRowEntry) (spT : T8 (Nat × Nat)) (idx : Nat) : Nat :=
  let r := b8Get4 default rrowT idx
  let p0 := b8Get4 (0, 0) spT r.s0
  let p1 := b8Get4 (0, 0) spT r.s1
  let p2 := b8Get4 (0, 0) spT r.s2
  Nat.mul (Nat.mul p0.1 p1.1) p2.1

def rightRowEval1Val (rrowT : T8 RightRowEntry) (spT : T8 (Nat × Nat)) (idx : Nat) : Nat :=
  let r := b8Get4 default rrowT idx
  let p0 := b8Get4 (0, 0) spT r.s0
  let p1 := b8Get4 (0, 0) spT r.s1
  let p2 := b8Get4 (0, 0) spT r.s2
  Nat.mul (Nat.mul p0.2 p1.2) p2.2

def checkLeftBin (ln : Nat) (lrowT : T8 LeftRowEntry) (spT : T8 (Nat × Nat)) (lb : LeftBin) : Bool :=
  decide (supScaleExp lb + lb.reqKey.length ≤ 2) &&
  checkLeftBinModeShape lb &&
  lb.reqKey.all (fun p => decide (p.1 < numActivePols) && !isSupPolB p.1 && decide (p.2 < 3)) &&
  lb.poly.all (fun x => decide (x.1 < 70)) &&
  lb.rowIdxs.all (fun idx =>
    decide (idx < ln) &&
    let r := b8Get4 default lrowT idx
    (r.modeKind == lb.modeKind) &&
    (r.leftSup.map Prod.snd == lb.supKey) &&
    (r.leftReq.map Prod.snd == lb.reqKey)) &&
  (let sp := lb.rowIdxs.foldl (fun acc idx => Nat.add acc (leftRowPackVal lrowT spT idx)) 0
   let s1 := lb.rowIdxs.foldl (fun acc idx => Nat.add acc (leftRowEval1Val lrowT spT idx)) 0
   Nat.beq sp (packPoly lb.poly) && Nat.blt s1 kroneckerLim && Nat.blt (polyEval1 lb.poly) kroneckerLim)

def checkRightBin (rn : Nat) (rrowT : T8 RightRowEntry) (spT : T8 (Nat × Nat)) (rb : RightBin) : Bool :=
  decide (rb.reqKey.length ≤ 2) &&
  rb.reqKey.all (fun p => decide (p.1 < numActivePols) && !isSupPolB p.1 && decide (p.2 < 3)) &&
  rb.poly.all (fun x => decide (x.1 < 70)) &&
  rb.rowIdxs.all (fun idx =>
    decide (idx < rn) &&
    let r := b8Get4 default rrowT idx
    (r.rightReq.map Prod.snd == rb.reqKey)) &&
  (let sp := rb.rowIdxs.foldl (fun acc idx => Nat.add acc (rightRowPackVal rrowT spT idx)) 0
   let s1 := rb.rowIdxs.foldl (fun acc idx => Nat.add acc (rightRowEval1Val rrowT spT idx)) 0
   Nat.beq sp (packPoly rb.poly) && Nat.blt s1 kroneckerLim && Nat.blt (polyEval1 rb.poly) kroneckerLim)

def listNatLT : List Nat → List Nat → Bool
  | [], _ :: _ => true
  | _, [] => false
  | a :: xs, b :: ys =>
    Nat.blt a b || (Nat.beq a b && listNatLT xs ys)

def pairLT (a b : Nat × Nat) : Bool :=
  Nat.blt a.1 b.1 || (Nat.beq a.1 b.1 && Nat.blt a.2 b.2)

def listPairLT : List (Nat × Nat) → List (Nat × Nat) → Bool
  | [], _ :: _ => true
  | _, [] => false
  | a :: xs, b :: ys =>
    pairLT a b || (Nat.beq a.1 b.1 && Nat.beq a.2 b.2 && listPairLT xs ys)

def leftKeyLT (a b : Nat × List (Nat × Nat) × List (Nat × Nat)) : Bool :=
  Nat.blt a.1 b.1 ||
  (Nat.beq a.1 b.1 &&
    (listPairLT a.2.1 b.2.1 || (a.2.1 == b.2.1 && listPairLT a.2.2 b.2.2)))

def isStrictlySorted {α : Type} (lt : α → α → Bool) : List α → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => lt a b && isStrictlySorted lt (b :: rest)

def checkLeftBlockMeta (b : Nat) : Bool :=
  let ln := (allLeftBlockRows[b]!).size
  let rn := (allRightBlockRows[b]!).size
  let lbins := allLeftBins[b]!
  let lflat := lbins.flatMap LeftBin.rowIdxs
  decide (ln ≤ 4096) && decide (rn ≤ 4096) &&
  isStrictlySorted leftKeyLT (lbins.map fun lb => (lb.modeKind, lb.supKey, lb.reqKey)) &&
  (lflat.length == ln) &&
  (lflat.foldl (fun m x => m ||| (1 <<< x)) 0 == (1 <<< ln) - 1)

def checkRightBlockMeta (b : Nat) : Bool :=
  let rn := (allRightBlockRows[b]!).size
  let rbins := allRightBins[b]!
  let rflat := rbins.flatMap RightBin.rowIdxs
  isStrictlySorted listPairLT (rbins.map RightBin.reqKey) &&
  (rflat.length == rn) &&
  (rflat.foldl (fun m x => m ||| (1 <<< x)) 0 == (1 <<< rn) - 1)

/-- Exact check of keys, mode shapes, bitmask partitions, and Kronecker polynomial sums
    for both left and right rows of block `b ∈ 0..4`. -/
def checkBlockBins (b : Nat) : Bool :=
  let ln := (allLeftBlockRows[b]!).size
  let rn := (allRightBlockRows[b]!).size
  let lbins := allLeftBins[b]!
  let rbins := allRightBins[b]!
  checkLeftBlockMeta b &&
  lbins.all (checkLeftBin ln (leftRowRawT b) statePackT) &&
  checkRightBlockMeta b &&
  rbins.all (checkRightBin rn (rightRowRawT b) statePackT)

/-! ## 4. Direct-`addAtIdx` Exact 73-Vector Request Cost Verification (`reqSumVecAt`) -/

def zero73 : Nat × List Nat := (0, C9a.Bilateral.zeros72)

def vAdd73 (x y : Nat × List Nat) : Nat × List Nat :=
  (x.1 + y.1, C9a.Bilateral.vecAdd x.2 y.2)

def vScale73 (c : Nat) (x : Nat × List Nat) : Nat × List Nat :=
  (c * x.1, x.2.map (c * ·))

def vCross73 (x y : Nat × List Nat) : Nat × List Nat :=
  (x.1 * y.1, List.zipWith (fun a b => x.1 * b + a * y.1) x.2 y.2)

def descParIndicesB (entries : List Int) (isCpl : Bool) (posJ posK : Nat) : List Nat :=
  (List.range entries.length).filter fun i =>
    decide (i ≠ posJ) && (if isCpl then decide (i ≠ posK) else true) &&
    isPubPoolEntryB (entries[i]!)

def descKindOfRolesB (isCpl : Bool) (posJ posK : Nat) (rs : List (Option Bool)) : Nat :=
  if !isCpl then
    if rs[posJ]! == some true then 1 else 0
  else
    if rs[posJ]! != some true then 0
    else if rs[posK]! == some true then 2 else 1

def descTermCostWithB (vt : T8 Nat) (probNum : Nat) (entries : List Int) (isCpl : Bool)
    (posJ posK : Nat) (rs : List (Option Bool)) (p : Poly) : Nat :=
  let usedIdxs := (descParIndicesB entries isCpl posJ posK).filter fun i => (rs[i]!).isSome
  let xProd := usedIdxs.foldl (fun acc i =>
    let pool0 := poolOfEntryNat (entries[i]!)
    let roleBit := if rs[i]! == some true then 1 else 0
    acc * C9a.Bilateral.xVec[2 * pool0 + roleBit]!) 1
  let den := (if isCpl then 1 else c9aPROB) * c9aD ^ usedIdxs.length
  (probNum * wtPolyFast vt p * xProd) / den

def addTermDemandB (cost : Nat) (entries : List Int) (isCpl : Bool) (posJ posK : Nat)
    (rs : List (Option Bool)) (acc : Nat × List Nat) : Nat × List Nat :=
  let usedIdxs := (descParIndicesB entries isCpl posJ posK).filter fun i => (rs[i]!).isSome
  (acc.1 + cost, usedIdxs.foldl (fun v i =>
    let pool0 := poolOfEntryNat (entries[i]!)
    let roleBit := if rs[i]! == some true then 1 else 0
    C9a.Bilateral.addAtIdx (2 * pool0 + roleBit) cost v) acc.2)

/-- Exact 73-vector request sum using literal `vPowData` and literal `shapeTablesData0..3`. -/
def computeReqSumVecFast (g c : Nat) : Nat × List Nat :=
  if hg : g < policies.size then
    if isSupPolB g then zero73
    else
      (policies[g]).foldr (fun pi acc =>
        if pi.shapeId < numJointShapes then
          (getShapeTableFast pi.shapeId).foldr (fun (rs, p) subAcc =>
            if descKindOfRolesB false pi.distPos.toNat 0 rs == c % 3 then
              addTermDemandB
                (descTermCostWithB vPowData pi.probNum pi.entries false pi.distPos.toNat 0 rs p)
                pi.entries false pi.distPos.toNat 0 rs subAcc
            else subAcc) acc
        else acc) zero73
  else if hcpl : numPolicies ≤ g ∧ g < numPolicies + couplings.size then
    let cp := couplings[g - numPolicies]'(by omega)
    if cp.shapeId < numJointShapes then
      (getShapeTableFast cp.shapeId).foldr (fun (rs, p) subAcc =>
        if descKindOfRolesB true cp.posJ cp.posK rs == c % 3 then
          addTermDemandB
            (descTermCostWithB vPowData 1 cp.entries true cp.posJ cp.posK rs p)
            cp.entries true cp.posJ cp.posK rs subAcc
        else subAcc) zero73
    else zero73
  else zero73

/-! ## 5. Exact Unified `supScaleNum`, `binMass73`, `rightBlockVec`, & Bilinear 1,045-Row Aggregation -/

def binMass73 (vt : T8 Nat) (supExp : Nat) (reqKey : List (Nat × Nat)) (p : Poly) : Nat × List Nat :=
  let w := wtPolyFast vt p * c9aG ^ (2 - supExp - reqKey.length)
  match reqKey with
  | [] => (w, C9a.Bilateral.zeros72)
  | [(g1, c1)] => vScale73 w (reqSumVecAt g1 c1)
  | [(g1, c1), (g2, c2)] => vScale73 w (vCross73 (reqSumVecAt g1 c1) (reqSumVecAt g2 c2))
  | _ => reqKey.foldl (fun acc rc => vCross73 acc (reqSumVecAt rc.1 rc.2)) (w, C9a.Bilateral.zeros72)

def rightBlockVec (vt : T8 Nat) (b : Nat) : Nat × List Nat :=
  (allRightBins[b]!).foldr (fun rb acc => vAdd73 (binMass73 vt 0 rb.reqKey rb.poly) acc) zero73

def rightBlockVecData : Nat → Nat × List Nat
  | 0 => rightBlockVecData0
  | 1 => rightBlockVecData1
  | 2 => rightBlockVecData2
  | 3 => rightBlockVecData3
  | _ => rightBlockVecData4

def rightBlockNat : Nat → Nat
  | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 4 | _ => 1

def leftBinTree0 : T8 LeftBin := b8OfList4 default leftBins0
def leftBinTree1 : T8 LeftBin := b8OfList4 default leftBins1
def leftBinTree2 : T8 LeftBin := b8OfList4 default leftBins2
def leftBinTree3 : T8 LeftBin := b8OfList4 default leftBins3
def leftBinTree4 : T8 LeftBin := b8OfList4 default leftBins4

def getLeftBinFast (bp lIdx : Nat) : LeftBin :=
  match bp with
  | 0 => b8Get4 default leftBinTree0 lIdx
  | 1 => b8Get4 default leftBinTree1 lIdx
  | 2 => b8Get4 default leftBinTree2 lIdx
  | 3 => b8Get4 default leftBinTree3 lIdx
  | _ => b8Get4 default leftBinTree4 lIdx

/-- Exact integer numerator of `altSupProb σ (toModeCond lb.modeKind) (binS lb) * G^(supScaleExp lb)`. -/
def supScaleNum (sig : List Nat) (lb : LeftBin) : Nat :=
  let gDivZ := 1000
  if lb.modeKind == 0 then
    match sig, lb.supKey with
    | [], [] => 1
    | [t0], [(h0, a0)] =>
      if t0 % 2 == a0 then supProbNumB h0 (t0 / 2) * gDivZ else 0
    | [t0, t1], [(h0, a0), (h1, a1)] =>
      if t0 % 2 == a0 && t1 % 2 == a1 then
        (supProbNumB h0 (t0 / 2) * gDivZ) * (supProbNumB h1 (t1 / 2) * gDivZ)
      else 0
    | _, _ => 0
  else
    let x := lb.modeKind - 1
    let cid := x / 2
    let ppol := modePartnerPolB cid
    if x % 2 == 0 then
      match sig, lb.supKey with
      | [], [] => (c9aPROB - modeTotalNumB cid) * gDivZ
      | [t0], [(_, a0)] =>
        if t0 % 2 == a0 then (supProbNumB ppol (t0 / 2) - modeRowSumNumB cid (t0 / 2)) * gDivZ else 0
      | _, _ => 0
    else
      match sig, lb.supKey with
      | [t0], [(_, a0)] =>
        if t0 % 2 == a0 then modeRowSumNumB cid (t0 / 2) * gDivZ else 0
      | [t0, t1], [(_, a0), (_, a1)] =>
        if t0 % 2 == a0 && t1 % 2 == a1 then modeProbNumB cid (t0 / 2) (t1 / 2) * gDivZ else 0
      | _, _ => 0

/-- Accumulate left-side 73-vector sum for a single `bp` within a signature bucket. -/
def sumBucketForBp (sig : List Nat) (bp : Nat) : List (Nat × Nat) → Nat × List Nat
  | [] => zero73
  | (bp', lIdx) :: rest =>
    let tail := sumBucketForBp sig bp rest
    if bp' == bp then
      let lb := getLeftBinFast bp lIdx
      vAdd73 (vScale73 (supScaleNum sig lb) (binMass73 vPowData (supScaleExp lb) lb.reqKey lb.poly)) tail
    else tail

/-- Bilinear `bp`-grouped 73-vector sum for a signature bucket (`≤ 5` `vCross73`s per signature!). -/
def sumBucketBilinear (sig : List Nat) (bins : List (Nat × Nat)) : Nat × List Nat :=
  (List.range 5).foldl (fun a bp =>
    let lv := sumBucketForBp sig bp bins
    if lv.1 == 0 then a
    else vAdd73 a (vCross73 lv (rightBlockVecData (rightBlockNat bp)))) zero73

def binCompatWithSig (sig : List Nat) (lb : LeftBin) : Bool :=
  (sig.length == lb.supKey.length) &&
  (sig.zip lb.supKey).all fun (t, p) => decide (t < 72) && decide (p.2 < 2) && (t % 2 == p.2)

def checkBucketSigs : Bool :=
  (aggBuckets.length == C9a.Bilateral.allListingRows.length) &&
  isStrictlySorted listNatLT (C9a.Bilateral.allListingRows.map (·.sig)) &&
  (aggBuckets.zip C9a.Bilateral.allListingRows).all fun (b, r) =>
    (b.sig == r.sig) &&
    decide (r.sig.length ≤ 2) &&
    r.sig.all (fun t => decide (t < 72)) &&
    decide (0 < r.valV) &&
    decide (0 < C9a.Bilateral.rowC r.sig) &&
    isStrictlySorted pairLT b.bins &&
    b.bins.all fun (bp, lIdx) =>
      decide (bp < 5) &&
      decide (lIdx < (allLeftBins[bp]!).length) &&
      let lb := getLeftBinFast bp lIdx
      binCompatWithSig b.sig lb &&
      decide (0 < supScaleNum b.sig lb)

end C9aShannon.AggKernel
