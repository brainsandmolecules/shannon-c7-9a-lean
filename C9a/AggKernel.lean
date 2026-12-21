module

public import C9a.BlocksProof
public import C9a.AggregateData
public import C9a.AggIndexData
public import C9a.BilateralBalance

@[expose] public section

namespace C9aShannon.AggKernel

open C9aShannon C9aShannon.FastLookup C9aShannon.JointData C9aShannon.JointCodes
open C9aShannon.JointEmbed C9aShannon.GrammarData C9aShannon.Grammar
open C9aShannon.BlocksData C9aShannon.Blocks C9aShannon.AggData C9aShannon.AggIndexData

/-!
# Pillar 6a: Pure-Kernel Aggregation & Kronecker Polynomial Certificates (`C9a/AggKernel.lean`)

Isolates all pure-kernel `decide +kernel` checks for Pillar 6 into a dedicated module so
`C9a/AggregateProof.lean` compiles cleanly and rapidly with low peak RAM:
1. Bottom-up thunk-free 8-ary lookup trees (`pack8`, `b8OfList3`, `b8OfList4`, `b8Get3`, `b8Get4`).
2. Literal `vPowData` verification (`vPowData_eq`) and literal 92-shape table verification
   (`shapeTablesData_eq_0..3`).
3. Kronecker-packed exact polynomial + bitmask-partition verification of all 5 blocks' left and
   right bins (`blockBins_ok_0..4` at base `2^544`).
4. Direct-`addAtIdx` exact request cost verification across all 123 policies (`reqSumVec_ok_0..2`).
5. Literal `rightBlockVecData0..4` verification (`rightBlockVec_ok_0..4`) and bilinear
   `bp`-grouped bit-for-bit verification against all 295 `allListingRows` (`all_295_agg_ok_0..2`).
-/

/-! ## 1. Bottom-Up Thunk-Free `T8` Lookup Helpers & `vPowData` -/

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

def t8Child {α : Type} : T8 α → ℕ → T8 α
  | .leaf v, _ => .leaf v
  | .node c0 c1 c2 c3 c4 c5 c6 c7, k =>
    match k with
    | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3
    | 4 => c4 | 5 => c5 | 6 => c6 | _ => c7

def t8Leaf {α : Type} (defVal : α) : T8 α → α
  | .leaf v => v
  | .node c0 _ _ _ _ _ _ _ => t8Leaf defVal c0

/-- Depth-3 MSB-first lookup (indices `0..511`) on a `b8OfList3` tree. -/
def b8Get3 {α : Type} (defVal : α) (t : T8 α) (i : ℕ) : α :=
  let t1 := t8Child t (Nat.div i 64)
  let r1 := Nat.mod i 64
  let t2 := t8Child t1 (Nat.div r1 8)
  let t3 := t8Child t2 (Nat.mod r1 8)
  t8Leaf defVal t3

/-- Depth-4 MSB-first lookup (indices `0..4095`) on a `b8OfList4` tree. -/
def b8Get4 {α : Type} (defVal : α) (t : T8 α) (i : ℕ) : α :=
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

def wtPolyFastSum (vt : T8 ℕ) : Poly → ℕ
  | [] => 0
  | (d, c) :: rest => b8Get3 0 vt d * c + wtPolyFastSum vt rest

def wtPolyFast (vt : T8 ℕ) (p : Poly) : ℕ := wtPolyFastSum vt p / c9aShift

theorem vPowData_eq : ∀ d : Fin 70, b8Get3 0 vPowData d.val = vPow d.val := by
  decide +kernel

/-! ## 2. Literal 92-Shape Table Verification & Small Auxiliary Checks -/

theorem shapeTablesData_eq_0 :
    (List.range 23).all (fun s => computeShapeTable jointShapes[s]! == b8Get3 [] shapeTablesData s) = true := by
  decide +kernel

theorem shapeTablesData_eq_1 :
    (List.range 23).all (fun i => let s := i + 23; computeShapeTable jointShapes[s]! == b8Get3 [] shapeTablesData s) = true := by
  decide +kernel

theorem shapeTablesData_eq_2 :
    (List.range 23).all (fun i => let s := i + 46; computeShapeTable jointShapes[s]! == b8Get3 [] shapeTablesData s) = true := by
  decide +kernel

theorem shapeTablesData_eq_3 :
    (List.range 23).all (fun i => let s := i + 69; computeShapeTable jointShapes[s]! == b8Get3 [] shapeTablesData s) = true := by
  decide +kernel

theorem shapeTablesData_deg_lt_70 :
    (List.range 92).all (fun s =>
      (b8Get3 [] shapeTablesData s).all fun (_, p) => p.all fun x => decide (x.1 < 70)) = true := by
  decide +kernel

theorem jointShapes_size_eq : jointShapes.size = 92 := by
  decide +kernel

/-- Unique 0-based pool (`0..17`) of every deterministic supply policy `h < 77`. -/
def supPoolOf (h : ℕ) : ℕ :=
  match policies[h]! with
  | inst :: _ =>
    match inst.entries with
    | e :: _ => e.toNat - 1
    | [] => 0
  | [] => 0

theorem supPol_deterministic_ok :
    (List.range 77).all (fun h =>
      if hh : h < 77 then
        let g : Pol := ⟨h, by omega⟩
        if c9aIsSupPol g then
          let pol := policies[h]!
          (pol.length == 1) &&
          let inst := pol[0]!
          (inst.distPos == -1) &&
          (inst.probNum == c9aPROB) &&
          (inst.entries.length == 1) &&
          let e := inst.entries[0]!
          if he : 1 ≤ e ∧ e ≤ 18 then
            supProbNum g ⟨e.toNat - 1, by omega⟩ == c9aPROB
          else false
        else true
      else false) = true := by
  decide +kernel

theorem xVec_pos_ok :
    (C9a.Bilateral.xVec.size == 36) &&
    (List.range 36).all (fun i => decide (0 < C9a.Bilateral.xVec[i]!)) = true := by
  decide +kernel

theorem G6_eq_G_pow_6 : C9a.Bilateral.G6 = c9aG ^ 6 := by
  decide +kernel

theorem certDemandArr_size_eq : C9a.Bilateral.certDemandArr.size = 36 := by
  decide +kernel

theorem listingRows_needs_len_ok :
    C9a.Bilateral.allListingRows.all (fun r => r.needs.length == 36) = true := by
  decide +kernel

/-! ## 3. Kronecker-Packed Exact Block Bin Verification (`B = 2^544`) -/

/-- Generic `Nodup` check for small lists with `[BEq α]`. -/
def nodupB {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.any (· == x)) && nodupB xs

def kroneckerK : ℕ := 544
def kroneckerLim : ℕ := Nat.shiftLeft 1 kroneckerK

/-- Pack a nonnegative polynomial `p` into a single `ℕ` at base `2^544`. -/
def packPoly : Poly → ℕ
  | [] => 0
  | (d, c) :: rest => Nat.add (Nat.shiftLeft c (Nat.mul d kroneckerK)) (packPoly rest)

/-- Sum of coefficients `p(1)`. -/
def polyEval1 : Poly → ℕ
  | [] => 0
  | (_, c) :: rest => Nat.add c (polyEval1 rest)

/-- Precomputed `(packPoly (statePoly s), polyEval1 (statePoly s))` for all 778 grammar states. -/
def statePackT : T8 (ℕ × ℕ) :=
  b8OfList4 (0, 0) ((List.range numStates).map fun s =>
    let p := statePoly s
    (packPoly p, polyEval1 p))

theorem statePoly_deg_lt_45 :
    (List.range numStates).all (fun s => (statePoly s).all fun x => decide (x.1 < 45)) = true := by
  decide +kernel

/-- Single-pass check of keys, bitmask partitions, and Kronecker polynomial sums for block `b ∈ 0..4`. -/
def checkBlockBins (b : ℕ) : Bool :=
  let rows := allBlockRows[b]!
  let n := rows.size
  let spT := statePackT
  let rowT := b8OfList4 (default, 0, 0) (rows.toList.map fun r =>
    let p0 := b8Get4 (0, 0) spT r.s0
    let p1 := b8Get4 (0, 0) spT r.s1
    let p2 := b8Get4 (0, 0) spT r.s2
    (r, Nat.mul (Nat.mul p0.1 p1.1) p2.1, Nat.mul (Nat.mul p0.2 p1.2) p2.2))
  let lbins := allLeftBins[b]!
  let rbins := allRightBins[b]!
  let lflat := lbins.flatMap LeftBin.rowIdxs
  let rflat := rbins.flatMap RightBin.rowIdxs
  decide (n ≤ 4096) &&
  nodupB (lbins.map fun lb => (lb.supKey, lb.reqKey)) &&
  (lflat.length == n) &&
  (lflat.foldl (fun m x => m ||| (1 <<< x)) 0 == (1 <<< n) - 1) &&
  lbins.all (fun lb =>
    decide (lb.supKey.length + lb.reqKey.length ≤ 2) &&
    lb.supKey.all (fun p => decide (p.1 < 77) && c9aIsSupPol ⟨p.1 % 192, Nat.mod_lt _ (by omega)⟩ && decide (p.2 < 2)) &&
    lb.reqKey.all (fun p => decide (p.1 < 123) && !c9aIsSupPol ⟨p.1 % 192, Nat.mod_lt _ (by omega)⟩ && decide (p.2 < 3)) &&
    lb.poly.all (fun x => decide (x.1 < 70)) &&
    lb.rowIdxs.all (fun idx =>
      decide (idx < n) &&
      let rp := b8Get4 (default, 0, 0) rowT idx
      (rp.1.leftSup.map Prod.snd == lb.supKey) &&
      (rp.1.leftReq.map Prod.snd == lb.reqKey)) &&
    (let sp := lb.rowIdxs.foldl (fun acc idx => Nat.add acc (b8Get4 (default, 0, 0) rowT idx).2.1) 0
     let s1 := lb.rowIdxs.foldl (fun acc idx => Nat.add acc (b8Get4 (default, 0, 0) rowT idx).2.2) 0
     Nat.beq sp (packPoly lb.poly) && Nat.blt s1 kroneckerLim && Nat.blt (polyEval1 lb.poly) kroneckerLim)) &&
  nodupB (rbins.map RightBin.reqKey) &&
  (rflat.length == n) &&
  (rflat.foldl (fun m x => m ||| (1 <<< x)) 0 == (1 <<< n) - 1) &&
  rbins.all (fun rb =>
    decide (rb.reqKey.length ≤ 2) &&
    rb.reqKey.all (fun p => decide (p.1 < 123) && !c9aIsSupPol ⟨p.1 % 192, Nat.mod_lt _ (by omega)⟩ && decide (p.2 < 3)) &&
    rb.poly.all (fun x => decide (x.1 < 70)) &&
    rb.rowIdxs.all (fun idx =>
      decide (idx < n) &&
      let rp := b8Get4 (default, 0, 0) rowT idx
      (rp.1.rightReq.map Prod.snd == rb.reqKey)) &&
    (let sp := rb.rowIdxs.foldl (fun acc idx => Nat.add acc (b8Get4 (default, 0, 0) rowT idx).2.1) 0
     let s1 := rb.rowIdxs.foldl (fun acc idx => Nat.add acc (b8Get4 (default, 0, 0) rowT idx).2.2) 0
     Nat.beq sp (packPoly rb.poly) && Nat.blt s1 kroneckerLim && Nat.blt (polyEval1 rb.poly) kroneckerLim))

theorem blockBins_ok_0 : checkBlockBins 0 = true := by decide +kernel
theorem blockBins_ok_1 : checkBlockBins 1 = true := by decide +kernel
theorem blockBins_ok_2 : checkBlockBins 2 = true := by decide +kernel
theorem blockBins_ok_3 : checkBlockBins 3 = true := by decide +kernel
theorem blockBins_ok_4 : checkBlockBins 4 = true := by decide +kernel

/-! ## 4. Direct-`addAtIdx` Exact Request Cost Verification (`reqSumVecAt`) -/

def zero37 : ℕ × List ℕ := (0, List.replicate 36 0)
def unit37 : ℕ × List ℕ := (1, List.replicate 36 0)

def vAdd37 (x y : ℕ × List ℕ) : ℕ × List ℕ :=
  (x.1 + y.1, C9a.Bilateral.vecAdd x.2 y.2)

def vScale37 (c : ℕ) (x : ℕ × List ℕ) : ℕ × List ℕ :=
  (c * x.1, x.2.map (c * ·))

def vCross37 (x y : ℕ × List ℕ) : ℕ × List ℕ :=
  (x.1 * y.1, List.zipWith (fun a b => x.1 * b + a * y.1) x.2 y.2)

def descTermCostWith (vt : T8 ℕ) (probNum : ℕ) (d : ReqDesc) (rs : List Bool) (p : Poly) : ℕ :=
  let parIdxs := descParIndices d
  let xProd := parIdxs.foldl (fun acc i =>
    let pool0 := (d.entries[i]!).toNat - 1
    let roleBit := if rs[i]! then 1 else 0
    acc * C9a.Bilateral.xVec[2 * pool0 + roleBit]!) 1
  let den := (if d.isCoupled then 1 else c9aPROB) * c9aD ^ parIdxs.length
  (probNum * wtPolyFast vt p * xProd) / den

/-- Add `(cost, cost * parDemand(d, rs))` directly into `acc` using `addAtIdx` (only `≤ 6` updates). -/
def addTermDemand (cost : ℕ) (d : ReqDesc) (rs : List Bool) (acc : ℕ × List ℕ) : ℕ × List ℕ :=
  (acc.1 + cost, (descParIndices d).foldl (fun v i =>
    let pool0 := (d.entries[i]!).toNat - 1
    let roleBit := if rs[i]! then 1 else 0
    C9a.Bilateral.addAtIdx (2 * pool0 + roleBit) cost v) acc.2)

/-- Exact 37-vector request sum using literal `vPowData` and literal `shapeTablesData`. -/
def computeReqSumVecFast (g c : ℕ) : ℕ × List ℕ :=
  if hg : g < 77 then
    let gP : Pol := ⟨g, by omega⟩
    if c9aIsSupPol gP then zero37
    else
      (policies[g]!).foldr (fun pi acc =>
        if hsid : pi.shapeId < 92 then
          let d : ReqDesc := ⟨⟨pi.shapeId, hsid⟩, pi.entries, false, pi.distPos.toNat, 0, ⟨0, by omega⟩, ⟨1, by omega⟩⟩
          (b8Get3 [] shapeTablesData pi.shapeId).foldr (fun (rs, p) subAcc =>
            if descKindOfRoles d rs == ⟨c % 3, Nat.mod_lt _ (by omega)⟩ then
              addTermDemand (descTermCostWith vPowData pi.probNum d rs p) d rs subAcc
            else subAcc) acc
        else acc) zero37
  else if hcpl : g < 123 then
    let cp := couplings[g - 77]!
    if hsid : cp.shapeId < 92 then
      let sA : Slot := if cp.slotA == 1 then ⟨1, by omega⟩ else ⟨2, by omega⟩
      let sB : Slot := if cp.slotB == 1 then ⟨1, by omega⟩ else ⟨2, by omega⟩
      let d : ReqDesc := ⟨⟨cp.shapeId, hsid⟩, cp.entries, true, cp.posJ, cp.posK, sA, sB⟩
      (b8Get3 [] shapeTablesData cp.shapeId).foldr (fun (rs, p) subAcc =>
        if descKindOfRoles d rs == ⟨c % 3, Nat.mod_lt _ (by omega)⟩ then
          addTermDemand (descTermCostWith vPowData 1 d rs p) d rs subAcc
        else subAcc) zero37
    else zero37
  else zero37

theorem reqSumVec_ok_0 :
    (List.range 41).all (fun g => (List.range 3).all fun c => computeReqSumVecFast g c == reqSumVecAt g c) = true := by
  decide +kernel

theorem reqSumVec_ok_1 :
    (List.range 41).all (fun i => let g := i + 41; (List.range 3).all fun c => computeReqSumVecFast g c == reqSumVecAt g c) = true := by
  decide +kernel

theorem reqSumVec_ok_2 :
    (List.range 41).all (fun i => let g := i + 82; (List.range 3).all fun c => computeReqSumVecFast g c == reqSumVecAt g c) = true := by
  decide +kernel

/-! ## 5. Exact 3-Case `binMass37`, Literal `rightBlockVecData0..4`, & Bilinear 295-Row Aggregation -/

def binMass37 (vt : T8 ℕ) (supLen : ℕ) (reqKey : List (ℕ × ℕ)) (p : Poly) : ℕ × List ℕ :=
  let w := wtPolyFast vt p * c9aG ^ (2 - supLen - reqKey.length)
  match reqKey with
  | [] => (w, List.replicate 36 0)
  | [(g1, c1)] => vScale37 w (reqSumVecAt g1 c1)
  | [(g1, c1), (g2, c2)] => vScale37 w (vCross37 (reqSumVecAt g1 c1) (reqSumVecAt g2 c2))
  | _ => reqKey.foldl (fun acc rc => vCross37 acc (reqSumVecAt rc.1 rc.2)) (w, List.replicate 36 0)

def rightBlockVec (vt : T8 ℕ) (b : ℕ) : ℕ × List ℕ :=
  (allRightBins[b]!).foldr (fun rb acc => vAdd37 (binMass37 vt 0 rb.reqKey rb.poly) acc) zero37

def rightBlockVecData : ℕ → ℕ × List ℕ
  | 0 => rightBlockVecData0
  | 1 => rightBlockVecData1
  | 2 => rightBlockVecData2
  | 3 => rightBlockVecData3
  | _ => rightBlockVecData4

def rightBlockNat : ℕ → ℕ
  | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 4 | _ => 1

theorem rightBlockVec_ok_0 : rightBlockVec vPowData 0 = rightBlockVecData 0 := by decide +kernel
theorem rightBlockVec_ok_1 : rightBlockVec vPowData 1 = rightBlockVecData 1 := by decide +kernel
theorem rightBlockVec_ok_2 : rightBlockVec vPowData 2 = rightBlockVecData 2 := by decide +kernel
theorem rightBlockVec_ok_3 : rightBlockVec vPowData 3 = rightBlockVecData 3 := by decide +kernel
theorem rightBlockVec_ok_4 : rightBlockVec vPowData 4 = rightBlockVecData 4 := by decide +kernel

def leftBinTree0 : T8 LeftBin := b8OfList3 default leftBins0
def leftBinTree1 : T8 LeftBin := b8OfList3 default leftBins1
def leftBinTree2 : T8 LeftBin := b8OfList3 default leftBins2
def leftBinTree3 : T8 LeftBin := b8OfList3 default leftBins3
def leftBinTree4 : T8 LeftBin := b8OfList3 default leftBins4

def getLeftBinFast (bp lIdx : ℕ) : LeftBin :=
  match bp with
  | 0 => b8Get3 default leftBinTree0 lIdx
  | 1 => b8Get3 default leftBinTree1 lIdx
  | 2 => b8Get3 default leftBinTree2 lIdx
  | 3 => b8Get3 default leftBinTree3 lIdx
  | _ => b8Get3 default leftBinTree4 lIdx

def binSigList (lb : LeftBin) : List ℕ :=
  lb.supKey.map fun p => 2 * supPoolOf p.1 + p.2

/-- Accumulate left-side 37-vector sum for a single `bp` within a bucket's `(bp', lIdx)` list. -/
def sumBucketForBp (bp : ℕ) : List (ℕ × ℕ) → ℕ × List ℕ
  | [] => zero37
  | (bp', lIdx) :: rest =>
    let tail := sumBucketForBp bp rest
    if bp' == bp then
      let lb := getLeftBinFast bp lIdx
      vAdd37 (binMass37 vPowData lb.supKey.length lb.reqKey lb.poly) tail
    else tail

/-- Bilinear `bp`-grouped 37-vector sum for a signature bucket (at most 5 `vCross37`s per signature!). -/
def sumBucketBilinear (supLen : ℕ) (bins : List (ℕ × ℕ)) : ℕ × List ℕ :=
  let acc := (List.range 5).foldl (fun a bp =>
    let lv := sumBucketForBp bp bins
    if lv.1 == 0 then a
    else vAdd37 a (vCross37 lv (rightBlockVecData (rightBlockNat bp)))) zero37
  vScale37 (c9aG ^ supLen) acc

def checkBucketPartition : Bool :=
  let allPairs := aggBuckets.flatMap AggBucket.bins
  (List.range 5).all fun bp =>
    let n := (allLeftBins[bp]!).length
    let idxs := (allPairs.filter fun p => p.1 == bp).map Prod.snd
    decide (n ≤ 512) &&
    (idxs.length == n) &&
    (idxs.foldl (fun m x => m ||| (1 <<< x)) 0 == (1 <<< n) - 1) &&
    idxs.all fun x => decide (x < n)

def checkBucketSigs : Bool :=
  (aggBuckets.length == C9a.Bilateral.allListingRows.length) &&
  nodupB (C9a.Bilateral.allListingRows.map C9a.Bilateral.ListingRow.sig) &&
  (aggBuckets.zip C9a.Bilateral.allListingRows).all fun (b, r) =>
    (b.sig == r.sig) &&
    decide (r.sig.length ≤ 2) &&
    r.sig.all (fun t => decide (t < 36)) &&
    decide (0 < r.valV) &&
    decide (0 < C9a.Bilateral.rowC r.sig) &&
    b.bins.all fun (bp, lIdx) =>
      decide (bp < 5) &&
      decide (lIdx < (allLeftBins[bp]!).length) &&
      (binSigList (getLeftBinFast bp lIdx) == b.sig)

theorem bucket_partition_ok : checkBucketPartition = true := by decide +kernel
theorem bucket_sigs_ok : checkBucketSigs = true := by decide +kernel

theorem all_295_agg_ok_0 :
    ((aggBuckets.zip C9a.Bilateral.allListingRows).take 100).all (fun (b, r) =>
      sumBucketBilinear b.sig.length b.bins == (r.valV, r.needs)) = true := by
  decide +kernel

theorem all_295_agg_ok_1 :
    (((aggBuckets.zip C9a.Bilateral.allListingRows).drop 100).take 100).all (fun (b, r) =>
      sumBucketBilinear b.sig.length b.bins == (r.valV, r.needs)) = true := by
  decide +kernel

theorem all_295_agg_ok_2 :
    ((aggBuckets.zip C9a.Bilateral.allListingRows).drop 200).all (fun (b, r) =>
      sumBucketBilinear b.sig.length b.bins == (r.valV, r.needs)) = true := by
  decide +kernel

end C9aShannon.AggKernel
