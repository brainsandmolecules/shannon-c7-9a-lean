module

public import C9a.PolyData

@[expose] public section

namespace C9aShannon.AggData

open C9aShannon

structure LeftBin where
  modeKind : Nat
  supKey : List (Nat × Nat)
  reqKey : List (Nat × Nat)
  rowIdxs : List Nat
  poly : Poly
  deriving Repr, BEq, Inhabited

structure RightBin where
  reqKey : List (Nat × Nat)
  rowIdxs : List Nat
  poly : Poly
  deriving Repr, BEq, Inhabited

structure AggBucket where
  sig : List Nat
  bins : List (Nat × Nat)
  deriving Repr, BEq, Inhabited

end C9aShannon.AggData
