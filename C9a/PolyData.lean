module

@[expose] public section

namespace C9aShannon

/-!
# Pure-Lean Sparse Polynomials & Exact Floor Constants (`C9a/PolyData.lean`)

Zero-Mathlib foundation shared by all data and pure-kernel verification modules so they
compile with minimal RAM (~100 MB) and zero Mathlib `.olean` loading overhead.
-/

/-- Sparse univariate polynomial stored as `(degree, coefficient)` pairs (in 5-letter group units). -/
abbrev Poly := List (Nat × Nat)

/-- Fuel-bounded structurally recursive polynomial addition (reduces cleanly in `decide +kernel`). -/
def polyAddFuel : Nat → Poly → Poly → Poly
  | 0, _, _ => []
  | _ + 1, [], q => q
  | _ + 1, p, [] => p
  | k + 1, (d1, c1) :: p, (d2, c2) :: q =>
    if Nat.blt d1 d2 then (d1, c1) :: polyAddFuel k p ((d2, c2) :: q)
    else if Nat.blt d2 d1 then (d2, c2) :: polyAddFuel k ((d1, c1) :: p) q
    else
      let c := c1 + c2
      if Nat.beq c 0 then polyAddFuel k p q else (d1, c) :: polyAddFuel k p q

/-- Add two sorted-degree polynomials, merging matching degrees and dropping zeros. -/
def polyAdd (p q : Poly) : Poly :=
  polyAddFuel (p.length + q.length + 1) p q

/-- Multiply all coefficients of a polynomial by `c` (returning `[]` if `c = 0`). -/
def polyScale (c : Nat) : Poly → Poly
  | [] => []
  | (d, v) :: rest =>
    if Nat.beq c 0 then [] else (d, c * v) :: polyScale c rest

/-- Shift all degrees of a polynomial by `k`. -/
def polyShift (k : Nat) : Poly → Poly
  | [] => []
  | (d, v) :: rest => (d + k, v) :: polyShift k rest

/-- Multiply two polynomials. -/
def polyMul : Poly → Poly → Poly
  | [], _ => []
  | (d, c) :: p, q => polyAdd (polyShift d (polyScale c q)) (polyMul p q)

/-- Sum a list of polynomials. -/
def polySum : List Poly → Poly
  | [] => []
  | p :: ps => polyAdd p (polySum ps)

/-- Numerator of `recordBound = 3258852557788651000000000000000 / 10^30`. -/
def c9aA0 : Nat := 3258852557788651000000000000000
def c9aD : Nat := 10 ^ 30
def c9aG : Nat := 10 ^ 45
def c9aPROB : Nat := 10 ^ 42
def c9aV0 : Nat := 10 ^ 350
def c9aShift : Nat := 10 ^ 305

/-- Recursive exact floor powers `v[d] = ⌊...⌋ ≤ 10^350 * (D / a0)^(5 * d)`. -/
def vPow : Nat → Nat
  | 0 => c9aV0
  | d + 1 => vPow d * c9aD ^ 5 / c9aA0 ^ 5

/-- Exact integer polynomial floor-valuation `wtPoly p = ⌊(∑ vPow d * c) / 10^305⌋`. -/
def wtPolySum : Poly → Nat
  | [] => 0
  | (d, c) :: rest => vPow d * c + wtPolySum rest

def wtPoly (p : Poly) : Nat := wtPolySum p / c9aShift

/-- 4-bucket polynomial histogram `(m0, m1, m2, m3)`. -/
structure Hist4Poly where
  m0 : Poly
  m1 : Poly
  m2 : Poly
  m3 : Poly
  deriving DecidableEq, Inhabited

def Hist4Poly.get (h : Hist4Poly) : Fin 4 → Poly
  | ⟨0, _⟩ => h.m0
  | ⟨1, _⟩ => h.m1
  | ⟨2, _⟩ => h.m2
  | ⟨3, _⟩ => h.m3

def Hist4Poly.add (a b : Hist4Poly) : Hist4Poly :=
  ⟨polyAdd a.m0 b.m0, polyAdd a.m1 b.m1, polyAdd a.m2 b.m2, polyAdd a.m3 b.m3⟩

def Hist4Poly.roleP (h : Hist4Poly) : Poly := polyAdd h.m1 h.m3
def Hist4Poly.roleQ (h : Hist4Poly) : Poly := polyAdd h.m0 h.m2
def Hist4Poly.total (h : Hist4Poly) : Poly := polyAdd h.roleP h.roleQ

/-- Convolution of two 4-bucket histograms under `combineMask`. -/
def Hist4Poly.conv (a b : Hist4Poly) : Hist4Poly :=
  let m0 := polySum [
    polyMul a.m0 b.m0, polyMul a.m0 b.m1, polyMul a.m0 b.m2, polyMul a.m0 b.m3,
    polyMul a.m1 b.m0, polyMul a.m2 b.m0, polyMul a.m3 b.m0]
  let m1 := polyAdd (polyMul a.m1 b.m1) (polyMul a.m2 b.m2)
  let m2 := polyAdd (polyMul a.m1 b.m2) (polyMul a.m2 b.m1)
  let m3 := polySum [
    polyMul a.m1 b.m3, polyMul a.m2 b.m3, polyMul a.m3 b.m1, polyMul a.m3 b.m2, polyMul a.m3 b.m3]
  ⟨m0, m1, m2, m3⟩

end C9aShannon
