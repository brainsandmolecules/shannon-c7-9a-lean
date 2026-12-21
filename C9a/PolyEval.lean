module

public import C9a.BilateralSpec
public import C9a.FiveCycle5D

@[expose] public section

namespace C9aShannon

/-!
# Polynomial Valuations, Floor Bounds, Contact-Parity Algebra & `CodedBlock` (`C9a/PolyEval.lean`)

Provides the exact shared machinery for Constant 9a Layer 3:
1. Canonical sparse degree-coefficient polynomials `Poly := List (ℕ × ℕ)` with exact real
   evaluation `polyEval t p = ∑ (d, c) ∈ p, c * (t⁻¹)^(5 * d)` and linearity/multiplicativity.
2. Exact integer floor-valuation `wtPoly` at `a0 / D = recordBound` with proven upper bound
   `(wtPoly p : ℝ) / G ≤ polyEval recordBound p`.
3. 4-bucket parity contact mask algebra (`combineMask`, `wordContactMask`, `wordContactMask_odd_sep`)
   and the `CodedBlock` abstraction closed under wildcards, 5D leaves, Cartesian products, and
   separated unions.
-/

/-! ## 1. Canonical Sparse Polynomials (`Poly`) -/

/-- Sparse univariate polynomial stored as `(degree, coefficient)` pairs (in 5-letter group units). -/
abbrev Poly := List (ℕ × ℕ)

/-- Real valuation of a polynomial at rate `t`: each degree `d` carries weight `(t⁻¹)^(5 * d)`. -/
noncomputable def polyEval (t : ℝ) : Poly → ℝ
  | [] => 0
  | (d, c) :: rest => (c : ℝ) * (t⁻¹) ^ (5 * d) + polyEval t rest

/-- Fuel-bounded structurally recursive polynomial addition (reduces cleanly in `decide +kernel`). -/
def polyAddFuel : ℕ → Poly → Poly → Poly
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
def polyScale (c : ℕ) : Poly → Poly
  | [] => []
  | (d, v) :: rest =>
    if Nat.beq c 0 then [] else (d, c * v) :: polyScale c rest

/-- Shift all degrees of a polynomial by `k`. -/
def polyShift (k : ℕ) : Poly → Poly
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

lemma polyEval_addFuel (t : ℝ) :
    ∀ (k : ℕ) (p q : Poly), p.length + q.length < k →
      polyEval t (polyAddFuel k p q) = polyEval t p + polyEval t q
  | 0, _, _, hk => by omega
  | _ + 1, [], q, _ => by simp [polyAddFuel, polyEval]
  | _ + 1, p, [], _ => by cases p <;> simp [polyAddFuel, polyEval]
  | k + 1, (d1, c1) :: p, (d2, c2) :: q, hk => by
    simp only [List.length_cons] at hk
    unfold polyAddFuel
    by_cases hlt : Nat.blt d1 d2 = true
    · simp only [hlt, ↓reduceIte, polyEval]
      rw [polyEval_addFuel t k p ((d2, c2) :: q) (by simp; omega)]
      simp only [polyEval]; ring
    · by_cases hgt : Nat.blt d2 d1 = true
      · simp only [hlt, hgt, Bool.false_eq_true, ↓reduceIte, polyEval]
        rw [polyEval_addFuel t k ((d1, c1) :: p) q (by simp; omega)]
        simp only [polyEval]; ring
      · have h1 : ¬ d1 < d2 := fun h => hlt (Nat.blt_eq.mpr h)
        have h2 : ¬ d2 < d1 := fun h => hgt (Nat.blt_eq.mpr h)
        have hdeq : d1 = d2 := by omega
        subst hdeq
        simp only [hlt, Bool.false_eq_true, ↓reduceIte]
        by_cases hcz : Nat.beq (c1 + c2) 0 = true
        · simp only [hcz, ↓reduceIte]
          have hc0 : c1 + c2 = 0 := Nat.eq_of_beq_eq_true hcz
          have hc1 : c1 = 0 := by omega
          have hc2 : c2 = 0 := by omega
          subst hc1; subst hc2
          rw [polyEval_addFuel t k p q (by omega)]
          simp only [polyEval, Nat.cast_zero, zero_mul, zero_add]
        · simp only [hcz, Bool.false_eq_true, ↓reduceIte, polyEval]
          rw [polyEval_addFuel t k p q (by omega)]
          push_cast; ring

lemma polyEval_add (t : ℝ) (p q : Poly) :
    polyEval t (polyAdd p q) = polyEval t p + polyEval t q :=
  polyEval_addFuel t (p.length + q.length + 1) p q (by omega)

lemma polyEval_scale (t : ℝ) (c : ℕ) (p : Poly) :
    polyEval t (polyScale c p) = (c : ℝ) * polyEval t p := by
  induction p with
  | nil => simp [polyScale, polyEval]
  | cons a p ih =>
    rcases a with ⟨d, v⟩
    unfold polyScale
    by_cases hc : Nat.beq c 0 = true
    · simp only [hc, ↓reduceIte]
      have hc0 : c = 0 := Nat.eq_of_beq_eq_true hc
      subst hc0; simp [polyEval]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, polyEval, ih, Nat.cast_mul]; ring

lemma polyEval_shift (t : ℝ) (k : ℕ) (p : Poly) :
    polyEval t (polyShift k p) = (t⁻¹) ^ (5 * k) * polyEval t p := by
  induction p with
  | nil => simp [polyShift, polyEval]
  | cons a p ih =>
    rcases a with ⟨d, v⟩
    simp only [polyShift, polyEval, ih]
    have hpow : (t⁻¹) ^ (5 * (d + k)) = (t⁻¹) ^ (5 * k) * (t⁻¹) ^ (5 * d) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]; ring

lemma polyEval_mul (t : ℝ) (p q : Poly) :
    polyEval t (polyMul p q) = polyEval t p * polyEval t q := by
  induction p with
  | nil => simp [polyMul, polyEval]
  | cons a p ih =>
    rcases a with ⟨d, c⟩
    simp only [polyMul, polyEval_add, polyEval_shift, polyEval_scale, ih, polyEval]
    ring

lemma polyEval_sum (t : ℝ) (ps : List Poly) :
    polyEval t (polySum ps) = (ps.map (polyEval t)).sum := by
  induction ps with
  | nil => simp [polySum, polyEval]
  | cons p ps ih => simp [polySum, polyEval_add, ih]

lemma polyEval_nonneg {t : ℝ} (ht : 0 ≤ t) (p : Poly) : 0 ≤ polyEval t p := by
  induction p with
  | nil => simp [polyEval]
  | cons a p ih =>
    rcases a with ⟨d, c⟩
    simp only [polyEval]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg c) (pow_nonneg (inv_nonneg.mpr ht) _)) ih

/-! ## 2. Exact Integer Floor-Valuation & Upper Bound at `recordBound` -/

/-- Numerator of `recordBound = 3258852126674133110000000000000 / 10^30`. -/
def c9aA0 : ℕ := 3258852126674133110000000000000
def c9aD : ℕ := 10 ^ 30
def c9aG : ℕ := 10 ^ 45
def c9aPROB : ℕ := 10 ^ 42
def c9aV0 : ℕ := 10 ^ 350
def c9aShift : ℕ := 10 ^ 305

lemma recordBound_eq_div : recordBound = (c9aA0 : ℝ) / (c9aD : ℝ) := by
  unfold recordBound c9aA0 c9aD
  norm_num

lemma recordBound_ge_one : (1 : ℝ) ≤ recordBound := by
  unfold recordBound; norm_num

lemma recordBound_pos : (0 : ℝ) < recordBound :=
  lt_of_lt_of_le zero_lt_one recordBound_ge_one

/-- Recursive exact floor powers `v[d] = ⌊...⌋ ≤ 10^350 * (D / a0)^(5 * d)`. -/
def vPow : ℕ → ℕ
  | 0 => c9aV0
  | d + 1 => vPow d * c9aD ^ 5 / c9aA0 ^ 5

lemma vPow_le_real (d : ℕ) :
    (vPow d : ℝ) ≤ (c9aV0 : ℝ) * (recordBound⁻¹) ^ (5 * d) := by
  induction d with
  | zero => rw [vPow, Nat.mul_zero, pow_zero, mul_one]
  | succ d ih =>
    have ha0_pos : (0 : ℝ) < (c9aA0 : ℝ) ^ 5 := by unfold c9aA0; positivity
    have hdiv : ((vPow d * c9aD ^ 5 / c9aA0 ^ 5 : ℕ) : ℝ) ≤
        ((vPow d * c9aD ^ 5 : ℕ) : ℝ) / ((c9aA0 ^ 5 : ℕ) : ℝ) :=
      Nat.cast_div_le
    have hinv : recordBound⁻¹ = (c9aD : ℝ) / (c9aA0 : ℝ) := by
      rw [recordBound_eq_div, inv_div]
    have hstep : (vPow d : ℝ) * ((c9aD : ℝ) ^ 5 / (c9aA0 : ℝ) ^ 5) ≤
        (c9aV0 : ℝ) * (recordBound⁻¹) ^ (5 * (d + 1)) := by
      have hpow : (recordBound⁻¹) ^ (5 * (d + 1)) =
          (recordBound⁻¹) ^ (5 * d) * ((c9aD : ℝ) ^ 5 / (c9aA0 : ℝ) ^ 5) := by
        rw [Nat.mul_add, pow_add, hinv, Nat.mul_one, div_pow, div_pow]
      rw [hpow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ih (by positivity)
    calc (vPow (d + 1) : ℝ)
        = ((vPow d * c9aD ^ 5 / c9aA0 ^ 5 : ℕ) : ℝ) := rfl
      _ ≤ ((vPow d * c9aD ^ 5 : ℕ) : ℝ) / ((c9aA0 ^ 5 : ℕ) : ℝ) := hdiv
      _ = (vPow d : ℝ) * ((c9aD : ℝ) ^ 5 / (c9aA0 : ℝ) ^ 5) := by push_cast; ring
      _ ≤ (c9aV0 : ℝ) * (recordBound⁻¹) ^ (5 * (d + 1)) := hstep

/-- Exact integer polynomial floor-valuation `wtPoly p = ⌊(∑ vPow d * c) / 10^305⌋`. -/
def wtPolySum : Poly → ℕ
  | [] => 0
  | (d, c) :: rest => vPow d * c + wtPolySum rest

def wtPoly (p : Poly) : ℕ := wtPolySum p / c9aShift

lemma wtPolySum_le_real (p : Poly) :
    (wtPolySum p : ℝ) ≤ (c9aV0 : ℝ) * polyEval recordBound p := by
  induction p with
  | nil => rw [wtPolySum, polyEval, Nat.cast_zero, mul_zero]
  | cons a p ih =>
    rcases a with ⟨d, c⟩
    simp only [wtPolySum, polyEval, Nat.cast_add, Nat.cast_mul]
    have h1 : (vPow d : ℝ) * (c : ℝ) ≤ (c9aV0 : ℝ) * ((c : ℝ) * (recordBound⁻¹) ^ (5 * d)) := by
      have hv := vPow_le_real d
      have hm := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg c)
      linarith
    linarith

/-- **Key Floor-Valuation Upper Bound**: `(wtPoly p : ℝ) / G ≤ polyEval recordBound p`! -/
theorem wtPoly_div_G_le (p : Poly) :
    (wtPoly p : ℝ) / (c9aG : ℝ) ≤ polyEval recordBound p := by
  have hG_pos : (0 : ℝ) < (c9aG : ℝ) := by unfold c9aG; positivity
  have hSh_pos : (0 : ℝ) < (c9aShift : ℝ) := by unfold c9aShift; positivity
  have hdiv : (wtPoly p : ℝ) ≤ (wtPolySum p : ℝ) / (c9aShift : ℝ) := Nat.cast_div_le
  have hsum := wtPolySum_le_real p
  have hscale : (c9aV0 : ℝ) / ((c9aShift : ℝ) * (c9aG : ℝ)) = 1 := by
    have hnat : c9aV0 = c9aShift * c9aG := by
      unfold c9aV0 c9aShift c9aG; rw [← pow_add]
    rw [hnat, Nat.cast_mul, div_self (mul_pos hSh_pos hG_pos).ne']
  calc (wtPoly p : ℝ) / (c9aG : ℝ)
      ≤ ((wtPolySum p : ℝ) / (c9aShift : ℝ)) / (c9aG : ℝ) :=
        div_le_div_of_nonneg_right hdiv hG_pos.le
    _ = (wtPolySum p : ℝ) / ((c9aShift : ℝ) * (c9aG : ℝ)) := by rw [div_div]
    _ ≤ ((c9aV0 : ℝ) * polyEval recordBound p) / ((c9aShift : ℝ) * (c9aG : ℝ)) :=
        div_le_div_of_nonneg_right hsum (mul_pos hSh_pos hG_pos).le
    _ = ((c9aV0 : ℝ) / ((c9aShift : ℝ) * (c9aG : ℝ))) * polyEval recordBound p := by ring
    _ = polyEval recordBound p := by rw [hscale, one_mul]

/-! ## 3. 4-Bucket Parity Contact Algebra (`Hist4Poly` & `CodedBlock`) -/

/-- Contact mask combination table (`0..3`, bit 0 = contacts even, bit 1 = contacts odd). -/
def combineMask (a b : Fin 4) : Fin 4 :=
  match a.val, b.val with
  | 0, _ => ⟨0, by omega⟩
  | _, 0 => ⟨0, by omega⟩
  | 1, y => ⟨y % 4, Nat.mod_lt _ (by omega)⟩
  | x, 1 => ⟨x % 4, Nat.mod_lt _ (by omega)⟩
  | 2, 2 => ⟨1, by omega⟩
  | _, _ => ⟨3, by omega⟩

lemma combineMask_assoc (a b c : Fin 4) :
    combineMask (combineMask a b) c = combineMask a (combineMask b c) := by
  revert a b c; decide

lemma combineMask_one_left (a : Fin 4) : combineMask ⟨1, by omega⟩ a = a := by
  revert a; decide

lemma combineMask_one_right (a : Fin 4) : combineMask a ⟨1, by omega⟩ = a := by
  revert a; decide

/-- Bit-membership of parity `p : Bool` (`false` = even / bit 0, `true` = odd / bit 1) in mask `m`. -/
def maskHasParity (m : Fin 4) (p : Bool) : Bool :=
  if p then decide (m.val = 2 ∨ m.val = 3) else decide (m.val = 1 ∨ m.val = 3)

lemma maskHasParity_combine (a b : Fin 4) (p q : Bool)
    (ha : maskHasParity a p = true) (hb : maskHasParity b q = true) :
    maskHasParity (combineMask a b) (xor p q) = true := by
  revert a b p q ha hb; decide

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

lemma Hist4Poly.add_eval (t : ℝ) (a b : Hist4Poly) (m : Fin 4) :
    polyEval t ((a.add b).get m) = polyEval t (a.get m) + polyEval t (b.get m) := by
  fin_cases m <;> simp [Hist4Poly.add, Hist4Poly.get, polyEval_add]

lemma Hist4Poly.conv_eval (t : ℝ) (a b : Hist4Poly) (m : Fin 4) :
    polyEval t ((a.conv b).get m) =
      ∑ i : Fin 4, ∑ j : Fin 4,
        if combineMask i j = m then polyEval t (a.get i) * polyEval t (b.get j) else 0 := by
  fin_cases m <;>
    simp [Hist4Poly.conv, Hist4Poly.get, combineMask, Fin.sum_univ_four,
      polyEval_sum, polyEval_add, polyEval_mul] <;> ring

section ContactGeometry

variable (S_even S_odd : Finset (Fin 5 → Fin 7))

/-- Whether a 5-letter partial word `u : PartialWord (Fin 5)` is non-separated from some `y ∈ S`. -/
noncomputable def groupTouches (S : Finset (Fin 5 → Fin 7)) (u : PartialWord (Fin 5)) : Bool :=
  open scoped Classical in
  decide (∃ y ∈ S, ¬ PWSeparated u (fun j => some (y j)))

/-- Contact mask of a single 5-letter partial group against `(S_even, S_odd)`. -/
noncomputable def groupMask (u : PartialWord (Fin 5)) : Fin 4 :=
  let b0 := if groupTouches S_even u then 1 else 0
  let b1 := if groupTouches S_odd u then 2 else 0
  ⟨b0 + b1, by
    have h0 : b0 ≤ 1 := by dsimp [b0]; split_ifs <;> omega
    have h1 : b1 ≤ 2 := by dsimp [b1]; split_ifs <;> omega
    omega⟩

lemma groupMask_hasParity_of_not_sep {u : PartialWord (Fin 5)} {y : Fin 5 → Fin 7} {p : Bool}
    (hy : if p then y ∈ S_odd else y ∈ S_even)
    (hns : ¬ PWSeparated u (fun j => some (y j))) :
    maskHasParity (groupMask S_even S_odd u) p = true := by
  open scoped Classical in
  cases p with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hy
    have ht : groupTouches S_even u = true := by
      unfold groupTouches; rw [decide_eq_true_eq]; exact ⟨y, hy, hns⟩
    unfold maskHasParity groupMask
    simp only [Bool.false_eq_true, ↓reduceIte, ht, decide_eq_true_eq]
    split_ifs <;> omega
  | true =>
    simp only [↓reduceIte] at hy
    have ht : groupTouches S_odd u = true := by
      unfold groupTouches; rw [decide_eq_true_eq]; exact ⟨y, hy, hns⟩
    unfold maskHasParity groupMask
    simp only [↓reduceIte, ht, decide_eq_true_eq]
    split_ifs <;> omega

lemma groupMask_emptyPW (hE : S_even.Nonempty) (hO : S_odd.Nonempty) :
    groupMask S_even S_odd (emptyPW (Fin 5)) = ⟨3, by omega⟩ := by
  open scoped Classical in
  rcases hE with ⟨ye, hye⟩
  rcases hO with ⟨yo, hyo⟩
  have hne : ¬ PWSeparated (emptyPW (Fin 5)) (fun j => some (ye j)) := by
    rintro ⟨j, a, _, ha, _, _⟩; cases ha
  have hno : ¬ PWSeparated (emptyPW (Fin 5)) (fun j => some (yo j)) := by
    rintro ⟨j, a, _, ha, _, _⟩; cases ha
  have htE : groupTouches S_even (emptyPW (Fin 5)) = true := by
    unfold groupTouches; rw [decide_eq_true_eq]; exact ⟨ye, hye, hne⟩
  have htO : groupTouches S_odd (emptyPW (Fin 5)) = true := by
    unfold groupTouches; rw [decide_eq_true_eq]; exact ⟨yo, hyo, hno⟩
  ext; simp [groupMask, htE, htO]

/-- Contact mask of a width-`w` partial word `u : Word5 w`, computed by folding `combineMask`. -/
noncomputable def wordContactMask {w : ℕ} (u : Word5 w) : Fin 4 :=
  (List.finRange w).foldl
    (fun acc g => combineMask acc (groupMask S_even S_odd (fun j => u (g, j))))
    ⟨1, by omega⟩

private lemma foldl_combineMask_shift (l : List (Fin 4)) (acc : Fin 4) :
    l.foldl combineMask acc = combineMask acc (l.foldl combineMask ⟨1, by omega⟩) := by
  induction l generalizing acc with
  | nil => exact (combineMask_one_right acc).symm
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (combineMask ⟨1, by omega⟩ x), combineMask_one_left, combineMask_assoc]

/-- Concatenate two `Word5` partial words of widths `w₁` and `w₂`. -/
def concatWord5 {w₁ w₂ : ℕ} (u : Word5 w₁) (v : Word5 w₂) : Word5 (w₁ + w₂) :=
  fun ⟨g, j⟩ =>
    if h : g.val < w₁ then u (⟨g.val, h⟩, j)
    else v (⟨g.val - w₁, by omega⟩, j)

lemma specCount_concatWord5 {w₁ w₂ : ℕ} (u : Word5 w₁) (v : Word5 w₂) :
    specCount (concatWord5 u v) = specCount u + specCount v := by
  unfold specCount
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun j _ => ?_
    simp [concatWord5, g.isLt]
  · refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun j _ => ?_
    have hge : ¬ (w₁ + g.val < w₁) := by omega
    simp only [concatWord5, Fin.val_natAdd, hge, ↓reduceDIte]
    have hsub : (⟨w₁ + g.val - w₁, by omega⟩ : Fin w₂) = g := Fin.ext (Nat.add_sub_cancel_left w₁ g.val)
    rw [hsub]

lemma concatWord5_inj {w₁ w₂ : ℕ} {u₁ u₂ : Word5 w₁} {v₁ v₂ : Word5 w₂}
    (h : concatWord5 u₁ v₁ = concatWord5 u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  constructor
  · funext ⟨g, j⟩
    have := congrFun h (⟨g.val, by omega⟩, j)
    simpa [concatWord5, g.isLt] using this
  · funext ⟨g, j⟩
    have hge : ¬ (w₁ + g.val < w₁) := by omega
    have hsub : w₁ + g.val - w₁ = g.val := by omega
    have := congrFun h (⟨w₁ + g.val, by omega⟩, j)
    simp only [concatWord5, hge, ↓reduceDIte] at this
    simpa [hsub] using this

lemma pwSeparated_concatWord5_left {w₁ w₂ : ℕ} {u₁ u₂ : Word5 w₁} {v₁ v₂ : Word5 w₂}
    (h : PWSeparated u₁ u₂) : PWSeparated (concatWord5 u₁ v₁) (concatWord5 u₂ v₂) := by
  rcases h with ⟨⟨g, j⟩, a, b, h1, h2, hna⟩
  exact ⟨(⟨g.val, by omega⟩, j), a, b, by simp [concatWord5, g.isLt, h1],
    by simp [concatWord5, g.isLt, h2], hna⟩

lemma pwSeparated_concatWord5_right {w₁ w₂ : ℕ} {u₁ u₂ : Word5 w₁} {v₁ v₂ : Word5 w₂}
    (h : PWSeparated v₁ v₂) : PWSeparated (concatWord5 u₁ v₁) (concatWord5 u₂ v₂) := by
  rcases h with ⟨⟨g, j⟩, a, b, h1, h2, hna⟩
  have hge : ¬ (w₁ + g.val < w₁) := by omega
  refine ⟨(⟨w₁ + g.val, by omega⟩, j), a, b, ?_, ?_, hna⟩
  · simp only [concatWord5, hge, ↓reduceDIte]
    have hsub : (⟨w₁ + g.val - w₁, by omega⟩ : Fin w₂) = g := Fin.ext (Nat.add_sub_cancel_left w₁ g.val)
    rw [hsub]; exact h1
  · simp only [concatWord5, hge, ↓reduceDIte]
    have hsub : (⟨w₁ + g.val - w₁, by omega⟩ : Fin w₂) = g := Fin.ext (Nat.add_sub_cancel_left w₁ g.val)
    rw [hsub]; exact h2

lemma wordContactMask_concatWord5 {w₁ w₂ : ℕ} (u : Word5 w₁) (v : Word5 w₂) :
    wordContactMask S_even S_odd (concatWord5 u v) =
    combineMask (wordContactMask S_even S_odd u) (wordContactMask S_even S_odd v) := by
  unfold wordContactMask
  have hrange : List.finRange (w₁ + w₂) =
      (List.finRange w₁).map (fun g => ⟨g.val, by omega⟩) ++
      (List.finRange w₂).map (fun g => ⟨w₁ + g.val, by omega⟩) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_finRange]
      by_cases hi : i < w₁
      · rw [List.getElem_append_left (by simp [hi])]; simp
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
        apply Fin.ext; simp only [Fin.val_cast]; omega
  rw [hrange, List.foldl_append]
  have hleft :
      ((List.finRange w₁).map (fun g : Fin w₁ => (⟨g.val, by omega⟩ : Fin (w₁ + w₂)))).foldl
        (fun acc g => combineMask acc (groupMask S_even S_odd (fun j => concatWord5 u v (g, j))))
        ⟨1, by omega⟩ =
      (List.finRange w₁).foldl
        (fun acc g => combineMask acc (groupMask S_even S_odd (fun j => u (g, j))))
        ⟨1, by omega⟩ := by
    rw [List.foldl_map]
    congr 1; funext acc g
    have heq : (fun j => concatWord5 u v (⟨g.val, by omega⟩, j)) = fun j => u (g, j) := by
      funext j; simp [concatWord5, g.isLt]
    rw [heq]
  rw [hleft, List.foldl_map]
  have hright_eq : ∀ acc,
      (List.finRange w₂).foldl
        (fun acc g => combineMask acc
          (groupMask S_even S_odd (fun j => concatWord5 u v (⟨w₁ + g.val, by omega⟩, j)))) acc =
      ((List.finRange w₂).map
        (fun g => groupMask S_even S_odd (fun j => v (g, j)))).foldl combineMask acc := by
    intro acc
    rw [List.foldl_map]
    congr 1; funext a g
    have hge : ¬ (w₁ + g.val < w₁) := by omega
    have heq : (fun j => concatWord5 u v (⟨w₁ + g.val, by omega⟩, j)) = fun j => v (g, j) := by
      funext j
      simp only [concatWord5, hge, ↓reduceDIte]
      have hsub : (⟨w₁ + g.val - w₁, by omega⟩ : Fin w₂) = g := Fin.ext (Nat.add_sub_cancel_left w₁ g.val)
      rw [hsub]
    rw [heq]
  rw [hright_eq, foldl_combineMask_shift, List.foldl_map]

/-- Even-parity membership predicate `I_w`: every group lies in `S_even ∪ S_odd` with an even
    number of `S_odd` groups. -/
def InEvenSet {w : ℕ} (v : Fin w → Fin 5 → Fin 7) : Prop :=
  (∀ g : Fin w, v g ∈ S_even ∨ v g ∈ S_odd) ∧
  (open scoped Classical in (Finset.univ.filter fun g : Fin w => v g ∈ S_odd).card % 2 = 0)

/-- **Master Contact-Mask Separation Theorem**:
    If `wordContactMask S_even S_odd u` is `0` or `2`, then `u` is `PWSeparated` from EVERY
    even-parity word `v ∈ I_w`! -/
theorem wordContactMask_odd_sep {w : ℕ} {u : Word5 w}
    (hm : wordContactMask S_even S_odd u = ⟨0, by omega⟩ ∨
          wordContactMask S_even S_odd u = ⟨2, by omega⟩)
    {v : Fin w → Fin 5 → Fin 7} (hv : InEvenSet S_even S_odd v) :
    PWSeparated u (fun p => some (v p.1 p.2)) := by
  open scoped Classical in
  by_contra hns
  have hgroup : ∀ g : Fin w,
      maskHasParity (groupMask S_even S_odd (fun j => u (g, j))) (decide (v g ∈ S_odd)) = true := by
    intro g
    have hns_g : ¬ PWSeparated (fun j => u (g, j)) (fun j => some (v g j)) := by
      rintro ⟨j, a, b, ha, hb, hna⟩
      exact hns ⟨(g, j), a, b, ha, hb, hna⟩
    apply groupMask_hasParity_of_not_sep S_even S_odd _ hns_g
    by_cases ho : v g ∈ S_odd
    · simp [ho]
    · simp only [ho, decide_false, Bool.false_eq_true, ↓reduceIte]
      rcases hv.1 g with he | ho'
      · exact he
      · exact absurd ho' ho
  -- Fold invariant: `(maskHasParity acc par) = true` where `par` is XOR of `decide (v g ∈ S_odd)`!
  have hfold : ∀ (l : List (Fin w)) (acc : Fin 4) (par : Bool),
      maskHasParity acc par = true →
      maskHasParity
        (l.foldl (fun a g => combineMask a (groupMask S_even S_odd (fun j => u (g, j)))) acc)
        (l.foldl (fun b g => xor b (decide (v g ∈ S_odd))) par) = true := by
    intro l
    induction l with
    | nil => intro acc par h; exact h
    | cons g gs ih =>
      intro acc par h
      simp only [List.foldl_cons]
      exact ih _ _ (maskHasParity_combine _ _ _ _ h (hgroup g))
  have hres := hfold (List.finRange w) ⟨1, by omega⟩ false rfl
  -- Show `(List.finRange w).foldl xor false = decide (card % 2 = 1) = false`!
  have hxor_count : ∀ (l : List (Fin w)) (par : Bool),
      l.foldl (fun b g => xor b (decide (v g ∈ S_odd))) par =
      xor par (decide ((l.countP fun g => decide (v g ∈ S_odd)) % 2 = 1)) := by
    intro l
    induction l with
    | nil => intro par; simp
    | cons g gs ih =>
      intro par
      simp only [List.foldl_cons, List.countP_cons, ih]
      have hmod_step : ∀ n : ℕ, decide ((n + 1) % 2 = 1) = !decide (n % 2 = 1) := by
        intro n; by_cases h : n % 2 = 1 <;> (simp only [h, decide_true, decide_false, Bool.not_true, Bool.not_false, decide_eq_true_eq, decide_eq_false_iff_not]; omega)
      cases par <;> cases decide (v g ∈ S_odd) <;> simp [hmod_step]
  rw [hxor_count] at hres
  have hcount_eq : ((List.finRange w).countP fun g => decide (v g ∈ S_odd)) =
      (Finset.univ.filter fun g : Fin w => v g ∈ S_odd).card := by
    rw [List.countP_eq_length_filter]
    have hnodup : ((List.finRange w).filter fun g => decide (v g ∈ S_odd)).Nodup :=
      (List.nodup_finRange w).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1; ext g
    simp
  rw [hcount_eq] at hres
  have hmod0 : ((Finset.univ.filter fun g : Fin w => v g ∈ S_odd).card % 2 = 1) ↔ False := by
    have h2 := hv.2; simp only [iff_false]; omega
  have hpar_false : xor false (decide ((Finset.univ.filter fun g : Fin w => v g ∈ S_odd).card % 2 = 1)) = false := by
    simp [hmod0]
  rw [hpar_false] at hres
  change maskHasParity (wordContactMask S_even S_odd u) false = true at hres
  rcases hm with h0 | h2
  · rw [h0] at hres; simp [maskHasParity] at hres
  · rw [h2] at hres; simp [maskHasParity] at hres

/-- A certified width-`w` partial code with verified 4-bucket contact-parity polynomial histogram. -/
structure CodedBlock (w : ℕ) where
  words : Finset (Word5 w)
  valid : IsPartialCode words
  hist : Hist4Poly
  hist_ok : ∀ t : ℝ, 0 < t → ∀ m : Fin 4,
    (open scoped Classical in
      ∑ u ∈ words.filter (fun u => wordContactMask S_even S_odd u = m), (t⁻¹) ^ (specCount u)) =
    polyEval t (hist.get m)

/-- Two `CodedBlock`s of equal width are separated iff all pairs of words across them separate. -/
def BlockSep {w : ℕ} (A B : CodedBlock S_even S_odd w) : Prop :=
  ∀ u ∈ A.words, ∀ v ∈ B.words, PWSeparated u v

/-- Role `P` (`false`) subcode of a `CodedBlock`: words with contact mask `1` or `3`. -/
noncomputable def CodedBlock.roleP {w : ℕ} (A : CodedBlock S_even S_odd w) : Finset (Word5 w) :=
  open scoped Classical in
  A.words.filter fun u =>
    wordContactMask S_even S_odd u = ⟨1, by omega⟩ ∨ wordContactMask S_even S_odd u = ⟨3, by omega⟩

/-- Role `Q` (`true`) subcode of a `CodedBlock`: words with contact mask `0` or `2`. -/
noncomputable def CodedBlock.roleQ {w : ℕ} (A : CodedBlock S_even S_odd w) : Finset (Word5 w) :=
  open scoped Classical in
  A.words.filter fun u =>
    wordContactMask S_even S_odd u = ⟨0, by omega⟩ ∨ wordContactMask S_even S_odd u = ⟨2, by omega⟩

lemma CodedBlock.roleQ_sep_even {w : ℕ} (A : CodedBlock S_even S_odd w)
    {u : Word5 w} (hu : u ∈ A.roleQ) {v : Fin w → Fin 5 → Fin 7} (hv : InEvenSet S_even S_odd v) :
    PWSeparated u (fun p => some (v p.1 p.2)) := by
  open scoped Classical in
  unfold CodedBlock.roleQ at hu
  rw [Finset.mem_filter] at hu
  exact wordContactMask_odd_sep S_even S_odd hu.2 hv

lemma CodedBlock.roleP_weight {w : ℕ} (A : CodedBlock S_even S_odd w) {t : ℝ} (ht : 0 < t) :
    pwWeight t A.roleP = polyEval t A.hist.roleP := by
  open scoped Classical in
  unfold pwWeight CodedBlock.roleP Hist4Poly.roleP
  have hunion :
      (A.words.filter fun u => wordContactMask S_even S_odd u = ⟨1, by omega⟩ ∨
        wordContactMask S_even S_odd u = ⟨3, by omega⟩) =
      (A.words.filter fun u => wordContactMask S_even S_odd u = ⟨1, by omega⟩) ∪
      (A.words.filter fun u => wordContactMask S_even S_odd u = ⟨3, by omega⟩) := by
    ext u; simp [Finset.mem_union, Finset.mem_filter, and_or_left]
  have hdisj : Disjoint
      (A.words.filter fun u => wordContactMask S_even S_odd u = ⟨1, by omega⟩)
      (A.words.filter fun u => wordContactMask S_even S_odd u = ⟨3, by omega⟩) := by
    rw [Finset.disjoint_left]
    intro u h1 h3
    rw [Finset.mem_filter] at h1 h3
    rw [h1.2] at h3; cases h3.2
  rw [hunion, Finset.sum_union hdisj, polyEval_add, A.hist_ok t ht ⟨1, by omega⟩,
      A.hist_ok t ht ⟨3, by omega⟩]
  rfl

lemma CodedBlock.roleQ_weight {w : ℕ} (A : CodedBlock S_even S_odd w) {t : ℝ} (ht : 0 < t) :
    pwWeight t A.roleQ = polyEval t A.hist.roleQ := by
  open scoped Classical in
  unfold pwWeight CodedBlock.roleQ Hist4Poly.roleQ
  have hunion :
      (A.words.filter fun u => wordContactMask S_even S_odd u = ⟨0, by omega⟩ ∨
        wordContactMask S_even S_odd u = ⟨2, by omega⟩) =
      (A.words.filter fun u => wordContactMask S_even S_odd u = ⟨0, by omega⟩) ∪
      (A.words.filter fun u => wordContactMask S_even S_odd u = ⟨2, by omega⟩) := by
    ext u; simp [Finset.mem_union, Finset.mem_filter, and_or_left]
  have hdisj : Disjoint
      (A.words.filter fun u => wordContactMask S_even S_odd u = ⟨0, by omega⟩)
      (A.words.filter fun u => wordContactMask S_even S_odd u = ⟨2, by omega⟩) := by
    rw [Finset.disjoint_left]
    intro u h0 h2
    rw [Finset.mem_filter] at h0 h2
    rw [h0.2] at h2; cases h2.2
  rw [hunion, Finset.sum_union hdisj, polyEval_add, A.hist_ok t ht ⟨0, by omega⟩,
      A.hist_ok t ht ⟨2, by omega⟩]
  rfl

lemma CodedBlock.total_weight {w : ℕ} (A : CodedBlock S_even S_odd w) {t : ℝ} (ht : 0 < t) :
    pwWeight t A.words = polyEval t A.hist.total := by
  open scoped Classical in
  have hunion : A.words = A.roleP ∪ A.roleQ := by
    ext u
    simp only [Finset.mem_union, CodedBlock.roleP, CodedBlock.roleQ, Finset.mem_filter]
    constructor
    · intro hu
      have hm := (wordContactMask S_even S_odd u).isLt
      have hcases : wordContactMask S_even S_odd u = ⟨0, by omega⟩ ∨
          wordContactMask S_even S_odd u = ⟨1, by omega⟩ ∨
          wordContactMask S_even S_odd u = ⟨2, by omega⟩ ∨
          wordContactMask S_even S_odd u = ⟨3, by omega⟩ := by
        rcases wordContactMask S_even S_odd u with ⟨v, hv⟩
        interval_cases v <;> simp
      rcases hcases with h | h | h | h
      · exact Or.inr ⟨hu, Or.inl h⟩
      · exact Or.inl ⟨hu, Or.inl h⟩
      · exact Or.inr ⟨hu, Or.inr h⟩
      · exact Or.inl ⟨hu, Or.inr h⟩
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
  have hdisj : Disjoint A.roleP A.roleQ := by
    rw [Finset.disjoint_left]
    intro u hp hq
    simp only [CodedBlock.roleP, CodedBlock.roleQ, Finset.mem_filter] at hp hq
    rcases hp.2 with h1 | h3 <;> rcases hq.2 with h0 | h2
    · exact absurd (h1.symm.trans h0) (by decide)
    · exact absurd (h1.symm.trans h2) (by decide)
    · exact absurd (h3.symm.trans h0) (by decide)
    · exact absurd (h3.symm.trans h2) (by decide)
  unfold pwWeight Hist4Poly.total
  rw [hunion, Finset.sum_union hdisj, polyEval_add]
  exact congrArg₂ (· + ·) (CodedBlock.roleP_weight S_even S_odd A ht)
    (CodedBlock.roleQ_weight S_even S_odd A ht)

/-- Wildcard `CodedBlock` of width `w > 0`: singleton all-free word with mask `3` and degree `0`. -/
noncomputable def CodedBlock.wild (hE : S_even.Nonempty) (hO : S_odd.Nonempty)
    {w : ℕ} (hw : 0 < w) : CodedBlock S_even S_odd w where
  words := {emptyPW (Fin w × Fin 5)}
  valid := by
    intro u hu v hv hne
    rw [Finset.mem_singleton] at hu hv; subst hu; subst hv; exact absurd rfl hne
  hist := ⟨[], [], [], [(0, 1)]⟩
  hist_ok := by
    open scoped Classical in
    intro t _ m
    have hmask : wordContactMask S_even S_odd (emptyPW (Fin w × Fin 5)) = ⟨3, by omega⟩ := by
      unfold wordContactMask
      have hstep : ∀ (l : List (Fin w)) (acc : Fin 4), l ≠ [] →
          acc = ⟨1, by omega⟩ ∨ acc = ⟨3, by omega⟩ →
          l.foldl (fun a g => combineMask a (groupMask S_even S_odd (fun j => emptyPW (Fin w × Fin 5) (g, j)))) acc =
          ⟨3, by omega⟩ := by
        intro l
        induction l with
        | nil => intro _ hne; exact absurd rfl hne
        | cons g gs ih =>
          intro acc _ hacc
          simp only [List.foldl_cons]
          have hg : groupMask S_even S_odd (fun j => emptyPW (Fin w × Fin 5) (g, j)) = ⟨3, by omega⟩ :=
            groupMask_emptyPW S_even S_odd hE hO
          rw [hg]
          have h3 : combineMask acc ⟨3, by omega⟩ = ⟨3, by omega⟩ := by
            rcases hacc with rfl | rfl <;> rfl
          rw [h3]
          cases gs with
          | nil => rfl
          | cons g' gs' => exact ih ⟨3, by omega⟩ (List.cons_ne_nil _ _) (Or.inr rfl)
      exact hstep (List.finRange w) ⟨1, by omega⟩ (by simp [List.finRange_eq_nil_iff]; omega) (Or.inl rfl)
    fin_cases m <;>
      simp only [Finset.filter_singleton, hmask, Hist4Poly.get, polyEval] <;>
      split_ifs with h <;>
      first | (exfalso; have := congrArg Fin.val h; dsimp at this; omega) | simp [specCount_emptyPW]

/-- Separated union of two `CodedBlock`s of width `w`. -/
noncomputable def CodedBlock.union {w : ℕ} (A B : CodedBlock S_even S_odd w)
    (hsep : BlockSep S_even S_odd A B) : CodedBlock S_even S_odd w where
  words := open scoped Classical in A.words ∪ B.words
  valid := by
    open scoped Classical in
    intro u hu v hv hne
    rw [Finset.mem_union] at hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact A.valid u hu v hv hne
    · exact hsep u hu v hv
    · exact pwSeparated_symm (hsep v hv u hu)
    · exact B.valid u hu v hv hne
  hist := A.hist.add B.hist
  hist_ok := by
    open scoped Classical in
    intro t ht m
    have hdisj : Disjoint A.words B.words := by
      rw [Finset.disjoint_left]
      intro u huA huB
      exact pwSeparated_ne (hsep u huA u huB) rfl
    rw [Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj),
        Hist4Poly.add_eval, A.hist_ok t ht m, B.hist_ok t ht m]

/-- Cartesian product of two `CodedBlock`s of widths `w₁` and `w₂`. -/
noncomputable def CodedBlock.prod {w₁ w₂ : ℕ}
    (A : CodedBlock S_even S_odd w₁) (B : CodedBlock S_even S_odd w₂) :
    CodedBlock S_even S_odd (w₁ + w₂) where
  words := open scoped Classical in
    (A.words ×ˢ B.words).image fun p => concatWord5 p.1 p.2
  valid := by
    open scoped Classical in
    intro x hx y hy hne
    rcases Finset.mem_image.mp hx with ⟨⟨u₁, v₁⟩, hp1, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨⟨u₂, v₂⟩, hp2, rfl⟩
    rw [Finset.mem_product] at hp1 hp2
    by_cases hu : u₁ = u₂
    · subst hu
      have hv : v₁ ≠ v₂ := fun heq => hne (by subst heq; rfl)
      exact pwSeparated_concatWord5_right (B.valid v₁ hp1.2 v₂ hp2.2 hv)
    · exact pwSeparated_concatWord5_left (A.valid u₁ hp1.1 u₂ hp2.1 hu)
  hist := A.hist.conv B.hist
  hist_ok := by
    open scoped Classical in
    intro t ht m
    rw [Hist4Poly.conv_eval]
    have hinj : Set.InjOn (fun p : Word5 w₁ × Word5 w₂ => concatWord5 p.1 p.2)
        (↑(A.words ×ˢ B.words) : Set (Word5 w₁ × Word5 w₂)) := by
      rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ hEq
      obtain ⟨rfl, rfl⟩ := concatWord5_inj hEq
      rfl
    have hfilt :
        (((A.words ×ˢ B.words).image fun p => concatWord5 p.1 p.2).filter
          fun u => wordContactMask S_even S_odd u = m) =
        ((A.words ×ˢ B.words).filter
          fun p => combineMask (wordContactMask S_even S_odd p.1)
            (wordContactMask S_even S_odd p.2) = m).image
          fun p => concatWord5 p.1 p.2 := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hm⟩
        exact ⟨p, ⟨hp, by rwa [wordContactMask_concatWord5] at hm⟩, rfl⟩
      · rintro ⟨p, ⟨hp, hm⟩, rfl⟩
        exact ⟨⟨p, hp, rfl⟩, by rw [wordContactMask_concatWord5]; exact hm⟩
    rw [hfilt, Finset.sum_image (fun a ha b hb => hinj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1)]
    -- Partition the product by `(i, j) : Fin 4 × Fin 4`!
    have hpart :
        (∑ p ∈ (A.words ×ˢ B.words).filter
            fun p => combineMask (wordContactMask S_even S_odd p.1)
              (wordContactMask S_even S_odd p.2) = m,
          (t⁻¹) ^ specCount (concatWord5 p.1 p.2)) =
        ∑ i : Fin 4, ∑ j : Fin 4,
          if combineMask i j = m then
            (∑ u ∈ A.words.filter fun u => wordContactMask S_even S_odd u = i, (t⁻¹) ^ specCount u) *
            (∑ v ∈ B.words.filter fun v => wordContactMask S_even S_odd v = j, (t⁻¹) ^ specCount v)
          else 0 := by
      have hterm : ∀ p : Word5 w₁ × Word5 w₂,
          (t⁻¹) ^ specCount (concatWord5 p.1 p.2) =
          (t⁻¹) ^ specCount p.1 * (t⁻¹) ^ specCount p.2 := fun p => by
        rw [specCount_concatWord5, pow_add]
      simp_rw [hterm]
      rw [Finset.sum_filter]
      rw [Finset.sum_product]
      have hA_split : ∀ u ∈ A.words,
          (∑ v ∈ B.words, if combineMask (wordContactMask S_even S_odd u)
              (wordContactMask S_even S_odd v) = m
            then (t⁻¹) ^ specCount u * (t⁻¹) ^ specCount v else 0) =
          ∑ i : Fin 4, ∑ j : Fin 4,
            if combineMask i j = m then
              (if wordContactMask S_even S_odd u = i then (t⁻¹) ^ specCount u else 0) *
              (∑ v ∈ B.words.filter fun v => wordContactMask S_even S_odd v = j, (t⁻¹) ^ specCount v)
            else 0 := by
        intro u _
        have hB_split : ∀ v ∈ B.words,
            (if combineMask (wordContactMask S_even S_odd u)
                (wordContactMask S_even S_odd v) = m
              then (t⁻¹) ^ specCount u * (t⁻¹) ^ specCount v else 0) =
            ∑ i : Fin 4, ∑ j : Fin 4,
              if combineMask i j = m then
                (if wordContactMask S_even S_odd u = i then (t⁻¹) ^ specCount u else 0) *
                (if wordContactMask S_even S_odd v = j then (t⁻¹) ^ specCount v else 0)
              else 0 := by
          intro v _
          rw [Finset.sum_eq_single (wordContactMask S_even S_odd u)]
          · rw [Finset.sum_eq_single (wordContactMask S_even S_odd v)]
            · simp
            · intro j _ hj; simp [Ne.symm hj]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro i _ hi
            refine Finset.sum_eq_zero fun j _ => ?_
            simp [Ne.symm hi]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [Finset.sum_congr rfl hB_split]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : combineMask i j = m
        · simp only [hij, ↓reduceIte, Finset.sum_filter, ← Finset.mul_sum]
        · simp only [hij, ↓reduceIte, Finset.sum_const_zero]
      rw [Finset.sum_congr rfl hA_split]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : combineMask i j = m
      · simp only [hij, ↓reduceIte, Finset.sum_filter, ← Finset.sum_mul]
      · simp only [hij, ↓reduceIte, Finset.sum_const_zero]
    rw [hpart]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · rw [A.hist_ok t ht i, B.hist_ok t ht j]
    · rfl

/-- Empty `CodedBlock` (0 words, all-zero histogram) — identity for `CodedBlock.union`. -/
noncomputable def CodedBlock.empty (w : ℕ) : CodedBlock S_even S_odd w where
  words := ∅
  valid := by intro u hu; cases hu
  hist := ⟨[], [], [], []⟩
  hist_ok := by
    open scoped Classical in
    intro t _ m
    fin_cases m <;> simp [Hist4Poly.get, polyEval]

/-- Width-0 unit `CodedBlock` (1 empty word, mask `1`, degree `0`). -/
noncomputable def CodedBlock.unit0 : CodedBlock S_even S_odd 0 where
  words := {emptyPW (Fin 0 × Fin 5)}
  valid := by
    intro u hu v hv hne
    rw [Finset.mem_singleton] at hu hv; subst hu; subst hv; exact absurd rfl hne
  hist := ⟨[], [(0, 1)], [], []⟩
  hist_ok := by
    open scoped Classical in
    intro t _ m
    have hmask : wordContactMask S_even S_odd (emptyPW (Fin 0 × Fin 5)) = ⟨1, by omega⟩ := rfl
    fin_cases m <;>
      simp only [Finset.filter_singleton, hmask, Hist4Poly.get, polyEval] <;>
      split_ifs with h <;>
      first | (exfalso; have := congrArg Fin.val h; dsimp at this; omega) | simp [specCount_emptyPW]

/-- Separated union of a list of pairwise-separated `CodedBlock`s of width `w`, carrying membership. -/
noncomputable def CodedBlock.unionListAux {w : ℕ} :
    ∀ (l : List (CodedBlock S_even S_odd w)), l.Pairwise (BlockSep S_even S_odd) →
      { cb : CodedBlock S_even S_odd w //
        (∀ u, u ∈ cb.words ↔ ∃ b ∈ l, u ∈ b.words) ∧
        cb.hist = l.foldr (fun b acc => b.hist.add acc) ⟨[], [], [], []⟩ }
  | [], _ =>
    ⟨CodedBlock.empty S_even S_odd w, fun u => by simp [CodedBlock.empty], rfl⟩
  | a :: rest, hpw =>
    have hcons := List.pairwise_cons.mp hpw
    let tail := CodedBlock.unionListAux rest hcons.2
    ⟨CodedBlock.union S_even S_odd a tail.val (fun u hu v hv => by
        rcases (tail.property.1 v).mp hv with ⟨b, hb, hvb⟩
        exact hcons.1 b hb u hu v hvb),
     ⟨fun u => by
        open scoped Classical in
        change u ∈ a.words ∪ tail.val.words ↔ _
        rw [Finset.mem_union, tail.property.1]
        simp [List.mem_cons],
      by
        change a.hist.add tail.val.hist = _
        rw [tail.property.2]; rfl⟩⟩

noncomputable def CodedBlock.unionList {w : ℕ}
    (l : List (CodedBlock S_even S_odd w)) (hpw : l.Pairwise (BlockSep S_even S_odd)) :
    CodedBlock S_even S_odd w :=
  (CodedBlock.unionListAux S_even S_odd l hpw).val

lemma CodedBlock.mem_unionList_iff {w : ℕ} (l : List (CodedBlock S_even S_odd w))
    (hpw : l.Pairwise (BlockSep S_even S_odd)) (u : Word5 w) :
    u ∈ (CodedBlock.unionList S_even S_odd l hpw).words ↔ ∃ b ∈ l, u ∈ b.words :=
  (CodedBlock.unionListAux S_even S_odd l hpw).property.1 u

lemma CodedBlock.hist_unionList {w : ℕ} (l : List (CodedBlock S_even S_odd w))
    (hpw : l.Pairwise (BlockSep S_even S_odd)) :
    (CodedBlock.unionList S_even S_odd l hpw).hist =
      l.foldr (fun b acc => b.hist.add acc) ⟨[], [], [], []⟩ :=
  (CodedBlock.unionListAux S_even S_odd l hpw).property.2

end ContactGeometry

end C9aShannon
