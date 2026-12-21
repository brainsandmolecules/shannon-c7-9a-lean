module

public import C9a.PartialCode

@[expose] public section

namespace C9aShannon

/-!
# 5-Fold Strong Product `C_7^{\boxtimes 5}`: Bitmask Verification, Isometries & Contact Parity

Bridges the fast bitmask adjacency engine (`adj5`, `ball`, `checkLeafIndep`, `checkLeafPairSep`)
directly to `C9aShannon.adjC7`, `PartialWord (Fin 5)`, and `IsIndepSet 5`, plus proves:
1. Exact bijection `decode5 : Fin 16807 ≃ (Fin 5 → Fin 7)`.
2. Isometries `rot5` (`(a, 2-c, e, b, 2-d)`) and `alt5` (`(2-b, d, a, 2-c, e)`) preserve `adjC7`.
3. Parity-addition soundness: any `5k`-letter word with odd-only contact against `I_1 = N ∪ (A ∪ D)`
   separates from every even-parity word in `I_k`.
-/

/-- Cyclic distance ≤ 1 on Z/7Z for residues `a, b < 7`. -/
def dist7Le1 (a b : ℕ) : Bool :=
  let d := (a + 7 - b) % 7
  d == 0 || d == 1 || d == 6

lemma dist7Le1_eq_adjC7 (a b : Fin 7) :
    dist7Le1 a.val b.val = true ↔ adjC7 a b := by
  have h : ∀ x y : Fin 7, dist7Le1 x.val y.val = decide (adjC7 x y) := by decide +kernel
  rw [h a b, decide_eq_true_eq]

/-- Decode integer `p < 7^5 = 16807` into its 5 base-7 coordinates `Fin 5 → Fin 7`. -/
def decode5 (p : ℕ) : Fin 5 → Fin 7
  | ⟨0, _⟩ => ⟨p % 7, Nat.mod_lt _ (by omega)⟩
  | ⟨1, _⟩ => ⟨(p / 7) % 7, Nat.mod_lt _ (by omega)⟩
  | ⟨2, _⟩ => ⟨(p / 49) % 7, Nat.mod_lt _ (by omega)⟩
  | ⟨3, _⟩ => ⟨(p / 343) % 7, Nat.mod_lt _ (by omega)⟩
  | ⟨4, _⟩ => ⟨(p / 2401) % 7, Nat.mod_lt _ (by omega)⟩

/-- Encode `Fin 5 → Fin 7` into `ℕ < 16807`. -/
def encode5 (v : Fin 5 → Fin 7) : ℕ :=
  (v 0).val + 7 * (v 1).val + 49 * (v 2).val + 343 * (v 3).val + 2401 * (v 4).val

lemma encode5_lt (v : Fin 5 → Fin 7) : encode5 v < 16807 := by
  unfold encode5
  have h0 := (v 0).isLt; have h1 := (v 1).isLt; have h2 := (v 2).isLt
  have h3 := (v 3).isLt; have h4 := (v 4).isLt
  omega

lemma decode5_encode5 (v : Fin 5 → Fin 7) : decode5 (encode5 v) = v := by
  funext i
  have h0 := (v 0).isLt; have h1 := (v 1).isLt; have h2 := (v 2).isLt
  have h3 := (v 3).isLt; have h4 := (v 4).isLt
  fin_cases i <;> (ext; simp [decode5, encode5]; omega)

lemma encode5_decode5 {p : ℕ} (hp : p < 16807) : encode5 (decode5 p) = p := by
  unfold encode5 decode5
  dsimp only
  omega

lemma decode5_inj {p q : ℕ} (hp : p < 16807) (hq : q < 16807)
    (h : decode5 p = decode5 q) : p = q := by
  rw [← encode5_decode5 hp, ← encode5_decode5 hq, h]

/-- Closed adjacency in `C_7^{\boxtimes 5}` (reflexive). -/
def adj5 (p q : ℕ) : Bool :=
  dist7Le1 (p % 7) (q % 7) &&
  dist7Le1 ((p / 7) % 7) ((q / 7) % 7) &&
  dist7Le1 ((p / 49) % 7) ((q / 49) % 7) &&
  dist7Le1 ((p / 343) % 7) ((q / 343) % 7) &&
  dist7Le1 ((p / 2401) % 7) ((q / 2401) % 7)

lemma adj5_iff_coord (p q : ℕ) :
    adj5 p q = true ↔ ∀ i : Fin 5, adjC7 (decode5 p i) (decode5 q i) := by
  unfold adj5
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ i
    fin_cases i
    · exact (dist7Le1_eq_adjC7 (decode5 p 0) (decode5 q 0)).mp h0
    · exact (dist7Le1_eq_adjC7 (decode5 p 1) (decode5 q 1)).mp h1
    · exact (dist7Le1_eq_adjC7 (decode5 p 2) (decode5 q 2)).mp h2
    · exact (dist7Le1_eq_adjC7 (decode5 p 3) (decode5 q 3)).mp h3
    · exact (dist7Le1_eq_adjC7 (decode5 p 4) (decode5 q 4)).mp h4
  · intro h
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact (dist7Le1_eq_adjC7 (decode5 p 0) (decode5 q 0)).mpr (h 0)
    · exact (dist7Le1_eq_adjC7 (decode5 p 1) (decode5 q 1)).mpr (h 1)
    · exact (dist7Le1_eq_adjC7 (decode5 p 2) (decode5 q 2)).mpr (h 2)
    · exact (dist7Le1_eq_adjC7 (decode5 p 3) (decode5 q 3)).mpr (h 3)
    · exact (dist7Le1_eq_adjC7 (decode5 p 4) (decode5 q 4)).mpr (h 4)

lemma adj5_symm (p q : ℕ) : adj5 p q = adj5 q p := by
  apply Bool.eq_iff_iff.mpr
  rw [adj5_iff_coord, adj5_iff_coord]
  exact ⟨fun h i => adjC7_symm (h i), fun h i => adjC7_symm (h i)⟩

/-- Convert a 5D full word `decode5 p` into a `PartialWord (Fin 5)`. -/
def pwOf5 (p : ℕ) : PartialWord (Fin 5) := fun i => some (decode5 p i)

lemma pwSeparated_pwOf5_iff (p q : ℕ) :
    PWSeparated (pwOf5 p) (pwOf5 q) ↔ adj5 p q = false := by
  constructor
  · rintro ⟨i, a, b, ha, hb, hna⟩
    simp only [pwOf5, Option.some.injEq] at ha hb
    subst ha; subst hb
    cases h : adj5 p q with
    | false => rfl
    | true => exact absurd ((adj5_iff_coord p q).mp h i) hna
  · intro h
    by_contra hnot
    have hall : ∀ i : Fin 5, adjC7 (decode5 p i) (decode5 q i) := by
      intro i
      by_contra hna
      exact hnot ⟨i, decode5 p i, decode5 q i, rfl, rfl, hna⟩
    have ht := (adj5_iff_coord p q).mpr hall
    rw [h] at ht
    cases ht

/-- 5D isometry `rot5`: `(a, b, c, d, e) ↦ (a, 2 - c, e, b, 2 - d)` mod 7. -/
def rot5Nat (p : ℕ) : ℕ :=
  let a := p % 7
  let b := (p / 7) % 7
  let c := (p / 49) % 7
  let d := (p / 343) % 7
  let e := (p / 2401) % 7
  a + 7 * ((9 - c) % 7) + 49 * e + 343 * b + 2401 * ((9 - d) % 7)

/-- 5D isometry `alt5`: `(a, b, c, d, e) ↦ (2 - b, d, a, 2 - c, e)` mod 7. -/
def alt5Nat (p : ℕ) : ℕ :=
  let a := p % 7
  let b := (p / 7) % 7
  let c := (p / 49) % 7
  let d := (p / 343) % 7
  let e := (p / 2401) % 7
  ((9 - b) % 7) + 7 * d + 49 * a + 343 * ((9 - c) % 7) + 2401 * e

lemma dist7Le1_neg2 (x y : Fin 7) :
    dist7Le1 ((9 - x.val) % 7) ((9 - y.val) % 7) = dist7Le1 x.val y.val := by
  have h : ∀ a b : Fin 7, dist7Le1 ((9 - a.val) % 7) ((9 - b.val) % 7) = dist7Le1 a.val b.val := by
    decide +kernel
  exact h x y

lemma rot5Nat_lt (p : ℕ) : rot5Nat p < 16807 := by
  unfold rot5Nat; dsimp only; omega

lemma alt5Nat_lt (p : ℕ) : alt5Nat p < 16807 := by
  unfold alt5Nat; dsimp only; omega

lemma adj5_rot5Nat (p q : ℕ) : adj5 (rot5Nat p) (rot5Nat q) = adj5 p q := by
  have hmod : ∀ a b c d e : ℕ, a < 7 → b < 7 → c < 7 → d < 7 → e < 7 →
      let x := a + 7 * b + 49 * c + 343 * d + 2401 * e
      x % 7 = a ∧ (x / 7) % 7 = b ∧ (x / 49) % 7 = c ∧ (x / 343) % 7 = d ∧ (x / 2401) % 7 = e := by
    intros; refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  have hp := hmod (p % 7) ((9 - (p / 49) % 7) % 7) ((p / 2401) % 7) ((p / 7) % 7)
    ((9 - (p / 343) % 7) % 7) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hq := hmod (q % 7) ((9 - (q / 49) % 7) % 7) ((q / 2401) % 7) ((q / 7) % 7)
    ((9 - (q / 343) % 7) % 7) (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold adj5 rot5Nat
  dsimp only
  rw [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2,
      hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2]
  rw [dist7Le1_neg2 ⟨(p / 49) % 7, by omega⟩ ⟨(q / 49) % 7, by omega⟩,
      dist7Le1_neg2 ⟨(p / 343) % 7, by omega⟩ ⟨(q / 343) % 7, by omega⟩]
  dsimp only
  ac_rfl

lemma adj5_alt5Nat (p q : ℕ) : adj5 (alt5Nat p) (alt5Nat q) = adj5 p q := by
  have hmod : ∀ a b c d e : ℕ, a < 7 → b < 7 → c < 7 → d < 7 → e < 7 →
      let x := a + 7 * b + 49 * c + 343 * d + 2401 * e
      x % 7 = a ∧ (x / 7) % 7 = b ∧ (x / 49) % 7 = c ∧ (x / 343) % 7 = d ∧ (x / 2401) % 7 = e := by
    intros; refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  have hp := hmod ((9 - (p / 7) % 7) % 7) ((p / 343) % 7) (p % 7) ((9 - (p / 49) % 7) % 7)
    ((p / 2401) % 7) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hq := hmod ((9 - (q / 7) % 7) % 7) ((q / 343) % 7) (q % 7) ((9 - (q / 49) % 7) % 7)
    ((q / 2401) % 7) (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold adj5 alt5Nat
  dsimp only
  rw [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2,
      hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2]
  rw [dist7Le1_neg2 ⟨(p / 7) % 7, by omega⟩ ⟨(q / 7) % 7, by omega⟩,
      dist7Le1_neg2 ⟨(p / 49) % 7, by omega⟩ ⟨(q / 49) % 7, by omega⟩]
  dsimp only
  ac_rfl

/-- A 5D independent set list: nonempty, strictly ordered in `[0, 7^5)`, pairwise non-adjacent. -/
def IsIndepSet5 (pts : List ℕ) : Prop :=
  pts.length > 0 ∧
  (∀ x ∈ pts, x < 16807) ∧
  pts.Pairwise (fun x y => x < y ∧ adj5 x y = false)

/-- Two 5D sets are separated iff no vertex of one is adjacent to any vertex of the other. -/
def LeavesSeparated (xs ys : List ℕ) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ ys, adj5 x y = false

/-- Fast GMP-accelerated bitmask neighborhood dilation in `C_7^{\boxtimes 5}`. -/
def dilateAxis (stride d m : ℕ) : ℕ :=
  let d0 := (d + 6) % 7
  let d2 := (d + 1) % 7
  (m <<< (d0 * stride)) ||| (m <<< (d * stride)) ||| (m <<< (d2 * stride))

def ball (p : ℕ) : ℕ :=
  let m0 := dilateAxis 1 (p % 7) 1
  let m1 := dilateAxis 7 ((p / 7) % 7) m0
  let m2 := dilateAxis 49 ((p / 49) % 7) m1
  let m3 := dilateAxis 343 ((p / 343) % 7) m2
  dilateAxis 2401 ((p / 2401) % 7) m3

def buildMask : List ℕ → ℕ → ℕ
  | [], acc => acc
  | p :: ps, acc => buildMask ps (acc ||| (1 <<< p))

def buildNhdMask : List ℕ → ℕ → ℕ
  | [], acc => acc
  | p :: ps, acc => buildNhdMask ps (acc ||| ball p)

def checkStrictLt : ℕ → List ℕ → Bool
  | _, [] => true
  | prev, x :: xs => decide (prev < x) && decide (x < 16807) && checkStrictLt x xs

def checkSortedBound : List ℕ → Bool
  | [] => false
  | x :: xs => decide (x < 16807) && checkStrictLt x xs

def checkBallAll (m : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => ((m &&& ball p) == (1 <<< p)) && checkBallAll m ps

def checkLeafIndep (pts : List ℕ) : Bool :=
  checkSortedBound pts && checkBallAll (buildMask pts 0) pts

def checkDisjointMask (mY : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => ((mY &&& ball x) == 0) && checkDisjointMask mY xs

def checkLeafPairSep (xs ys : List ℕ) : Bool :=
  checkDisjointMask (buildMask ys 0) xs

private lemma dist7Le1_iff_cases (d c : ℕ) (hd : d < 7) (hc : c < 7) :
    ((decide (c = (d + 6) % 7)) || (decide (c = d)) || (decide (c = (d + 1) % 7))) = dist7Le1 d c := by
  have : ∀ a b : Fin 7,
      ((decide (b.val = (a.val + 6) % 7)) || (decide (b.val = a.val)) || (decide (b.val = (a.val + 1) % 7))) =
      dist7Le1 a.val b.val := by decide +kernel
  exact this ⟨d, hd⟩ ⟨c, hc⟩

private lemma testBit_shiftLeft_bounded {stride m c q : ℕ}
    (hs : stride > 0) (hm : m < 2 ^ stride) :
    (m <<< (c * stride)).testBit q = (decide (q / stride = c) && m.testBit (q % stride)) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hle : c * stride ≤ q
  · simp only [hle, decide_true, Bool.true_and]
    by_cases hdiv : q / stride = c
    · simp only [hdiv, decide_true, Bool.true_and]
      have hsub : q - c * stride = q % stride := by
        have hdm := Nat.div_add_mod q stride
        rw [hdiv, Nat.mul_comm] at hdm; omega
      rw [hsub]
    · simp only [hdiv, decide_false, Bool.false_and]
      have hgt : q - c * stride ≥ stride := by
        have h1 : q / stride ≥ c := (Nat.le_div_iff_mul_le hs).mpr hle
        have h2 : q / stride ≥ c + 1 := by omega
        have h3 : (c + 1) * stride ≤ q := (Nat.le_div_iff_mul_le hs).mp h2
        have h4 : (c + 1) * stride = c * stride + stride := by rw [Nat.add_mul, Nat.one_mul]
        omega
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) hgt))
  · simp only [hle, decide_false, Bool.false_and]
    have hneq : q / stride ≠ c := by
      intro heq; apply hle
      have hdm := Nat.div_add_mod q stride
      rw [heq, Nat.mul_comm] at hdm; omega
    simp [hneq]

private lemma dilateAxis_lt {stride d m : ℕ} (hd : d < 7) (hm : m < 2 ^ stride) :
    dilateAxis stride d m < 2 ^ (7 * stride) := by
  unfold dilateAxis
  have h1 : ∀ c < 7, m <<< (c * stride) < 2 ^ (7 * stride) := by
    intro c hc
    rw [Nat.shiftLeft_eq]
    have hmul : m * 2 ^ (c * stride) < 2 ^ stride * 2 ^ (c * stride) :=
      Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos _)
    rw [← Nat.pow_add] at hmul
    have hexp : stride + c * stride ≤ 7 * stride := by
      have : stride + c * stride = (c + 1) * stride := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [this]; exact Nat.mul_le_mul_right stride hc
    exact Nat.lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by omega) hexp)
  exact Nat.or_lt_two_pow
    (Nat.or_lt_two_pow (h1 ((d + 6) % 7) (Nat.mod_lt _ (by omega))) (h1 d hd))
    (h1 ((d + 1) % 7) (Nat.mod_lt _ (by omega)))

private lemma dilateAxis_testBit {stride d m q : ℕ}
    (hs : stride > 0) (hd : d < 7) (hm : m < 2 ^ stride) (hq : q < 7 * stride) :
    (dilateAxis stride d m).testBit q =
      (dist7Le1 d (q / stride) && m.testBit (q % stride)) := by
  unfold dilateAxis
  rw [Nat.testBit_or, Nat.testBit_or,
      testBit_shiftLeft_bounded hs hm, testBit_shiftLeft_bounded hs hm, testBit_shiftLeft_bounded hs hm]
  have hqdiv : q / stride < 7 := (Nat.div_lt_iff_lt_mul hs).mpr (Nat.mul_comm 7 stride ▸ hq)
  have hcases := dist7Le1_iff_cases d (q / stride) hd hqdiv
  cases hmbit : m.testBit (q % stride)
  · simp
  · simp only [Bool.and_true]; exact hcases

set_option exponentiation.threshold 3000 in
theorem ball_testBit_eq_adj5 (p q : ℕ) (hq : q < 16807) :
    (ball p).testBit q = adj5 p q := by
  unfold ball adj5
  have h0m : (1 : ℕ) < 2 ^ 1 := by omega
  have hm0 : dilateAxis 1 (p % 7) 1 < 2 ^ 7 := dilateAxis_lt (Nat.mod_lt _ (by omega)) h0m
  have hm1 : dilateAxis 7 ((p / 7) % 7) (dilateAxis 1 (p % 7) 1) < 2 ^ 49 :=
    dilateAxis_lt (Nat.mod_lt _ (by omega)) hm0
  have hm2 : dilateAxis 49 ((p / 49) % 7)
      (dilateAxis 7 ((p / 7) % 7) (dilateAxis 1 (p % 7) 1)) < 2 ^ (7 * 49) :=
    dilateAxis_lt (Nat.mod_lt _ (by omega)) hm1
  have hm3 : dilateAxis 343 ((p / 343) % 7)
      (dilateAxis 49 ((p / 49) % 7)
        (dilateAxis 7 ((p / 7) % 7) (dilateAxis 1 (p % 7) 1))) < 2 ^ (7 * 343) :=
    dilateAxis_lt (Nat.mod_lt _ (by omega)) hm2
  have hp_pos7 : (7 : ℕ) > 0 := by decide
  rw [dilateAxis_testBit (by decide) (Nat.mod_lt _ hp_pos7) hm3 hq,
      dilateAxis_testBit (by decide) (Nat.mod_lt _ hp_pos7) hm2 (Nat.mod_lt _ (by decide)),
      dilateAxis_testBit (by decide) (Nat.mod_lt _ hp_pos7) hm1 (Nat.mod_lt _ (by decide)),
      dilateAxis_testBit (by decide) (Nat.mod_lt _ hp_pos7) hm0 (Nat.mod_lt _ (by decide)),
      dilateAxis_testBit Nat.zero_lt_one (Nat.mod_lt _ hp_pos7) h0m (Nat.mod_lt _ hp_pos7)]
  have hq0 : (q % 7) / 1 = q % 7 := Nat.div_one _
  have hq0m : (q % 7) % 1 = 0 := Nat.mod_one _
  have hq1 : (q % 49) / 7 = (q / 7) % 7 := by omega
  have hq2 : (q % 343) / 49 = (q / 49) % 7 := by omega
  have hq3 : (q % 2401) / 343 = (q / 343) % 7 := by omega
  have hq4 : (q / 2401) % 7 = q / 2401 := Nat.mod_eq_of_lt (by omega)
  have h1bit : (1 : ℕ).testBit 0 = true := rfl
  have hm_mod1 : (q % 49) % 7 = q % 7 := by omega
  have hm_mod2 : (q % 343) % 49 = q % 49 := by omega
  have hm_mod3 : (q % 2401) % 343 = q % 343 := by omega
  rw [hm_mod3, hm_mod2, hm_mod1, hq0, hq0m, hq1, hq2, hq3, hq4, h1bit, Bool.and_true]
  ac_rfl

lemma buildNhdMask_testBit_iff {pts : List ℕ} {acc q : ℕ} (hq : q < 16807) :
    (buildNhdMask pts acc).testBit q = true ↔ acc.testBit q = true ∨ ∃ p ∈ pts, adj5 p q = true := by
  induction pts generalizing acc with
  | nil => simp [buildNhdMask]
  | cons p ps ih =>
    unfold buildNhdMask
    rw [ih, Nat.testBit_or, Bool.or_eq_true, ball_testBit_eq_adj5 p q hq]
    constructor
    · rintro ((ha | hp) | ⟨x, hx, hadj⟩)
      · exact Or.inl ha
      · exact Or.inr ⟨p, List.Mem.head _, hp⟩
      · exact Or.inr ⟨x, List.Mem.tail _ hx, hadj⟩
    · rintro (ha | ⟨x, hx, hadj⟩)
      · exact Or.inl (Or.inl ha)
      · cases hx with
        | head => exact Or.inl (Or.inr hadj)
        | tail _ hx' => exact Or.inr ⟨x, hx', hadj⟩

private lemma buildMask_testBit_of_mem {pts : List ℕ} {acc q : ℕ}
    (h : q ∈ pts ∨ acc.testBit q = true) :
    (buildMask pts acc).testBit q = true := by
  induction pts generalizing acc with
  | nil => cases h with | inl hm => cases hm | inr ha => exact ha
  | cons p ps ih =>
    unfold buildMask
    apply ih
    cases h with
    | inl hm =>
      cases hm with
      | head => right; rw [Nat.testBit_or, Nat.testBit_shiftLeft]; simp
      | tail _ hmem => exact Or.inl hmem
    | inr ha => right; rw [Nat.testBit_or, ha]; simp

private lemma checkStrictLt_sound {prev : ℕ} {xs : List ℕ}
    (h : checkStrictLt prev xs = true) :
    (∀ x ∈ xs, prev < x ∧ x < 16807) ∧ xs.Pairwise (· < ·) := by
  induction xs generalizing prev with
  | nil => simp
  | cons x xs ih =>
    unfold checkStrictLt at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hpx, hxb⟩, hrest⟩ := h
    obtain ⟨hmem, hpw⟩ := ih hrest
    refine ⟨fun y hy => ?_, List.Pairwise.cons (fun y hy => (hmem y hy).1) hpw⟩
    cases hy with
    | head => exact ⟨hpx, hxb⟩
    | tail _ hy' => exact ⟨Nat.lt_trans hpx (hmem y hy').1, (hmem y hy').2⟩

private lemma checkSortedBound_sound {pts : List ℕ}
    (h : checkSortedBound pts = true) :
    pts.length > 0 ∧ (∀ x ∈ pts, x < 16807) ∧ pts.Pairwise (· < ·) := by
  cases pts with
  | nil => simp [checkSortedBound] at h
  | cons x xs =>
    unfold checkSortedBound at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hxb, hrest⟩ := h
    obtain ⟨hmem, hpw⟩ := checkStrictLt_sound hrest
    refine ⟨by simp, fun y hy => ?_, List.Pairwise.cons (fun y hy => (hmem y hy).1) hpw⟩
    cases hy with
    | head => exact hxb
    | tail _ hy' => exact (hmem y hy').2

private lemma checkBallAll_mem {m : ℕ} {pts : List ℕ}
    (h : checkBallAll m pts = true) {p : ℕ} (hp : p ∈ pts) :
    m &&& ball p = 1 <<< p := by
  induction pts with
  | nil => cases hp
  | cons x xs ih =>
    unfold checkBallAll at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    cases hp with
    | head => exact h.1
    | tail _ hp' => exact ih h.2 hp'

theorem checkLeafIndep_sound {pts : List ℕ} (h : checkLeafIndep pts = true) :
    IsIndepSet5 pts := by
  unfold checkLeafIndep at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hsort, hball⟩ := h
  obtain ⟨hlen, hbound, hpw⟩ := checkSortedBound_sound hsort
  refine ⟨hlen, hbound, ?_⟩
  have hmem_all : ∀ x ∈ pts, ∀ y ∈ pts, x < y → adj5 x y = false := by
    intro x hx y hy hxy
    have heq := checkBallAll_mem hball hx
    have hbit_y : (buildMask pts 0).testBit y = true := buildMask_testBit_of_mem (Or.inl hy)
    have hland : ((buildMask pts 0) &&& ball x).testBit y = (1 <<< x).testBit y := by rw [heq]
    rw [Nat.testBit_and, hbit_y, Bool.true_and] at hland
    have hshift : (1 <<< x).testBit y = false := by
      rw [Nat.testBit_shiftLeft]
      cases hdiff : y - x with
      | zero => omega
      | succ k => simp [Nat.testBit_succ]
    rw [ball_testBit_eq_adj5 x y (hbound y hy)] at hland
    rw [hland, hshift]
  have aux : ∀ l : List ℕ, (∀ x ∈ l, x ∈ pts) → l.Pairwise (· < ·) →
      l.Pairwise (fun x y => x < y ∧ adj5 x y = false) := by
    intro l hsub hl
    induction hl with
    | nil => exact List.Pairwise.nil
    | @cons a as ha _ ih =>
      apply List.Pairwise.cons
      · intro b hb
        exact ⟨ha b hb, hmem_all a (hsub a (List.Mem.head _)) b (hsub b (List.Mem.tail _ hb)) (ha b hb)⟩
      · exact ih (fun x hx => hsub x (List.Mem.tail _ hx))
  exact aux pts (fun _ hx => hx) hpw

private lemma checkDisjointMask_mem {mY : ℕ} {xs : List ℕ}
    (h : checkDisjointMask mY xs = true) {x : ℕ} (hx : x ∈ xs) :
    mY &&& ball x = 0 := by
  induction xs with
  | nil => cases hx
  | cons a as ih =>
    unfold checkDisjointMask at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    cases hx with
    | head => exact h.1
    | tail _ hx' => exact ih h.2 hx'

theorem checkLeafPairSep_sound {xs ys : List ℕ}
    (hyb : ∀ y ∈ ys, y < 16807)
    (h : checkLeafPairSep xs ys = true) :
    LeavesSeparated xs ys := by
  intro x hx y hy
  have heq := checkDisjointMask_mem h hx
  have hbit_y : (buildMask ys 0).testBit y = true := buildMask_testBit_of_mem (Or.inl hy)
  have hland : ((buildMask ys 0) &&& ball x).testBit y = (0 : ℕ).testBit y := by rw [heq]
  rw [Nat.testBit_and, hbit_y, Bool.true_and, Nat.zero_testBit] at hland
  rw [ball_testBit_eq_adj5 x y (hyb y hy)] at hland
  exact hland

/-- Convert a verified `IsIndepSet5 pts` list into a `Finset (PartialWord (Fin 5))` partial code
with exact cardinality `pts.length` and every word having `specCount = 5`. -/
lemma isPartialCode_of_isIndepSet5 {pts : List ℕ} (h : IsIndepSet5 pts) :
    let C : Finset (PartialWord (Fin 5)) := (pts.map pwOf5).toFinset
    IsPartialCode C ∧ C.card = pts.length ∧ ∀ u ∈ C, specCount u = 5 := by
  classical
  obtain ⟨_, hbound, hpw⟩ := h
  have hnodup : pts.Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    exact hpw.imp fun hxy => Nat.ne_of_lt hxy.1
  have hinj_on : ∀ x ∈ pts, ∀ y ∈ pts, pwOf5 x = pwOf5 y → x = y := by
    intro x hx y hy hEq
    apply decode5_inj (hbound x hx) (hbound y hy)
    funext i
    have := congrFun hEq i
    simpa [pwOf5] using this
  have hnodup_map : (pts.map pwOf5).Nodup := by
    rw [List.nodup_map_iff_inj_on hnodup]
    exact fun x hx y hy hEq => hinj_on x hx y hy hEq
  refine ⟨?_, ?_, ?_⟩
  · intro u hu v hv hne
    rw [List.mem_toFinset, List.mem_map] at hu hv
    rcases hu with ⟨x, hx, rfl⟩
    rcases hv with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun hEq => hne (by subst hEq; rfl)
    rw [pwSeparated_pwOf5_iff]
    rcases List.pairwise_iff_getElem.mp hpw with hget
    -- Either x appears before y or y before x in pts
    have hord : ∀ l : List ℕ, l.Pairwise (fun a b => a < b ∧ adj5 a b = false) →
        ∀ a ∈ l, ∀ b ∈ l, a ≠ b → adj5 a b = false := by
      intro l hl
      induction hl with
      | nil => intro _ ha; cases ha
      | @cons p ps hp _ ih =>
        intro a ha b hb hab
        cases ha with
        | head =>
          cases hb with
          | head => exact absurd rfl hab
          | tail _ hb' => exact (hp b hb').2
        | tail _ ha' =>
          cases hb with
          | head => rw [adj5_symm]; exact (hp a ha').2
          | tail _ hb' => exact ih a ha' b hb' hab
    exact hord pts hpw x hx y hy hxy
  · rw [List.toFinset_card_of_nodup hnodup_map, List.length_map]
  · intro u hu
    rw [List.mem_toFinset, List.mem_map] at hu
    rcases hu with ⟨x, _, rfl⟩
    unfold specCount pwOf5
    simp

/-- Master Parity-Contact Soundness Lemma (`arrays.tex` & `refinement.tex`):
Let `S_even` and `S_odd` be 5D subsets (`N` and `A ∪ D`). Any `k`-block partial word `w`
whose blocks each have pure contact parity (0 = contacts only `S_even`, 1 = contacts only `S_odd`)
with an odd number of `1`-blocks separates from EVERY `k`-block word in `(S_even ∪ S_odd)^k`
with an even number of `S_odd` blocks (`I_k`)! -/
theorem parity_odd_separates_Ik {k : ℕ} (S_even S_odd : Finset (Fin 5 → Fin 7))
    (w : PartialWord (Fin k × Fin 5))
    (par : Fin k → Bool)
    (hodd : ((Finset.univ.filter fun i : Fin k => par i = true).card) % 2 = 1)
    (hpure : ∀ i : Fin k,
      (par i = false → ∀ y ∈ S_odd, ∃ j : Fin 5, ∃ a : Fin 7, w (i, j) = some a ∧ ¬ adjC7 a (y j)) ∧
      (par i = true  → ∀ y ∈ S_even, ∃ j : Fin 5, ∃ a : Fin 7, w (i, j) = some a ∧ ¬ adjC7 a (y j)))
    (u : Fin k → (Fin 5 → Fin 7))
    (hu_mem : ∀ i : Fin k, u i ∈ S_even ∨ u i ∈ S_odd)
    (hu_even : ((Finset.univ.filter fun i : Fin k => u i ∈ S_odd).card) % 2 = 0) :
    PWSeparated w (fun p => some (u p.1 p.2)) := by
  classical
  -- If for some i, `par i = true` and `u i ∈ S_even`, OR `par i = false` and `u i ∈ S_odd`, done!
  -- Otherwise `(u i ∈ S_odd) ↔ (par i = true)` for all i, contradicting odd % 2 = 1 vs even % 2 = 0!
  by_contra hnot
  have hagree : ∀ i : Fin k, (u i ∈ S_odd) ↔ (par i = true) := by
    intro i
    cases hp : par i with
    | false =>
      simp only [Bool.false_eq_true, iff_false]
      intro huo
      rcases (hpure i).1 hp (u i) huo with ⟨j, a, hwa, hna⟩
      exact hnot ⟨(i, j), a, u i j, hwa, rfl, hna⟩
    | true =>
      simp only [iff_true]
      rcases hu_mem i with hue | huo
      · exfalso
        rcases (hpure i).2 hp (u i) hue with ⟨j, a, hwa, hna⟩
        exact hnot ⟨(i, j), a, u i j, hwa, rfl, hna⟩
      · exact huo
  have heq_set : (Finset.univ.filter fun i : Fin k => u i ∈ S_odd) =
      (Finset.univ.filter fun i : Fin k => par i = true) := by
    ext i
    simp [hagree i]
  rw [heq_set] at hu_even
  omega

end C9aShannon
