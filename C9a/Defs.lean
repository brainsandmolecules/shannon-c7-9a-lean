module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace C9aShannon

/-- Reflexive adjacency in the 7-cycle `C_7`: equal or distance `1` modulo `7`. -/
def adjC7 (a b : Fin 7) : Prop :=
  a = b ∨ (a.val + 1) % 7 = b.val ∨ (b.val + 1) % 7 = a.val

instance decidableAdjC7 (a b : Fin 7) : Decidable (adjC7 a b) := by
  unfold adjC7
  infer_instance

lemma adjC7_refl (a : Fin 7) : adjC7 a a := Or.inl rfl

lemma adjC7_symm {a b : Fin 7} (h : adjC7 a b) : adjC7 b a := by
  rcases h with rfl | h1 | h2
  · exact Or.inl rfl
  · exact Or.inr (Or.inr h1)
  · exact Or.inr (Or.inl h2)

/-- Adjacency in the `n`-fold strong graph product `C_7^{\boxtimes n}`. -/
def StrongAdj {n : ℕ} (u v : Fin n → Fin 7) : Prop :=
  u ≠ v ∧ ∀ i : Fin n, adjC7 (u i) (v i)

/-- Independent set in the `n`-fold strong graph product `C_7^{\boxtimes n}`. -/
def IsIndepSet (n : ℕ) (S : Finset (Fin n → Fin 7)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ StrongAdj u v

/-- Independence number `α(C_7^{\boxtimes n})`. -/
noncomputable def maxIndepSet (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset (Fin n → Fin 7), IsIndepSet n S ∧ S.card = k}

/-- Shannon capacity `Θ(C_7) = sup_{n ≥ 1} α(C_7^{\boxtimes n})^(1/n)`. -/
noncomputable def shannonCapacityC7 : ℝ :=
  ⨆ n : ℕ+, (maxIndepSet n.val : ℝ) ^ ((n.val : ℝ)⁻¹)

/-- Certified rational lower bound `325885212667413311 / 10^17`. -/
noncomputable def recordBound : ℝ :=
  (325885212667413311 : ℝ) / (10 ^ 17 : ℝ)

lemma maxIndepSet_le_pow (n : ℕ) : maxIndepSet n ≤ 7 ^ n := by
  unfold maxIndepSet
  apply csSup_le
  · exact ⟨0, ∅, fun _ h => absurd h (Finset.notMem_empty _), rfl⟩
  · rintro k ⟨S, _, rfl⟩
    calc S.card ≤ Fintype.card (Fin n → Fin 7) := Finset.card_le_univ S
      _ = 7 ^ n := by simp

lemma card_le_maxIndepSet {n : ℕ} {S : Finset (Fin n → Fin 7)}
    (hS : IsIndepSet n S) : S.card ≤ maxIndepSet n := by
  unfold maxIndepSet
  apply le_csSup
  · refine ⟨7 ^ n, ?_⟩
    rintro k ⟨T, _, rfl⟩
    calc T.card ≤ Fintype.card (Fin n → Fin 7) := Finset.card_le_univ T
      _ = 7 ^ n := by simp
  · exact ⟨S, hS, rfl⟩

lemma shannonCapacityC7_bddAbove :
    BddAbove (Set.range fun n : ℕ+ => (maxIndepSet n.val : ℝ) ^ ((n.val : ℝ)⁻¹)) := by
  refine ⟨7, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hle : (maxIndepSet n.val : ℝ) ≤ (7 : ℝ) ^ n.val := by
    exact_mod_cast maxIndepSet_le_pow n.val
  have hn_pos : (0 : ℝ) < (n.val : ℝ) := Nat.cast_pos.mpr n.pos
  have h1 : (maxIndepSet n.val : ℝ) ^ ((n.val : ℝ)⁻¹) ≤
      ((7 : ℝ) ^ n.val) ^ ((n.val : ℝ)⁻¹) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hle (inv_nonneg.mpr hn_pos.le)
  have h2 : ((7 : ℝ) ^ n.val) ^ ((n.val : ℝ)⁻¹) = (7 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 7),
        mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
  linarith

/-- Any finite independent set `S` in `C_7^{\boxtimes n}` (`n > 0`) certifying
`325885212667413311^n < |S| * 10^(17*n)` immediately implies `recordBound < shannonCapacityC7`. -/
theorem shannonCapacityC7_gt_of_witness {n : ℕ} (hn : 0 < n)
    {S : Finset (Fin n → Fin 7)} (hS : IsIndepSet n S)
    (hineq : (325885212667413311 : ℕ) ^ n < S.card * (10 : ℕ) ^ (17 * n)) :
    recordBound < shannonCapacityC7 := by
  have h10_pos : (0 : ℝ) < ((10 : ℝ) ^ 17) ^ n := by positivity
  have hreal : ((325885212667413311 : ℝ) ^ n) < (S.card : ℝ) * (((10 : ℝ) ^ 17) ^ n) := by
    have hpow : (10 : ℕ) ^ (17 * n) = ((10 : ℕ) ^ 17) ^ n := pow_mul 10 17 n
    rw [hpow] at hineq
    exact_mod_cast hineq
  have hrb_pow : recordBound ^ n < (S.card : ℝ) := by
    unfold recordBound
    rw [div_pow, div_lt_iff₀ h10_pos]
    exact hreal
  have hle_max : (S.card : ℝ) ≤ (maxIndepSet n : ℝ) := by
    exact_mod_cast card_le_maxIndepSet hS
  have hrb_lt_max : recordBound ^ n < (maxIndepSet n : ℝ) := lt_of_lt_of_le hrb_pow hle_max
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrb_nonneg : 0 ≤ recordBound := by unfold recordBound; positivity
  have hroot : recordBound < (maxIndepSet n : ℝ) ^ ((n : ℝ)⁻¹) := by
    have h1 := Real.rpow_lt_rpow (pow_nonneg hrb_nonneg n) hrb_lt_max (inv_pos.mpr hn_pos)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrb_nonneg,
        mul_inv_cancel₀ hn_pos.ne', Real.rpow_one] at h1
    exact h1
  have hle_sup : (maxIndepSet n : ℝ) ^ ((n : ℝ)⁻¹) ≤ shannonCapacityC7 :=
    le_ciSup shannonCapacityC7_bddAbove ⟨n, hn⟩
  exact lt_of_lt_of_le hroot hle_sup

end C9aShannon
