module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card

/-!
# Challenge: Lower Bound `Θ(C_7) > 3.25885212667413311` on the Shannon Capacity of the 7-Cycle

Definitions for `teorth/optimizationproblems` constant `9a` (`C_9 = Θ(C_7)`):
- Two vertices `a, b : Fin 7` are confusable (`adjC7 a b`) if they are equal or adjacent
  modulo `7`.
- Two distinct words `u, v : Fin n → Fin 7` are adjacent in the `n`-fold strong graph
  product `C_7^{\boxtimes n}` (`StrongAdj u v`) if `adjC7 (u i) (v i)` for every coordinate `i`.
- `IsIndepSet n S` asserts that `S : Finset (Fin n → Fin 7)` contains no strongly adjacent pair.
- `maxIndepSet n` is the independence number `α(C_7^{\boxtimes n})`.
- `shannonCapacityC7` is the Shannon capacity `Θ(C_7) = sup_{n ≥ 1} α(C_7^{\boxtimes n})^(1/n)`.
- `recordBound := 325885212667413311 / 10^17 = 3.25885212667413311`.
-/

@[expose] public section

namespace C9aShannon

/-- Reflexive adjacency in the 7-cycle `C_7`: equal or distance `1` modulo `7`. -/
def adjC7 (a b : Fin 7) : Prop :=
  a = b ∨ (a.val + 1) % 7 = b.val ∨ (b.val + 1) % 7 = a.val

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

/-- Main theorem for `teorth/optimizationproblems` constant `9a` (`[Kamieth2026-9a]`):
there exists a positive dimension `n` and an independent set `S` in `C_7^{\boxtimes n}`
satisfying `(325885212667413311 / 10^17)^n < |S|`, and consequently
`3.25885212667413311 < Θ(C_7)`. -/
theorem c9a_shannon_lower_bound :
    (∃ n : ℕ, 0 < n ∧
      ∃ S : Finset (Fin n → Fin 7),
        IsIndepSet n S ∧
        (325885212667413311 : ℕ) ^ n < S.card * (10 : ℕ) ^ (17 * n)) ∧
    recordBound < shannonCapacityC7 := by
  sorry

end C9aShannon
