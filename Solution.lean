module

public import C9a.Proof

@[expose] public section

namespace C9aShannon

theorem c9a_shannon_lower_bound :
    (∃ n : ℕ, 0 < n ∧
      ∃ S : Finset (Fin n → Fin 7),
        IsIndepSet n S ∧
        (3258852557788651 : ℕ) ^ n < S.card * (10 : ℕ) ^ (15 * n)) ∧
    recordBound < shannonCapacityC7 :=
  C9aShannon.Proof.c9a_shannon_lower_bound

end C9aShannon
