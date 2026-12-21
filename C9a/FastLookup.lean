module

@[expose] public section

namespace C9aShannon.FastLookup

/-!
# Fast Direct-Primitive `T8` Lookup Trees & Pruned Set-Bit Iteration (`C9a/FastLookup.lean`)

Zero-typeclass Lean 4 kernel acceleration primitives (zero Mathlib):
1. `T8`: 8-ary radix tree (LSB-first base-8 digits, pruned `.leaf default` on empty subtrees).
   Depth 3 covers `512` indices (`DAGData` 176 nodes); depth 4 covers `4,096` indices
   (`GrammarData` 778 states, `Side9Data` 2,067 nodes). `T8.get` uses direct `Nat.div`/`Nat.mod`
   primitives with zero typeclass overhead (~0.7ms per unique lookup, cached by WHNF across calls).
2. `allSetBits`: pruned divide-and-conquer iteration over set bits of an arbitrary-precision `Nat`
   bitmask using direct `Nat.beq`/`Nat.mod`/`Nat.shiftLeft`/`Nat.shiftRight` primitives.
-/

/-! ## 1. Direct-Primitive Pruned Set-Bit Iteration (`allSetBits`) -/

/-- Check `f (base + j) = true` for every bit `j < 2 ^ fuel` set in `m`, skipping zero blocks. -/
def allSetBits : Nat → Nat → Nat → (Nat → Bool) → Bool
  | 0, m, base, f =>
    match Nat.beq m 0 with
    | true => true
    | false => f base
  | k + 1, m, base, f =>
    match Nat.beq m 0 with
    | true => true
    | false =>
      let half := Nat.shiftLeft 1 k
      let lo := Nat.mod m (Nat.shiftLeft 1 half)
      let hi := Nat.shiftRight m half
      match allSetBits k lo base f with
      | true => allSetBits k hi (Nat.add base half) f
      | false => false

private theorem shiftLeft_one_eq_pow (n : Nat) : Nat.shiftLeft 1 n = 2 ^ n := by
  change (1 <<< n) = 2 ^ n
  rw [Nat.shiftLeft_eq, Nat.one_mul]

private theorem nat_beq_zero_false {m : Nat} (hm : m ≠ 0) : Nat.beq m 0 = false := by
  cases m with
  | zero => exact absurd rfl hm
  | succ _ => rfl

/-- Universal soundness of `allSetBits`: every set bit `j < 2 ^ fuel` satisfies `f (base + j) = true`. -/
theorem allSetBits_sound :
    ∀ (fuel : Nat) (m base : Nat) (f : Nat → Bool),
      allSetBits fuel m base f = true →
      ∀ j : Nat, j < 2 ^ fuel → m.testBit j = true → f (base + j) = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro m base f hall j hj hbit
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hm0 : Nat.beq m 0 = false := nat_beq_zero_false fun hm => by subst hm; simp at hbit
    unfold allSetBits at hall
    rw [hm0] at hall
    simpa using hall
  | succ k ih =>
    intro m base f hall j hj hbit
    have hm0 : Nat.beq m 0 = false := nat_beq_zero_false fun hm => by subst hm; simp at hbit
    unfold allSetBits at hall
    rw [hm0] at hall
    dsimp only at hall
    let half := Nat.shiftLeft 1 k
    have hhalf_eq : half = 2 ^ k := shiftLeft_one_eq_pow k
    have hboth : allSetBits k (Nat.mod m (Nat.shiftLeft 1 half)) base f = true ∧
        allSetBits k (Nat.shiftRight m half) (Nat.add base half) f = true := by
      cases h1 : allSetBits k (Nat.mod m (Nat.shiftLeft 1 half)) base f with
      | true =>
        rw [h1] at hall
        exact ⟨rfl, hall⟩
      | false =>
        rw [h1] at hall
        cases hall
    by_cases hlt : j < half
    · have hbit_lo : (Nat.mod m (Nat.shiftLeft 1 half)).testBit j = true := by
        change (m % Nat.shiftLeft 1 half).testBit j = true
        rw [shiftLeft_one_eq_pow, Nat.testBit_mod_two_pow]
        simp [hlt, hbit]
      exact ih _ base f hboth.1 j (hhalf_eq ▸ hlt) hbit_lo
    · have hge : half ≤ j := Nat.le_of_not_lt hlt
      have hj' : j - half < 2 ^ k := by
        rw [Nat.pow_succ] at hj
        omega
      have hbit_hi : (Nat.shiftRight m half).testBit (j - half) = true := by
        change (m >>> half).testBit (j - half) = true
        rw [Nat.testBit_shiftRight, Nat.add_sub_of_le hge]
        exact hbit
      have hres := ih _ (Nat.add base half) f hboth.2 (j - half) hj' hbit_hi
      have hidx : Nat.add base half + (j - half) = base + j := by
        change base + half + (j - half) = base + j
        omega
      rwa [hidx] at hres

/-! ## 2. Pruned 8-Ary Radix Tree (`T8`) for `O(log_8 N)` Direct-Primitive Kernel Lookups -/

inductive T8 (α : Type) where
  | leaf (v : α)
  | node (c0 c1 c2 c3 c4 c5 c6 c7 : T8 α)
  deriving Repr, BEq

def T8.get {α : Type} : T8 α → Nat → α
  | .leaf v, _ => v
  | .node c0 c1 c2 c3 c4 c5 c6 c7, i =>
    let q := Nat.div i 8
    match Nat.mod i 8 with
    | 0 => c0.get q
    | 1 => c1.get q
    | 2 => c2.get q
    | 3 => c3.get q
    | 4 => c4.get q
    | 5 => c5.get q
    | 6 => c6.get q
    | _ => c7.get q

/-- Fast direct-primitive bit test `((m >>> j) &&& 1) == 1`. -/
def fastBit (m j : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight m j) 1) 1

theorem fastBit_eq_testBit (m j : Nat) : fastBit m j = m.testBit j := by
  unfold fastBit
  rw [Nat.testBit]
  have hcomm : (1 &&& m >>> j) = ((m >>> j) &&& 1) := Nat.and_comm 1 (m >>> j)
  rw [hcomm]
  change Nat.beq ((m >>> j) &&& 1) 1 = (((m >>> j) &&& 1) != 0)
  have hle : ((m >>> j) &&& 1) ≤ 1 := Nat.and_le_right
  cases h : ((m >>> j) &&& 1) with
  | zero => rfl
  | succ k =>
    have hk : k = 0 := by omega
    subst hk
    rfl

end C9aShannon.FastLookup
