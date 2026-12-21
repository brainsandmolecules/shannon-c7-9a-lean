module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Tactic

@[expose] public section

namespace C9aShannon

open scoped Nat

/-!
## 1. Multinomial Upper and Lower Bounds (`count.tex`, eq. (multi))

For a finite set `s`, nonnegative counts `f : ι → ℕ` summing to `n`, and weights `v : ι → ℝ`
with `v i = (f i : ℝ) / n` (so `∑ i ∈ s, v i = 1` when `n > 0`):
  `(n + 1 : ℝ) ^ (-s.card : ℤ) ≤ (Nat.multinomial s f : ℝ) * ∏ i ∈ s, (v i) ^ (f i) ≤ 1`
Equivalently, without negative exponents:
  `1 ≤ (n + 1 : ℝ) ^ s.card * ((Nat.multinomial s f : ℝ) * ∏ i ∈ s, (v i) ^ (f i))`
  and `(Nat.multinomial s f : ℝ) * ∏ i ∈ s, (v i) ^ (f i) ≤ 1`.
-/

private lemma piAntidiag_card_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (n : ℕ) :
    (s.piAntidiag n).card ≤ (n + 1) ^ s.card := by
  classical
  let proj : (ι → ℕ) → (s → Fin (n + 1)) := fun g i =>
    if h : g i.1 ≤ n then ⟨g i.1, Nat.lt_succ_of_le h⟩ else ⟨0, Nat.succ_pos n⟩
  have hinj : Set.InjOn proj (s.piAntidiag n : Set (ι → ℕ)) := by
    intro g₁ hg₁ g₂ hg₂ hEq
    rw [Finset.mem_coe, Finset.mem_piAntidiag] at hg₁ hg₂
    funext i
    by_cases hi : i ∈ s
    · have hle₁ : g₁ i ≤ n := hg₁.1 ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
      have hle₂ : g₂ i ≤ n := hg₂.1 ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
      have hiEq := congrFun hEq ⟨i, hi⟩
      simp only [proj, hle₁, hle₂, dite_true, Fin.mk.injEq] at hiEq
      exact hiEq
    · have h1 : g₁ i = 0 := by
        by_contra hne
        exact hi (hg₁.2 i hne)
      have h2 : g₂ i = 0 := by
        by_contra hne
        exact hi (hg₂.2 i hne)
      rw [h1, h2]
  calc (s.piAntidiag n).card
      = ((s.piAntidiag n).image proj).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (s → Fin (n + 1)) := Finset.card_le_univ _
    _ = (n + 1) ^ s.card := by simp

private lemma multinomial_term_le_of_mode {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {n : ℕ} (hn : 0 < n) (f : ι → ℕ)
    (hf_sum : ∑ i ∈ s, f i = n) (_hf_supp : ∀ i, f i ≠ 0 → i ∈ s) :
    ∀ g ∈ s.piAntidiag n,
      (Nat.multinomial s g : ℝ) * ∏ i ∈ s, ((f i : ℝ) / n) ^ (g i) ≤
      (Nat.multinomial s f : ℝ) * ∏ i ∈ s, ((f i : ℝ) / n) ^ (f i) := by
  -- Prove by strong induction on `excess g := ∑ i ∈ s, (g i - f i)`.
  intro g hg
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  suffices ∀ d : ℕ, ∀ g ∈ s.piAntidiag n, (∑ i ∈ s, (g i - f i)) = d →
      (Nat.multinomial s g : ℝ) * ∏ i ∈ s, ((f i : ℝ) / n) ^ (g i) ≤
      (Nat.multinomial s f : ℝ) * ∏ i ∈ s, ((f i : ℝ) / n) ^ (f i) by
    exact this _ g hg rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro g hg hd
    rw [Finset.mem_piAntidiag] at hg
    have hg_sum : ∑ i ∈ s, g i = n := hg.1
    by_cases hd0 : d = 0
    · -- g i ≤ f i for all i ∈ s, and same sum => g = f on s!
      have hle : ∀ i ∈ s, g i ≤ f i := by
        intro i hi
        have hsub0 : g i - f i = 0 := by
          have := Finset.sum_eq_zero_iff.mp (hd.trans hd0) i hi
          exact this
        omega
      have heq_on : ∀ i ∈ s, g i = f i := by
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨i₀, hi₀, hne⟩
        have hlt : g i₀ < f i₀ := Nat.lt_of_le_of_ne (hle i₀ hi₀) hne
        have hsum_lt : ∑ i ∈ s, g i < ∑ i ∈ s, f i :=
          Finset.sum_lt_sum hle ⟨i₀, hi₀, hlt⟩
        omega
      have hmult : Nat.multinomial s g = Nat.multinomial s f :=
        Nat.multinomial_congr fun i hi => heq_on i hi
      rw [hmult]
      apply le_of_eq
      congr 1
      exact Finset.prod_congr rfl fun i hi => by rw [heq_on i hi]
    · -- d > 0: find i ∈ s with f i < g i and j ∈ s with g j < f j!
      have hex_i : ∃ i ∈ s, f i < g i := by
        by_contra hnot
        push Not at hnot
        have hzero : ∑ i ∈ s, (g i - f i) = 0 :=
          Finset.sum_eq_zero fun i hi => Nat.sub_eq_zero_of_le (hnot i hi)
        exact hd0 (hd.symm.trans hzero)
      rcases hex_i with ⟨i, hi, hfi_lt⟩
      -- If f i = 0 then (f i / n)^(g i) = 0 since g i > 0, so LHS = 0 ≤ RHS!
      by_cases hfi0 : f i = 0
      · have hprod0 : ∏ k ∈ s, ((f k : ℝ) / n) ^ (g k) = 0 := by
          apply Finset.prod_eq_zero hi
          rw [hfi0, Nat.cast_zero, zero_div, zero_pow (by omega : g i ≠ 0)]
        rw [hprod0, mul_zero]
        exact mul_nonneg (Nat.cast_nonneg _)
          (Finset.prod_nonneg fun k _ => pow_nonneg (div_nonneg (Nat.cast_nonneg _) hn_pos.le) _)
      have hex_j : ∃ j ∈ s, g j < f j := by
        by_contra hnot
        push Not at hnot
        have hsum_lt : ∑ k ∈ s, f k < ∑ k ∈ s, g k :=
          Finset.sum_lt_sum hnot ⟨i, hi, hfi_lt⟩
        omega
      rcases hex_j with ⟨j, hj, hgj_lt⟩
      have hij : i ≠ j := by intro h; subst h; omega
      let g' : ι → ℕ := Function.update (Function.update g i (g i - 1)) j (g j + 1)
      have hg'_i : g' i = g i - 1 := by simp [g', Function.update_of_ne hij]
      have hg'_j : g' j = g j + 1 := by simp [g']
      have hg'_other : ∀ k, k ≠ i → k ≠ j → g' k = g k := by
        intro k hki hkj; simp [g', Function.update_of_ne hkj, Function.update_of_ne hki]
      have hg'_mem : g' ∈ s.piAntidiag n := by
        rw [Finset.mem_piAntidiag]
        constructor
        · have hsplit : ∀ h : ι → ℕ, ∑ k ∈ s, h k = h i + h j + ∑ k ∈ (s.erase i).erase j, h k := by
            intro h
            have hj_er : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
            rw [← Finset.add_sum_erase s h hi, ← Finset.add_sum_erase (s.erase i) h hj_er]
            ring
          rw [hsplit g', hg'_i, hg'_j]
          have hrest : ∑ k ∈ (s.erase i).erase j, g' k = ∑ k ∈ (s.erase i).erase j, g k := by
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [Finset.mem_erase, Finset.mem_erase] at hk
            exact hg'_other k hk.2.1 hk.1
          rw [hrest]
          have horig := hsplit g
          omega
        · intro k hk
          by_cases hkj : k = j
          · exact hkj ▸ hj
          · by_cases hki : k = i
            · exact hki ▸ hi
            · rw [hg'_other k hki hkj] at hk
              exact hg.2 k hk
      have hg'_d : ∑ k ∈ s, (g' k - f k) = d - 1 := by
        have hsplit : ∀ h : ι → ℕ, ∑ k ∈ s, (h k - f k) =
            (h i - f i) + (h j - f j) + ∑ k ∈ (s.erase i).erase j, (h k - f k) := by
          intro h
          have hj_er : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
          rw [← Finset.add_sum_erase s (fun k => h k - f k) hi,
              ← Finset.add_sum_erase (s.erase i) (fun k => h k - f k) hj_er]
          ring
        rw [hsplit g', hg'_i, hg'_j]
        have hrest : ∑ k ∈ (s.erase i).erase j, (g' k - f k) =
            ∑ k ∈ (s.erase i).erase j, (g k - f k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_erase, Finset.mem_erase] at hk
          rw [hg'_other k hk.2.1 hk.1]
        rw [hrest]
        have horig := hsplit g
        omega
      -- Key step: show term(g) ≤ term(g')!
      have hstep : (Nat.multinomial s g : ℝ) * ∏ k ∈ s, ((f k : ℝ) / n) ^ (g k) ≤
          (Nat.multinomial s g' : ℝ) * ∏ k ∈ s, ((f k : ℝ) / n) ^ (g' k) := by
        -- Compare via `Nat.multinomial_spec`:
        --   (g_j + 1) * multinomial(s, g') = g_i * multinomial(s, g)!
        have hmult_rel : (g j + 1) * Nat.multinomial s g' = g i * Nat.multinomial s g := by
          have hs1 := Nat.multinomial_spec s g
          have hs2 := Nat.multinomial_spec s g'
          rw [hg.1] at hs1
          rw [(Finset.mem_piAntidiag.mp hg'_mem).1] at hs2
          have hpsplit : ∀ h : ι → ℕ, ∏ k ∈ s, (h k)! =
              (h i)! * (h j)! * ∏ k ∈ (s.erase i).erase j, (h k)! := by
            intro h
            have hj_er : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
            rw [← Finset.mul_prod_erase s (fun k => (h k)!) hi,
                ← Finset.mul_prod_erase (s.erase i) (fun k => (h k)!) hj_er]
            ring
          have hrest_p : ∏ k ∈ (s.erase i).erase j, (g' k)! =
              ∏ k ∈ (s.erase i).erase j, (g k)! := by
            refine Finset.prod_congr rfl fun k hk => ?_
            rw [Finset.mem_erase, Finset.mem_erase] at hk
            rw [hg'_other k hk.2.1 hk.1]
          have hgi_fac : (g i)! = g i * (g i - 1)! := by
            cases hgi : g i with
            | zero => omega
            | succ m => simp [Nat.factorial_succ]
          have hgj_fac : (g j + 1)! = (g j + 1) * (g j)! := Nat.factorial_succ (g j)
          set R := (g i - 1)! * (g j)! * ∏ k ∈ (s.erase i).erase j, (g k)!
          have hR_pos : 0 < R := by
            apply Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
            exact Finset.prod_pos fun k _ => Nat.factorial_pos _
          have h1 : R * (g i * Nat.multinomial s g) = n ! := by
            rw [← hs1, hpsplit g, hgi_fac]; ring
          have h2 : R * ((g j + 1) * Nat.multinomial s g') = n ! := by
            rw [← hs2, hpsplit g', hg'_i, hg'_j, hgj_fac, hrest_p]; ring
          exact Nat.eq_of_mul_eq_mul_left hR_pos (h2.trans h1.symm)
        -- Split products over s at i and j:
        have hpsplitR : ∀ h : ι → ℕ, ∏ k ∈ s, ((f k : ℝ) / n) ^ (h k) =
            ((f i : ℝ) / n) ^ (h i) * ((f j : ℝ) / n) ^ (h j) *
            ∏ k ∈ (s.erase i).erase j, ((f k : ℝ) / n) ^ (h k) := by
          intro h
          have hj_er : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
          rw [← Finset.mul_prod_erase s (fun k => ((f k : ℝ) / n) ^ (h k)) hi,
              ← Finset.mul_prod_erase (s.erase i) (fun k => ((f k : ℝ) / n) ^ (h k)) hj_er]
          ring
        have hrest_r : ∏ k ∈ (s.erase i).erase j, ((f k : ℝ) / n) ^ (g' k) =
            ∏ k ∈ (s.erase i).erase j, ((f k : ℝ) / n) ^ (g k) := by
          refine Finset.prod_congr rfl fun k hk => ?_
          rw [Finset.mem_erase, Finset.mem_erase] at hk
          rw [hg'_other k hk.2.1 hk.1]
        have hgi_pow : ((f i : ℝ) / n) ^ (g i) = ((f i : ℝ) / n) * ((f i : ℝ) / n) ^ (g i - 1) := by
          cases hgi : g i with
          | zero => omega
          | succ m => rw [pow_succ']; simp
        have hgj_pow : ((f j : ℝ) / n) ^ (g j + 1) = ((f j : ℝ) / n) * ((f j : ℝ) / n) ^ (g j) := by
          rw [pow_succ']
        rw [hpsplitR g, hpsplitR g', hg'_i, hg'_j, hgi_pow, hgj_pow, hrest_r]
        set P0 : ℝ := ((f i : ℝ) / n) ^ (g i - 1) * ((f j : ℝ) / n) ^ (g j) *
            ∏ k ∈ (s.erase i).erase j, ((f k : ℝ) / n) ^ (g k)
        have hP0_nn : 0 ≤ P0 := by
          apply mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hn_pos.le) _)
            (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hn_pos.le) _))
          exact Finset.prod_nonneg fun k _ => pow_nonneg (div_nonneg (Nat.cast_nonneg _) hn_pos.le) _
        have hmr : ((g j + 1 : ℕ) : ℝ) * (Nat.multinomial s g' : ℝ) =
            (g i : ℝ) * (Nat.multinomial s g : ℝ) := by exact_mod_cast hmult_rel
        have hgj1_pos : (0 : ℝ) < ((g j + 1 : ℕ) : ℝ) := by positivity
        -- Need: multinomial(s, g) * (f i / n) ≤ multinomial(s, g') * (f j / n)
        have hcore : (Nat.multinomial s g : ℝ) * ((f i : ℝ) / n) ≤
            (Nat.multinomial s g' : ℝ) * ((f j : ℝ) / n) := by
          -- Multiply both sides by (g j + 1) * n > 0:
          -- LHS * (g j + 1) * n = multinomial(s, g) * (g j + 1) * f i
          -- RHS * (g j + 1) * n = multinomial(s, g) * g i * f j
          -- And (g j + 1) * f i ≤ f j * g i because g j + 1 ≤ f j and f i ≤ g i!
          have hineq_nat : (g j + 1) * f i ≤ g i * f j := by
            calc (g j + 1) * f i ≤ f j * f i := Nat.mul_le_mul_right (f i) (by omega)
              _ ≤ f j * g i := Nat.mul_le_mul_left (f j) (by omega)
              _ = g i * f j := Nat.mul_comm _ _
          have hineq_r : ((g j + 1 : ℕ) : ℝ) * (f i : ℝ) ≤ (g i : ℝ) * (f j : ℝ) := by
            exact_mod_cast hineq_nat
          have h1 : ((g j + 1 : ℕ) : ℝ) * ((Nat.multinomial s g : ℝ) * (f i : ℝ)) ≤
              ((g j + 1 : ℕ) : ℝ) * ((Nat.multinomial s g' : ℝ) * (f j : ℝ)) := by
            calc ((g j + 1 : ℕ) : ℝ) * ((Nat.multinomial s g : ℝ) * (f i : ℝ))
                = (Nat.multinomial s g : ℝ) * (((g j + 1 : ℕ) : ℝ) * (f i : ℝ)) := by ring
              _ ≤ (Nat.multinomial s g : ℝ) * ((g i : ℝ) * (f j : ℝ)) :=
                  mul_le_mul_of_nonneg_left hineq_r (Nat.cast_nonneg _)
              _ = ((g i : ℝ) * (Nat.multinomial s g : ℝ)) * (f j : ℝ) := by ring
              _ = (((g j + 1 : ℕ) : ℝ) * (Nat.multinomial s g' : ℝ)) * (f j : ℝ) := by rw [← hmr]
              _ = ((g j + 1 : ℕ) : ℝ) * ((Nat.multinomial s g' : ℝ) * (f j : ℝ)) := by ring
          have h2 := le_of_mul_le_mul_left h1 hgj1_pos
          calc (Nat.multinomial s g : ℝ) * ((f i : ℝ) / n)
              = ((Nat.multinomial s g : ℝ) * (f i : ℝ)) / n := by ring
            _ ≤ ((Nat.multinomial s g' : ℝ) * (f j : ℝ)) / n := div_le_div_of_nonneg_right h2 hn_pos.le
            _ = (Nat.multinomial s g' : ℝ) * ((f j : ℝ) / n) := by ring
        calc (Nat.multinomial s g : ℝ) *
              (((f i : ℝ) / n) * ((f i : ℝ) / n) ^ (g i - 1) * ((f j : ℝ) / n) ^ (g j) *
               ∏ k ∈ (s.erase i).erase j, ((f k : ℝ) / n) ^ (g k))
            = ((Nat.multinomial s g : ℝ) * ((f i : ℝ) / n)) * P0 := by dsimp [P0]; ring
          _ ≤ ((Nat.multinomial s g' : ℝ) * ((f j : ℝ) / n)) * P0 :=
              mul_le_mul_of_nonneg_right hcore hP0_nn
          _ = (Nat.multinomial s g' : ℝ) *
              (((f i : ℝ) / n) ^ (g i - 1) * (((f j : ℝ) / n) * ((f j : ℝ) / n) ^ (g j)) *
               ∏ k ∈ (s.erase i).erase j, ((f k : ℝ) / n) ^ (g k)) := by dsimp [P0]; ring
      exact le_trans hstep (ih (d - 1) (by omega) g' hg'_mem hg'_d)

/-- Exact two-sided multinomial bound (`count.tex`, eq. (multi)):
for `f : ι → ℕ` summing to `n > 0` on `s` (supported on `s`), with `v i = f i / n`:
  1. `(Nat.multinomial s f : ℝ) * ∏ i ∈ s, (v i)^(f i) ≤ 1`
  2. `1 ≤ (n + 1 : ℝ) ^ s.card * ((Nat.multinomial s f : ℝ) * ∏ i ∈ s, (v i)^(f i))`. -/
theorem multinomial_bounds {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {n : ℕ} (hn : 0 < n) (f : ι → ℕ)
    (hf_sum : ∑ i ∈ s, f i = n) (hf_supp : ∀ i, f i ≠ 0 → i ∈ s) :
    (Nat.multinomial s f : ℝ) * ∏ i ∈ s, ((f i : ℝ) / n) ^ (f i) ≤ 1 ∧
    1 ≤ ((n + 1 : ℝ) ^ s.card) *
        ((Nat.multinomial s f : ℝ) * ∏ i ∈ s, ((f i : ℝ) / n) ^ (f i)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_v : ∑ i ∈ s, ((f i : ℝ) / n) = 1 := by
    rw [← Finset.sum_div, ← Nat.cast_sum, hf_sum, div_self hn_pos.ne']
  have hexp : (1 : ℝ) = ∑ g ∈ s.piAntidiag n,
      (Nat.multinomial s g : ℝ) * ∏ i ∈ s, ((f i : ℝ) / n) ^ (g i) := by
    have h1 := Finset.sum_pow_eq_sum_piAntidiag s (fun i => (f i : ℝ) / n) n
    rw [hsum_v, one_pow] at h1
    exact h1
  have hf_mem : f ∈ s.piAntidiag n := Finset.mem_piAntidiag.mpr ⟨hf_sum, hf_supp⟩
  constructor
  · rw [hexp]
    exact Finset.single_le_sum
      (f := fun g => (Nat.multinomial s g : ℝ) * ∏ i ∈ s, ((f i : ℝ) / n) ^ (g i))
      (fun g _ => mul_nonneg (Nat.cast_nonneg _)
        (Finset.prod_nonneg fun i _ => pow_nonneg (div_nonneg (Nat.cast_nonneg _) hn_pos.le) _))
      hf_mem
  · calc (1 : ℝ)
        = ∑ g ∈ s.piAntidiag n,
            (Nat.multinomial s g : ℝ) * ∏ i ∈ s, ((f i : ℝ) / n) ^ (g i) := hexp
      _ ≤ ∑ _g ∈ s.piAntidiag n,
            ((Nat.multinomial s f : ℝ) * ∏ i ∈ s, ((f i : ℝ) / n) ^ (f i)) :=
          Finset.sum_le_sum fun g hg => multinomial_term_le_of_mode s hn f hf_sum hf_supp g hg
      _ = ((s.piAntidiag n).card : ℝ) *
            ((Nat.multinomial s f : ℝ) * ∏ i ∈ s, ((f i : ℝ) / n) ^ (f i)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n + 1 : ℝ) ^ s.card) *
            ((Nat.multinomial s f : ℝ) * ∏ i ∈ s, ((f i : ℝ) / n) ^ (f i)) := by
          apply mul_le_mul_of_nonneg_right
          · exact_mod_cast piAntidiag_card_le s n
          · exact mul_nonneg (Nat.cast_nonneg _)
              (Finset.prod_nonneg fun i _ => pow_nonneg (div_nonneg (Nat.cast_nonneg _) hn_pos.le) _)

/-!
## 2. Binomial Spare-Place Upper Bound (`count.tex` §3.4)

`Nat.choose (A + m) m ≤ (Real.exp 1 * (1 + A / m)) ^ m` for `m > 0`.
-/

theorem choose_add_le_exp_pow {A m : ℕ} (hm : 0 < m) :
    (Nat.choose (A + m) m : ℝ) ≤ (Real.exp 1 * (1 + (A : ℝ) / m)) ^ m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hAm_pos : (0 : ℝ) < (A : ℝ) + m := by positivity
  by_cases hA0 : A = 0
  · subst hA0
    simp only [zero_add, Nat.choose_self, Nat.cast_one, Nat.cast_zero, zero_div, add_zero, mul_one]
    exact one_le_pow₀ (Real.one_le_exp zero_le_one)
  · have hA_pos : (0 : ℝ) < A := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA0)
    -- From binomial expansion of `(m / (A+m) + A / (A+m)) ^ (A+m) = 1`:
    let p : ℝ := (m : ℝ) / ((A : ℝ) + m)
    let q : ℝ := (A : ℝ) / ((A : ℝ) + m)
    have hpq : p + q = 1 := by dsimp [p, q]; field_simp; ring
    have hp_pos : 0 < p := div_pos hm_pos hAm_pos
    have hq_pos : 0 < q := div_pos hA_pos hAm_pos
    have hbin : (Nat.choose (A + m) m : ℝ) * p ^ m * q ^ A ≤ 1 := by
      have h1 : (p + q) ^ (A + m) = 1 := by rw [hpq, one_pow]
      rw [add_pow] at h1
      have hmem : m ∈ Finset.range (A + m + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum
        (f := fun k => p ^ k * q ^ (A + m - k) * (Nat.choose (A + m) k : ℝ))
        (fun k _ => mul_nonneg (mul_nonneg (pow_nonneg hp_pos.le _) (pow_nonneg hq_pos.le _))
          (Nat.cast_nonneg _))
        hmem
      rw [h1, Nat.add_sub_cancel] at hle
      linarith
    have hq_inv : q⁻¹ ^ A ≤ Real.exp m := by
      have hq_eq : q⁻¹ = 1 + (m : ℝ) / A := by
        dsimp [q]
        field_simp
      rw [hq_eq]
      calc (1 + (m : ℝ) / A) ^ A
          ≤ (Real.exp ((m : ℝ) / A)) ^ A :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ((m : ℝ) / A)]) A
        _ = Real.exp ((A : ℝ) * ((m : ℝ) / A)) := by rw [← Real.exp_natCast_mul]
        _ = Real.exp m := by congr 1; field_simp
    have hp_inv : p⁻¹ = 1 + (A : ℝ) / m := by
      dsimp [p]; field_simp; ring
    have h_iso : (Nat.choose (A + m) m : ℝ) ≤ p⁻¹ ^ m * q⁻¹ ^ A := by
      have hpm : 0 < p ^ m := pow_pos hp_pos m
      have hqa : 0 < q ^ A := pow_pos hq_pos A
      have hmul : (Nat.choose (A + m) m : ℝ) * (p ^ m * q ^ A) ≤ 1 := by linarith
      calc (Nat.choose (A + m) m : ℝ)
          = (Nat.choose (A + m) m : ℝ) * (p ^ m * q ^ A) * (p⁻¹ ^ m * q⁻¹ ^ A) := by
            rw [inv_pow, inv_pow]; field_simp
        _ ≤ 1 * (p⁻¹ ^ m * q⁻¹ ^ A) :=
            mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = p⁻¹ ^ m * q⁻¹ ^ A := one_mul _
    calc (Nat.choose (A + m) m : ℝ)
        ≤ p⁻¹ ^ m * q⁻¹ ^ A := h_iso
      _ ≤ p⁻¹ ^ m * Real.exp m := mul_le_mul_of_nonneg_left hq_inv (by positivity)
      _ = (Real.exp 1 * (1 + (A : ℝ) / m)) ^ m := by
          rw [hp_inv, mul_pow, ← Real.exp_natCast_mul, mul_one, mul_comm]

/-!
## 3. Exact Hypergeometric Matching Permutation Count (`count.tex`, eq. (hyper))

Given disjoint groups `G g` (`g : Γ`, finite) of sizes `p g`, target group-P counts `c g ≤ p g`
with `∑ g, c g = bP`, `∑ g, (p g - c g) = bQ`, `bP + bQ = bTot`, and `m` spare slots:
the number of bijections `π : (Σ g, G g) ⊕ Fin m ≃ (Fin bP ⊕ Fin bQ) ⊕ Fin m`
mapping all spares into `Sum.inr` (`Fin m`) and mapping exactly `c g` elements of group `g`
into `Sum.inl (Sum.inl _)` (`Fin bP`) is EXACTLY:
  `(∏ g, Nat.choose (p g) (c g)) * bP ! * bQ ! * m !`.
-/

def isInlInl {α β γ : Type*} : (α ⊕ β) ⊕ γ → Bool
  | Sum.inl (Sum.inl _) => true
  | _ => false

theorem card_matching_perms {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (G : Γ → Type*) [∀ g, Fintype (G g)] [∀ g, DecidableEq (G g)]
    (c : Γ → ℕ) (bP bQ m : ℕ)
    (_hc_le : ∀ g, c g ≤ Fintype.card (G g))
    (hsumP : ∑ g : Γ, c g = bP)
    (hsumQ : ∑ g : Γ, (Fintype.card (G g) - c g) = bQ) :
    Fintype.card
      {π : ((Σ g : Γ, G g) ⊕ Fin m) ≃ ((Fin bP ⊕ Fin bQ) ⊕ Fin m) //
        (∀ s : Fin m, (π (Sum.inr s)).isRight) ∧
        (∀ g : Γ, (Finset.univ.filter fun x : G g =>
          isInlInl (π (Sum.inl ⟨g, x⟩)) = true).card = c g)} =
    (∏ g : Γ, Nat.choose (Fintype.card (G g)) (c g)) *
      (Nat.factorial bP * Nat.factorial bQ * Nat.factorial m) := by
  classical
  -- Construct an explicit equivalence with:
  --   Σ (S : ∀ g, {T : Finset (G g) // T.card = c g}),
  --     ((Σ g, {x : G g // x ∈ (S g).1}) ≃ Fin bP) ×
  --     ((Σ g, {x : G g // x ∉ (S g).1}) ≃ Fin bQ) ×
  --     (Fin m ≃ Fin m)
  let Choice := ∀ g : Γ, {T : Finset (G g) // T.card = c g}
  let Bundle (S : Choice) :=
    ((Σ g : Γ, {x : G g // x ∈ (S g).1}) ≃ Fin bP) ×
    ((Σ g : Γ, {x : G g // x ∉ (S g).1}) ≃ Fin bQ) ×
    (Fin m ≃ Fin m)
  -- For any S : Choice, compute the card of Bundle S:
  have hcard_P : ∀ S : Choice, Fintype.card (Σ g : Γ, {x : G g // x ∈ (S g).1}) = bP := by
    intro S
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_coe]
    calc ∑ g : Γ, (S g).1.card = ∑ g : Γ, c g := Finset.sum_congr rfl fun g _ => (S g).2
      _ = bP := hsumP
  have hcard_Q : ∀ S : Choice, Fintype.card (Σ g : Γ, {x : G g // x ∉ (S g).1}) = bQ := by
    intro S
    rw [Fintype.card_sigma]
    have hcomp : ∀ g : Γ, Fintype.card {x : G g // x ∉ (S g).1} = Fintype.card (G g) - c g := by
      intro g
      have h1 := Fintype.card_subtype_compl (fun x : G g => x ∈ (S g).1)
      rw [Fintype.card_coe, (S g).2] at h1
      exact h1
    simp_rw [hcomp]
    exact hsumQ
  have hcard_bundle : ∀ S : Choice,
      Fintype.card (Bundle S) = Nat.factorial bP * Nat.factorial bQ * Nat.factorial m := by
    intro S
    dsimp [Bundle]
    rw [Fintype.card_prod, Fintype.card_prod, ← mul_assoc]
    have eP : (Σ g : Γ, {x : G g // x ∈ (S g).1}) ≃ Fin bP :=
      Fintype.equivFinOfCardEq (hcard_P S)
    have eQ : (Σ g : Γ, {x : G g // x ∉ (S g).1}) ≃ Fin bQ :=
      Fintype.equivFinOfCardEq (hcard_Q S)
    rw [Fintype.card_congr (Equiv.equivCongr eP (Equiv.refl _)),
        Fintype.card_congr (Equiv.equivCongr eQ (Equiv.refl _)),
        Fintype.card_perm, Fintype.card_perm, Fintype.card_perm,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  -- Define the constructive map `mkPerm : (Σ S : Choice, Bundle S) → MatchingPerms` and prove it is bijective!
  let MatchingPerms :=
    {π : ((Σ g : Γ, G g) ⊕ Fin m) ≃ ((Fin bP ⊕ Fin bQ) ⊕ Fin m) //
      (∀ s : Fin m, (π (Sum.inr s)).isRight) ∧
      (∀ g : Γ, (Finset.univ.filter fun x : G g =>
        isInlInl (π (Sum.inl ⟨g, x⟩)) = true).card = c g)}
  let mkSplit (S : Choice) : (Σ g : Γ, G g) ≃
      ((Σ g : Γ, {x : G g // x ∈ (S g).1}) ⊕ (Σ g : Γ, {x : G g // x ∉ (S g).1})) :=
    { toFun := fun ⟨g, x⟩ =>
        if hx : x ∈ (S g).1 then Sum.inl ⟨g, ⟨x, hx⟩⟩ else Sum.inr ⟨g, ⟨x, hx⟩⟩
      invFun := Sum.elim (fun ⟨g, ⟨x, _⟩⟩ => ⟨g, x⟩) (fun ⟨g, ⟨x, _⟩⟩ => ⟨g, x⟩)
      left_inv := fun ⟨g, x⟩ => by by_cases hx : x ∈ (S g).1 <;> simp [hx]
      right_inv := fun y => by
        rcases y with ⟨g, ⟨x, hx⟩⟩ | ⟨g, ⟨x, hx⟩⟩
        · dsimp only [Sum.elim]
          split
          · rfl
          · next h => exact absurd hx h
        · dsimp only [Sum.elim]
          split
          · next h => exact absurd h hx
          · rfl }
  let mkPerm : (Σ S : Choice, Bundle S) → MatchingPerms := fun ⟨S, eP, eQ, eS⟩ =>
    let π := Equiv.sumCongr ((mkSplit S).trans (Equiv.sumCongr eP eQ)) eS
    ⟨π,
     fun s => by simp [π],
     fun g => by
       have hfilt : (Finset.univ.filter fun x : G g =>
           isInlInl (π (Sum.inl ⟨g, x⟩)) = true) = (S g).1 := by
         ext x
         by_cases hx : x ∈ (S g).1 <;> simp [π, mkSplit, isInlInl, hx]
       rw [hfilt]
       exact (S g).2⟩
  have hmk_inj : Function.Injective mkPerm := by
    rintro ⟨S₁, eP₁, eQ₁, eS₁⟩ ⟨S₂, eP₂, eQ₂, eS₂⟩ hEq
    have hπ : (mkPerm ⟨S₁, eP₁, eQ₁, eS₁⟩).1 = (mkPerm ⟨S₂, eP₂, eQ₂, eS₂⟩).1 :=
      congrArg Subtype.val hEq
    have hS : S₁ = S₂ := by
      funext g
      apply Subtype.ext
      ext x
      have hval := Equiv.congr_fun hπ (Sum.inl ⟨g, x⟩)
      by_cases h1 : x ∈ (S₁ g).1 <;> by_cases h2 : x ∈ (S₂ g).1 <;>
        simp [mkPerm, mkSplit, h1, h2] at hval ⊢
    subst hS
    have heP : eP₁ = eP₂ := by
      apply Equiv.ext
      rintro ⟨g, ⟨x, hx⟩⟩
      have hval := Equiv.congr_fun hπ (Sum.inl ⟨g, x⟩)
      simp [mkPerm, mkSplit, hx] at hval
      exact hval
    have heQ : eQ₁ = eQ₂ := by
      apply Equiv.ext
      rintro ⟨g, ⟨x, hx⟩⟩
      have hval := Equiv.congr_fun hπ (Sum.inl ⟨g, x⟩)
      simp [mkPerm, mkSplit, hx] at hval
      exact hval
    have heS : eS₁ = eS₂ := by
      apply Equiv.ext
      intro s
      have hval := Equiv.congr_fun hπ (Sum.inr s)
      simp [mkPerm] at hval
      exact hval
    subst heP; subst heQ; subst heS; rfl
  have hmk_surj : Function.Surjective mkPerm := by
    rintro ⟨π, hspare, hcnt⟩
    let S : Choice := fun g =>
      ⟨Finset.univ.filter fun x : G g =>
        isInlInl (π (Sum.inl ⟨g, x⟩)) = true, hcnt g⟩
    have hright_iff : ∀ z, (π z).isRight ↔ z.isRight := by
      let inR : Finset ((Σ g : Γ, G g) ⊕ Fin m) := Finset.univ.image Sum.inr
      let outR : Finset ((Fin bP ⊕ Fin bQ) ⊕ Fin m) := Finset.univ.image Sum.inr
      have hsub : inR.image π ⊆ outR := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
        rcases Finset.mem_image.mp hz with ⟨s, _, rfl⟩
        cases hπ : π (Sum.inr s) with
        | inl _ => exfalso; have := hspare s; simp [hπ] at this
        | inr t => exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩
      have hcard_eq : (inR.image π).card = outR.card := by
        rw [Finset.card_image_of_injective _ π.injective,
            Finset.card_image_of_injective _ Sum.inr_injective,
            Finset.card_image_of_injective _ Sum.inr_injective]
      have himg_eq : inR.image π = outR := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
      intro z
      constructor
      · intro hR
        have hy : π z ∈ outR := by
          cases hπ : π z with
          | inl _ => simp [hπ] at hR
          | inr t => exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩
        rw [← himg_eq] at hy
        rcases Finset.mem_image.mp hy with ⟨z', hz', hEq⟩
        have := π.injective hEq
        subst this
        rcases Finset.mem_image.mp hz' with ⟨s, _, rfl⟩
        simp
      · intro hR
        cases z with
        | inl _ => simp at hR
        | inr s => exact hspare s
    let toS : Fin m → Fin m := fun s =>
      match h : π (Sum.inr s) with
      | Sum.inr t => t
      | Sum.inl _ => False.elim (by have := hspare s; simp [h] at this)
    have htoS_spec : ∀ s : Fin m, π (Sum.inr s) = Sum.inr (toS s) := by
      intro s; dsimp [toS]; split
      · assumption
      · exfalso; have := hspare s; simp_all
    have htoS_inj : Function.Injective toS := fun s₁ s₂ hEq =>
      Sum.inr_injective (π.injective ((htoS_spec s₁).trans (by rw [hEq, ← htoS_spec s₂])))
    let eS : Fin m ≃ Fin m := Equiv.ofBijective toS (Finite.injective_iff_bijective.mp htoS_inj)
    let toP : (Σ g : Γ, {x : G g // x ∈ (S g).1}) → Fin bP := fun ⟨g, ⟨x, hx⟩⟩ =>
      match h : π (Sum.inl ⟨g, x⟩) with
      | Sum.inl (Sum.inl p) => p
      | Sum.inl (Sum.inr _) => False.elim (by
          have hmem := (Finset.mem_filter.mp hx).2; rw [h] at hmem; simp [isInlInl] at hmem)
      | Sum.inr _ => False.elim (by
          have hmem := (Finset.mem_filter.mp hx).2; rw [h] at hmem; simp [isInlInl] at hmem)
    have htoP_spec : ∀ a : (Σ g : Γ, {x : G g // x ∈ (S g).1}),
        π (Sum.inl ⟨a.1, a.2.1⟩) = Sum.inl (Sum.inl (toP a)) := by
      rintro ⟨g, ⟨x, hx⟩⟩; dsimp [toP]
      split
      · assumption
      · next h => exfalso; have hmem := (Finset.mem_filter.mp hx).2; rw [h] at hmem; simp [isInlInl] at hmem
      · next h => exfalso; have hmem := (Finset.mem_filter.mp hx).2; rw [h] at hmem; simp [isInlInl] at hmem
    have htoP_inj : Function.Injective toP := by
      intro a₁ a₂ hEq
      have h4 := Sum.inl_injective (π.injective ((htoP_spec a₁).trans (by rw [hEq, ← htoP_spec a₂])))
      rcases a₁ with ⟨g₁, ⟨x₁, hx₁⟩⟩; rcases a₂ with ⟨g₂, ⟨x₂, hx₂⟩⟩
      simp only [Sigma.mk.inj_iff] at h4
      rcases h4 with ⟨rfl, hxEq⟩
      simp only [heq_eq_eq] at hxEq; subst hxEq; rfl
    let eP : (Σ g : Γ, {x : G g // x ∈ (S g).1}) ≃ Fin bP :=
      Equiv.ofBijective toP ((Fintype.bijective_iff_injective_and_card toP).mpr
        ⟨htoP_inj, by rw [hcard_P S, Fintype.card_fin]⟩)
    let toQ : (Σ g : Γ, {x : G g // x ∉ (S g).1}) → Fin bQ := fun ⟨g, ⟨x, hx⟩⟩ =>
      match h : π (Sum.inl ⟨g, x⟩) with
      | Sum.inl (Sum.inr q) => q
      | Sum.inl (Sum.inl _) => False.elim (hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h]; rfl⟩))
      | Sum.inr _ => False.elim (by
          have := (hright_iff (Sum.inl ⟨g, x⟩)).mp (by simp [h]); simp at this)
    have htoQ_spec : ∀ a : (Σ g : Γ, {x : G g // x ∉ (S g).1}),
        π (Sum.inl ⟨a.1, a.2.1⟩) = Sum.inl (Sum.inr (toQ a)) := by
      rintro ⟨g, ⟨x, hx⟩⟩; dsimp [toQ]
      split
      · assumption
      · next h => exfalso; exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h]; rfl⟩)
      · next h => exfalso; have := (hright_iff (Sum.inl ⟨g, x⟩)).mp (by simp [h]); simp at this
    have htoQ_inj : Function.Injective toQ := by
      intro a₁ a₂ hEq
      have h4 := Sum.inl_injective (π.injective ((htoQ_spec a₁).trans (by rw [hEq, ← htoQ_spec a₂])))
      rcases a₁ with ⟨g₁, ⟨x₁, hx₁⟩⟩; rcases a₂ with ⟨g₂, ⟨x₂, hx₂⟩⟩
      simp only [Sigma.mk.inj_iff] at h4
      rcases h4 with ⟨rfl, hxEq⟩
      simp only [heq_eq_eq] at hxEq; subst hxEq; rfl
    let eQ : (Σ g : Γ, {x : G g // x ∉ (S g).1}) ≃ Fin bQ :=
      Equiv.ofBijective toQ ((Fintype.bijective_iff_injective_and_card toQ).mpr
        ⟨htoQ_inj, by rw [hcard_Q S, Fintype.card_fin]⟩)
    refine ⟨⟨S, eP, eQ, eS⟩, ?_⟩
    apply Subtype.ext
    ext z
    cases z with
    | inr s =>
      simpa [mkPerm, eS] using (htoS_spec s).symm
    | inl gx =>
      rcases gx with ⟨g, x⟩
      by_cases hx : x ∈ (S g).1
      · simpa [mkPerm, mkSplit, hx, eP] using (htoP_spec ⟨g, ⟨x, hx⟩⟩).symm
      · simpa [mkPerm, mkSplit, hx, eQ] using (htoQ_spec ⟨g, ⟨x, hx⟩⟩).symm
  have hcard_eq : Fintype.card (Σ S : Choice, Bundle S) = Fintype.card MatchingPerms :=
    Fintype.card_of_bijective ⟨hmk_inj, hmk_surj⟩
  rw [← hcard_eq, Fintype.card_sigma]
  simp_rw [hcard_bundle]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  congr 1
  dsimp [Choice]
  rw [Fintype.card_pi]
  refine Finset.prod_congr rfl fun g _ => ?_
  have hpow : Fintype.card {T : Finset (G g) // T.card = c g} =
      (Finset.powersetCard (c g) (Finset.univ : Finset (G g))).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_of_bijective
      (f := fun T : {T : Finset (G g) // T.card = c g} =>
        (⟨T.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, T.2⟩⟩ :
          Finset.powersetCard (c g) (Finset.univ : Finset (G g)))) ?_
    constructor
    · intro a b h; exact Subtype.ext (by simpa using congrArg Subtype.val h)
    · rintro ⟨T, hT⟩
      exact ⟨⟨T, (Finset.mem_powersetCard.mp hT).2⟩, rfl⟩
  rw [hpow, Finset.card_powersetCard, Finset.card_univ]

/-!
## 4. Exact Factorial Collapse Identity (`count.tex`, eq. (collapse))
-/

/-- Length-≤2 signatures over a finite type space `Pool × Bool` (`false = P`, `true = Q`). -/
abbrev Sig (Pool : Type*) := Option ((Pool × Bool) × Option (Pool × Bool))

theorem factorial_collapse_identity {Pool : Type*} [Fintype Pool] [DecidableEq Pool]
    (Nsig : Sig Pool → ℕ) :
    let a : (Pool × Bool) → ℕ := fun s =>
      Nsig (some (s, none)) + ∑ t : Pool × Bool, Nsig (some (s, some t))
    let p0 : Option Pool → ℕ := fun
      | none => Nsig none
      | some k => a (k, false) + a (k, true)
    let ps : (Pool × Bool) → Option Pool → ℕ := fun s => fun
      | none => Nsig (some (s, none))
      | some k => Nsig (some (s, some (k, false))) + Nsig (some (s, some (k, true)))
    Nat.multinomial Finset.univ p0 *
      (∏ s : Pool × Bool, Nat.multinomial Finset.univ (ps s)) *
      (∏ k : Pool, Nat.choose (p0 (some k)) (a (k, false))) *
      (∏ s : Pool × Bool, ∏ k : Pool,
        Nat.choose (ps s (some k)) (Nsig (some (s, some (k, false))))) =
    Nat.multinomial Finset.univ Nsig := by
  intro a p0 ps
  -- Verify sum identities:
  have hsum_ps : ∀ s : Pool × Bool, ∑ ok : Option Pool, ps s ok = a s := by
    intro s
    rw [Fintype.sum_option]
    dsimp [ps, a]
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [add_comm]
  have hsum_sig : ∑ σ : Sig Pool, Nsig σ = ∑ ok : Option Pool, p0 ok := by
    rw [Fintype.sum_option, Fintype.sum_option]
    dsimp [p0]
    congr 1
    rw [Fintype.sum_prod_type]
    have h1 : ∀ s : Pool × Bool, ∑ ot : Option (Pool × Bool), Nsig (some (s, ot)) = a s := by
      intro s; rw [Fintype.sum_option]
    simp_rw [h1]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [add_comm]
  -- Multiply both sides by the strictly positive denominator:
  --   D := (∏ σ, (Nsig σ)!) * (∏ s, (a s)!) * (∏ k, (p0 (some k))!) * (∏ s, ∏ k, (ps s (some k))!)
  let D := (∏ σ : Sig Pool, (Nsig σ)!) * (∏ s : Pool × Bool, (a s)!) *
           (∏ k : Pool, (p0 (some k))!) * (∏ s : Pool × Bool, ∏ k : Pool, (ps s (some k))!)
  have hD_pos : 0 < D := by
    apply Nat.mul_pos (Nat.mul_pos (Nat.mul_pos _ _) _) _
    · exact Finset.prod_pos fun _ _ => Nat.factorial_pos _
    · exact Finset.prod_pos fun _ _ => Nat.factorial_pos _
    · exact Finset.prod_pos fun _ _ => Nat.factorial_pos _
    · exact Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Nat.factorial_pos _
  apply Nat.eq_of_mul_eq_mul_left hD_pos
  -- Expand factorials of each side:
  have hprod_sig : (∏ σ : Sig Pool, (Nsig σ)!) =
      (Nsig none)! * (∏ s : Pool × Bool, (Nsig (some (s, none)))!) *
      (∏ s : Pool × Bool, ∏ k : Pool,
        (Nsig (some (s, some (k, false))))! * (Nsig (some (s, some (k, true))))!) := by
    rw [Fintype.prod_option, Fintype.prod_prod_type]
    have hinner : ∀ s : Pool × Bool, (∏ ot : Option (Pool × Bool), (Nsig (some (s, ot)))!) =
        (Nsig (some (s, none)))! * ∏ k : Pool,
          (Nsig (some (s, some (k, false))))! * (Nsig (some (s, some (k, true))))! := by
      intro s
      rw [Fintype.prod_option, Fintype.prod_prod_type]
      congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      simp [mul_comm]
    simp_rw [hinner, Finset.prod_mul_distrib, mul_assoc]
  have hprod_a : (∏ s : Pool × Bool, (a s)!) =
      ∏ k : Pool, (a (k, false))! * (a (k, true))! := by
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp [mul_comm]
  have hchoose0 : (∏ k : Pool, (a (k, false))! * (a (k, true))!) *
      (∏ k : Pool, Nat.choose (p0 (some k)) (a (k, false))) =
      ∏ k : Pool, (p0 (some k))! := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hsub : p0 (some k) - a (k, false) = a (k, true) := by dsimp [p0]; omega
    have hch := Nat.choose_mul_factorial_mul_factorial (by dsimp [p0]; omega : a (k, false) ≤ p0 (some k))
    rw [hsub] at hch
    linarith
  have hchooseS : ∀ s : Pool × Bool,
      (∏ k : Pool, (Nsig (some (s, some (k, false))))! * (Nsig (some (s, some (k, true))))!) *
      (∏ k : Pool, Nat.choose (ps s (some k)) (Nsig (some (s, some (k, false))))) =
      ∏ k : Pool, (ps s (some k))! := by
    intro s
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hsub : ps s (some k) - Nsig (some (s, some (k, false))) = Nsig (some (s, some (k, true))) := by
      dsimp [ps]; omega
    have hch := Nat.choose_mul_factorial_mul_factorial
      (by dsimp [ps]; omega : Nsig (some (s, some (k, false))) ≤ ps s (some k))
    rw [hsub] at hch
    linarith
  have hspec0 : (Nsig none)! * (∏ k : Pool, (p0 (some k))!) * Nat.multinomial Finset.univ p0 =
      (∑ ok : Option Pool, p0 ok)! := by
    have h := Nat.multinomial_spec Finset.univ p0
    rw [Fintype.prod_option] at h
    simpa [p0, mul_assoc] using h
  have hspecS : ∀ s : Pool × Bool,
      (Nsig (some (s, none)))! * (∏ k : Pool, (ps s (some k))!) *
      Nat.multinomial Finset.univ (ps s) = (a s)! := by
    intro s
    have h := Nat.multinomial_spec Finset.univ (ps s)
    rw [Fintype.prod_option, hsum_ps s] at h
    simpa [ps, mul_assoc] using h
  have hspecN : (∏ σ : Sig Pool, (Nsig σ)!) * Nat.multinomial Finset.univ Nsig =
      (∑ ok : Option Pool, p0 ok)! := by
    have h := Nat.multinomial_spec Finset.univ Nsig
    rw [hsum_sig] at h
    exact h
  -- Now chain exact algebraic rearrangements on both sides!
  have hS_all :
      (∏ s : Pool × Bool, (Nsig (some (s, none)))!) *
      (∏ s : Pool × Bool, ∏ k : Pool, (ps s (some k))!) *
      (∏ s : Pool × Bool, Nat.multinomial Finset.univ (ps s)) =
      ∏ s : Pool × Bool, (a s)! := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun s _ => hspecS s
  have hchS_all :
      (∏ s : Pool × Bool, ∏ k : Pool,
        (Nsig (some (s, some (k, false))))! * (Nsig (some (s, some (k, true))))!) *
      (∏ s : Pool × Bool, ∏ k : Pool,
        Nat.choose (ps s (some k)) (Nsig (some (s, some (k, false))))) =
      ∏ s : Pool × Bool, ∏ k : Pool, (ps s (some k))! := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun s _ => hchooseS s
  -- Assemble RHS = (∑ p0)! * (∏ a!) * (∏ p0_k!) * (∏ ps_sk!)
  have hrhs : D * Nat.multinomial Finset.univ Nsig =
      (∑ ok : Option Pool, p0 ok)! * (∏ s : Pool × Bool, (a s)!) *
      (∏ k : Pool, (p0 (some k))!) * (∏ s : Pool × Bool, ∏ k : Pool, (ps s (some k))!) := by
    dsimp [D]
    calc ((∏ σ, (Nsig σ)!) * (∏ s, (a s)!) * (∏ k, (p0 (some k))!) * (∏ s, ∏ k, (ps s (some k))!)) *
          Nat.multinomial Finset.univ Nsig
        = ((∏ σ, (Nsig σ)!) * Nat.multinomial Finset.univ Nsig) *
          (∏ s, (a s)!) * (∏ k, (p0 (some k))!) * (∏ s, ∏ k, (ps s (some k))!) := by ring
      _ = _ := by rw [hspecN]
  rw [hrhs]
  dsimp [D]
  rw [hprod_sig]
  set P_none := (Nsig none)!
  set P_snone := ∏ s : Pool × Bool, (Nsig (some (s, none)))!
  set P_sk_pq := ∏ s : Pool × Bool, ∏ k : Pool,
      (Nsig (some (s, some (k, false))))! * (Nsig (some (s, some (k, true))))!
  set P_a := ∏ s : Pool × Bool, (a s)!
  set P_p0 := ∏ k : Pool, (p0 (some k))!
  set P_ps := ∏ s : Pool × Bool, ∏ k : Pool, (ps s (some k))!
  set M0 := Nat.multinomial Finset.univ p0
  set MS := ∏ s : Pool × Bool, Nat.multinomial Finset.univ (ps s)
  set C0 := ∏ k : Pool, Nat.choose (p0 (some k)) (a (k, false))
  set CS := ∏ s : Pool × Bool, ∏ k : Pool,
      Nat.choose (ps s (some k)) (Nsig (some (s, some (k, false))))
  have h1 : P_a * C0 = P_p0 := by rw [hprod_a]; exact hchoose0
  have h2 : P_sk_pq * CS = P_ps := hchS_all
  have h3 : P_snone * P_ps * MS = P_a := hS_all
  have h4 : P_none * P_p0 * M0 = (∑ ok : Option Pool, p0 ok)! := hspec0
  calc (P_none * P_snone * P_sk_pq * P_a * P_p0 * P_ps) * (M0 * MS * C0 * CS)
      = (P_none * P_p0 * M0) * (P_snone * P_ps * MS) * (P_a * C0) * (P_sk_pq * CS) := by ring
    _ = (∑ ok : Option Pool, p0 ok)! * P_a * P_p0 * P_ps := by rw [h4, h3, h1, h2]

/-!
## 5. Weighted Entropy Upper Bound: `∏ σ ∈ Σ, (λ σ) ^ (-λ σ) ≤ |Σ|`
-/

theorem entropy_prod_le_card {ι : Type*} (s : Finset ι) (lam : ι → ℝ)
    (hpos : ∀ i ∈ s, 0 < lam i) (hsum : ∑ i ∈ s, lam i = 1) :
    ∑ i ∈ s, lam i * (-Real.log (lam i)) ≤ Real.log (s.card : ℝ) := by
  have hs_ne : s.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hsum
    norm_num at hsum
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs_ne.card_pos
  -- Using `log(1 / (|s| * lam i)) ≤ 1 / (|s| * lam i) - 1`, multiply by `lam i > 0` and sum!
  have hterm : ∀ i ∈ s, lam i * Real.log (1 / ((s.card : ℝ) * lam i)) ≤
      (1 : ℝ) / (s.card : ℝ) - lam i := by
    intro i hi
    have hl := hpos i hi
    have hlog := Real.log_le_sub_one_of_pos (div_pos one_pos (mul_pos hcard_pos hl))
    have hmul := mul_le_mul_of_nonneg_left hlog hl.le
    calc lam i * Real.log (1 / ((s.card : ℝ) * lam i))
        ≤ lam i * (1 / ((s.card : ℝ) * lam i) - 1) := hmul
      _ = (1 : ℝ) / (s.card : ℝ) - lam i := by field_simp
  have hsum_le := Finset.sum_le_sum hterm
  have hrhs : ∑ i ∈ s, ((1 : ℝ) / (s.card : ℝ) - lam i) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum]
    field_simp
    ring
  rw [hrhs] at hsum_le
  have hlhs : ∑ i ∈ s, lam i * Real.log (1 / ((s.card : ℝ) * lam i)) =
      (∑ i ∈ s, lam i * (-Real.log (lam i))) - Real.log (s.card : ℝ) := by
    have h1 : ∀ i ∈ s, lam i * Real.log (1 / ((s.card : ℝ) * lam i)) =
        lam i * (-Real.log (lam i)) - lam i * Real.log (s.card : ℝ) := by
      intro i hi
      have hl := hpos i hi
      rw [one_div, Real.log_inv, Real.log_mul hcard_pos.ne' hl.ne']
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  linarith

end C9aShannon
