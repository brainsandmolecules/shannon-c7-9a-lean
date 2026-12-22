module

public import C9a.BilateralMain
public import C9a.AggregateProof

@[expose] public section

namespace C9aShannon.Proof

open C9aShannon C9aShannon.JointEmbed C9aShannon.Blocks C9aShannon.Agg

/-!
# Top-Level Assembly for Constant 9a v2 (`C9a/Proof.lean`)

Instantiates `CertifiedBilateralSystem` with all kernel-verified components from Layers 1–3
(`JointEmbed`, `GrammarProof`, `BlocksProof`, `AggregateProof`, `BilateralBalance`) and invokes
`BilateralMain.certifiedBilateral_exists_indepSet` and
`BilateralMain.certifiedBilateral_lt_shannonCapacity` to prove
`Θ(C_7) > 3258852557788651 / 10^15 = 3.258852557788651` unconditionally!
-/

noncomputable def c9aSystem : CertifiedBilateralSystem where
  t := recordBound
  ht := recordBound_ge_one

  HasRole := c9aHasRole
  defaultWord := c9aDefaultWord

  isSupPol := c9aIsSupPol
  supPolWidth := c9aSupPolWidth
  supProb := c9aSupProb
  supProb_nonneg := c9aSupProb_nonneg
  supProb_support := c9aSupProb_support
  supProb_sum := c9aSupProb_sum

  ModeClass := C9aModeClass
  modeClassFintype := inferInstance
  modeClassDecEq := inferInstance
  modeSlot := c9aModeSlot
  modePartner := c9aModePartner
  modePartner_isSup := c9aModePartner_isSup
  modeWidth := c9aModeWidth
  modeProb := c9aModeProb
  modeProb_nonneg := c9aModeProb_nonneg
  modeProb_support := c9aModeProb_support
  modeProb_le := c9aModeProb_le

  ReqInstr := C9aReqInstr
  reqInstrFintype := fun _ => inferInstance
  reqInstrDecEq := fun _ => inferInstance
  reqProb := c9aReqProb
  reqProb_nonneg := c9aReqProb_nonneg
  reqProb_sum := c9aReqProb_sum
  reqParPools := c9aReqParPools
  reqParPools_len := c9aReqParPools_len

  jointWords := c9aJointWords
  jointKind := fun side slot {_ _} => c9aJointKind side slot
  jointParRoles := fun side slot {_ _} => c9aJointParRoles side slot
  jointWords_sep := c9aJointWords_sep
  jointWords_parRole := c9aJointWords_parRole
  jointWords_parNone := c9aJointWords_parNone
  jointWords_side := c9aJointWords_side
  jointClassWt := c9aJointClassWt recordBound
  jointClassWt_eq := fun side slot g inst c parRoles =>
    c9aJointClassWt_eq recordBound recordBound_pos side slot g inst c parRoles

  LeftRow := C9aLeftRow
  leftRowFintype := fun _ => inferInstance
  leftRowDecEq := fun _ => inferInstance
  leftModeCond := fun {_} => c9aLeftModeCond
  leftSupMarks := fun {_} => c9aLeftSupMarks
  leftSupMarks_len := fun {_} => c9aLeftSupMarks_len
  leftSupMarks_nodup_slot := fun {_} => c9aLeftSupMarks_nodup_slot
  leftSupMarks_pol := fun {_} r tag htag => by
    have h := c9aLeftSupMarks_pol r tag htag
    cases hsrc : tag.2.1 with
    | inl g => simpa [hsrc] using h
    | inr c => simpa [hsrc] using h
  leftModeCond_shape := fun {_} r => by
    have h := c9aLeftModeCond_shape r
    cases hmc : c9aLeftModeCond r with
    | always => simpa [hmc] using h
    | off c => simpa [hmc] using h
    | on c => simpa [hmc] using h
  leftReqCalls := fun {_} => c9aLeftReqCalls
  leftReqCalls_len := fun {_} => c9aLeftReqCalls_len
  leftReqCalls_pol := fun {_} => c9aLeftReqCalls_pol
  leftReqCalls_nodup_slot := fun {_} => c9aLeftReqCalls_nodup_slot
  leftRemCode := fun {i} r => leftRowRemCode i r
  leftRemCode_valid := fun {i} r => (leftRowRemCode_props i r).1
  leftRemCode_side := fun {i} r => (leftRowRemCode_props i r).2.1

  RightRow := C9aRightRow
  rightRowFintype := fun _ => inferInstance
  rightRowDecEq := fun _ => inferInstance
  rightReqCalls := fun {_} => c9aRightReqCalls
  rightReqCalls_len := fun {_} => c9aRightReqCalls_len
  rightReqCalls_pol := fun {_} => c9aRightReqCalls_pol
  rightReqCalls_nodup_slot := fun {_} => c9aRightReqCalls_nodup_slot
  rightRemCode := fun {j} r => rightRowRemCode j r
  rightRemCode_valid := fun {j} r => (rightRowRemCode_props j r).1
  rightRemCode_side := fun {j} r => (rightRowRemCode_props j r).2.1

  left_pieces_disjoint := fun {_} => c9a_left_pieces_disjoint
  right_pieces_disjoint := fun {_} => c9a_right_pieces_disjoint
  left_comparison := fun {_ _} => c9a_left_comparison
  right_comparison := fun {_ _} => c9a_right_comparison

  x := c9aX
  hx_pos := c9aX_pos
  activeSigs := c9aActiveSigs
  hactive_nonempty := c9aActiveSigs_nonempty
  C_sig := c9aC_sig
  hC_pos := c9aC_pos
  hC_zero := c9aC_zero
  G6 := (C9a.Bilateral.G6 : ℝ)
  hG6_pos := Nat.cast_pos.mpr (by unfold C9a.Bilateral.G6; decide)

  Alt := C9aAlt
  altFintype := fun _ => inferInstance
  altDecEq := fun _ => inferInstance
  altBp := fun {_} => c9aAltBp
  altMC := fun {_} => c9aAltMC
  altS := fun {_} => c9aAltS
  altT := fun {_} => c9aAltT
  altT' := fun {_} => c9aAltT'
  altCompat := fun {_} => c9aAltCompat
  altReqL := fun {_} => C9aAlt.reqL
  altReqR := fun {_} => C9aAlt.reqR
  alt_ext := fun {_} => c9aAlt_ext

  N_alt := c9aN_alt
  hV_pos := c9aV_pos

  Z := C9a.Bilateral.certTotal
  hZ_pos := c9aZ_pos
  B := c9aB
  hB_pos := c9aB_pos
  hZ_eq := c9a_hZ_eq
  hB_eq := c9a_hB_eq

  hN_le := fun σ _ z => by
    have h := c9a_hN_le σ z
    refine le_trans h (le_of_eq ?_)
    unfold BilateralSystem.altExactWt BilateralSystem.leftTable BilateralSystem.rightTable
    dsimp only
    apply congrArg (· * _)
    apply congrArg (· * _)
    refine congrArg (HMul.hMul _) ?_
    unfold c9aAltSupProb BilateralSystem.altSupProb
    cases c9aAltMC z with
    | always =>
      dsimp only
      congr 1; funext acc p; rcases p with ⟨x, (g | c), r⟩ <;> rfl
    | off c =>
      dsimp only
      rcases sigToList σ with _ | ⟨⟨k0, r0⟩, _ | ⟨_, _⟩⟩ <;>
      rcases c9aAltS z with _ | ⟨⟨g0 | m0, a0⟩, _ | ⟨_, _⟩⟩ <;> rfl
    | on c =>
      dsimp only
      rcases sigToList σ with _ | ⟨⟨k0, r0⟩, _ | ⟨⟨k1, r1⟩, _ | ⟨_, _⟩⟩⟩ <;>
      rcases c9aAltS z with _ | ⟨⟨g0 | m0, a0⟩, _ | ⟨⟨g1 | m1, a1⟩, _ | ⟨_, _⟩⟩⟩ <;> rfl
  hBalance := fun s => by
    rw [c9a_hBalance s]
    refine Finset.sum_congr rfl fun σ _ => congrArg _ (Finset.sum_congr rfl fun z _ => ?_)
    rfl
  ρ := (1 : ℝ) + (10 : ℝ)⁻¹ ^ 12
  hρ_gt := by norm_num
  hGain := fun σ hσ => by
    unfold BilateralSystem.B_pool
    exact c9a_hGain σ hσ

/-- Main theorem for `teorth/optimizationproblems` constant `9a` (`[Kamieth2026-9a-v2]`):
there exists a positive dimension `n` and an independent set `S` in `C_7^{\boxtimes n}`
satisfying `(3258852557788651 / 10^15)^n < |S|`, and consequently
`3.258852557788651 < Θ(C_7)`. -/
theorem c9a_shannon_lower_bound :
    (∃ n : ℕ, 0 < n ∧
      ∃ S : Finset (Fin n → Fin 7),
        IsIndepSet n S ∧
        (3258852557788651 : ℕ) ^ n < S.card * (10 : ℕ) ^ (15 * n)) ∧
    recordBound < shannonCapacityC7 := by
  refine ⟨?_, BilateralMain.certifiedBilateral_lt_shannonCapacity c9aSystem⟩
  rcases BilateralMain.certifiedBilateral_exists_indepSet c9aSystem with ⟨n, hn, S, hS, hineq⟩
  refine ⟨n, hn, S, hS, ?_⟩
  have hreal : ((3258852557788651 : ℕ) ^ n : ℝ) < ((S.card * (10 : ℕ) ^ (15 * n) : ℕ) : ℝ) := by
    have hrb : c9aSystem.t ^ n = ((3258852557788651 : ℝ) ^ n) / ((10 : ℝ) ^ (15 * n)) := by
      change recordBound ^ n = _
      unfold recordBound
      rw [div_pow, ← pow_mul]
    rw [hrb, div_lt_iff₀ (by positivity)] at hineq
    push_cast
    exact hineq
  exact_mod_cast hreal

end C9aShannon.Proof
