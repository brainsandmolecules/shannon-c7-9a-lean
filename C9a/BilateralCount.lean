module

public import C9a.BilateralCopy

@[expose] public section

namespace C9aShannon

/-!
# Single-Copy & Multi-Copy Local Completion Counting (`C9a/BilateralCount.lean`)

Proves:
1. Exact `specCount` decomposition `CopyChoice.specCount_add_par`:
     `specCount cc.word + cc.parSpec = cc.ownAndParSpec + ∑ idx, specCount (supW idx).1`
   and exact parent-demand multiplicity count `CopyChoice.parDemand_card`:
     `|{ps : ParSlot | cc.parEntry k ps = some (a, _)}| = sys.altParDemand cc.z (k, a)`.
2. Exact single-copy expected weight lower bound `singleCopy_expected_weight`:
   summing `singleCopyProb sc * (t⁻¹)^ownAndParSpec * ∏ x_s^(parDemand)` over all matching
   copy choices for a fixed `(σ, supW, z)` equals `sys.altExactWt z` (when `0 < supProbProd`).
3. Exact multi-copy node local-completion expected weight lower bound `node_local_completion_bound`
   using `multinomial_bounds` (`C9a.Combinatorics`) and exact 36-type balance (`hBalance`).
-/

namespace BilateralSystem

variable {sys : BilateralSystem}

/-! ## 1. Exact `specCount` & Parent-Demand Accounting for One Copy -/

lemma supProbProd_pos_imp {σ : Sig18} {S : List (Pol × Role)}
    (hpos : 0 < sys.supProbProd σ S)
    (hlen : (sigToList σ).length = S.length)
    (idx : Fin (sigToList σ).length) :
    0 < sys.supProb (S.get (idx.cast hlen)).1 ((sigToList σ).get idx).1 := by
  have hfold : ∀ (l : List (Typ × (Pol × Role))) (acc : ℝ), 0 ≤ acc →
      0 < l.foldl (fun a p => a * sys.supProb p.2.1 p.1.1) acc →
      ∀ p ∈ l, 0 < sys.supProb p.2.1 p.1.1 := by
    intro l
    induction l with
    | nil => intro _ _ _ _ hp; cases hp
    | cons x xs ih =>
      intro acc hacc hlt p hp
      simp only [List.foldl_cons] at hlt
      have hx_nn : 0 ≤ sys.supProb x.2.1 x.1.1 := sys.supProb_nonneg _ _
      have hacc_x_nn : 0 ≤ acc * sys.supProb x.2.1 x.1.1 := mul_nonneg hacc hx_nn
      cases hp with
      | head =>
        by_contra hle
        have hx0 : sys.supProb x.2.1 x.1.1 = 0 := le_antisymm (not_lt.mp hle) hx_nn
        rw [hx0, mul_zero] at hlt
        have hzero : ∀ (m : List (Typ × (Pol × Role))),
            m.foldl (fun a q => a * sys.supProb q.2.1 q.1.1) 0 = 0 := by
          intro m; induction m with | nil => rfl | cons y ys ihy => simp [ihy]
        rw [hzero] at hlt
        exact lt_irrefl 0 hlt
      | tail _ hmem => exact ih _ hacc_x_nn hlt p hmem
  have hmem : ((sigToList σ).get idx, S.get (idx.cast hlen)) ∈ (sigToList σ).zip S := by
    rw [List.mem_iff_getElem]
    refine ⟨idx.val, by have := idx.isLt; simp [hlen]; omega, ?_⟩
    simp
  exact hfold _ 1 zero_le_one hpos _ hmem

lemma specCount_castWord5 {k₁ k₂ : Pool} (hk : k₁ = k₂) (w : Word5 (poolWidth k₁)) :
    specCount (castWord5 hk w) = specCount w := by
  subst hk; rfl

/-- Exact `parEntry` characterization: `parEntry k ps` is `some` iff `ps` matches a unique
    `(side, reqIdx, parIdx)` whose target pool equals `k`. -/
lemma CopyChoice.parSpec_eq {σ supW} (cc : sys.CopyChoice σ supW) :
    cc.parSpec =
      (∑ idx : Fin (sys.altT cc.z).length,
        ∑ e : Fin (sys.reqParPools ((sys.altT cc.z).get idx).1 (sys.altReqL cc.z idx).1).length,
          specCount ((cc.jwL idx).par e)) +
      (∑ idx : Fin (sys.altT' cc.z).length,
        ∑ e : Fin (sys.reqParPools ((sys.altT' cc.z).get idx).1 (sys.altReqR cc.z idx).1).length,
          specCount ((cc.jwR idx).par e)) := by
  unfold parSpec
  -- Expand `ParSlot = Bool × Slot × Pol × Fin 3` into tiny nested sums (max size 192).
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
  rw [Finset.sum_add_distrib, add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · -- Left side (`side = false`)
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Pool))]
    let slotL : Fin (sys.altT cc.z).length → Slot :=
      fun idx => ((sys.leftReqCalls cc.rL).get (idx.cast cc.len_reqL.symm)).1
    have hslotL_inj : Function.Injective slotL := by
      intro i₁ i₂ hEq
      have hnodup := List.nodup_iff_injective_get.mp (sys.leftReqCalls_nodup_slot cc.rL)
      have hfin := hnodup (by simpa [slotL] using hEq :
        ((sys.leftReqCalls cc.rL).map Prod.fst).get (i₁.cast (by simp [cc.len_reqL])) =
        ((sys.leftReqCalls cc.rL).map Prod.fst).get (i₂.cast (by simp [cc.len_reqL])))
      exact Fin.ext (by simpa using congrArg Fin.val hfin)
    -- Only slots in `Finset.univ.image slotL` contribute:
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image slotL))]
    · rw [Finset.sum_image (fun x _ y _ h => hslotL_inj h)]
      refine Finset.sum_congr rfl fun idx _ => ?_
      let g0 := ((sys.altT cc.z).get idx).1
      rw [Finset.sum_eq_single g0]
      · -- For `(slotL idx, g0)`, sum over `e : Fin 3` then `k : Pool`:
        let pools := sys.reqParPools g0 (sys.altReqL cc.z idx).1
        have hlen3 : pools.length ≤ 3 := sys.reqParPools_len g0 _
        let embE : Fin pools.length → Fin 3 := fun e => ⟨e.val, lt_of_lt_of_le e.isLt hlen3⟩
        have hembE_inj : Function.Injective embE := fun a b h => Fin.ext (congrArg (fun u : Fin 3 => u.val) h)
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image embE))]
        · rw [Finset.sum_image (fun x _ y _ h => hembE_inj h)]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_eq_single (pools.get e)]
          · dsimp only [slotL, g0, embE, pools]
            rw [cc.parEntry_left_eq idx e]
          · intro k _ hk_ne
            have hnone : cc.parEntry k (false, slotL idx, g0, embE e) = none := by
              dsimp only [CopyChoice.parEntry]
              split
              · next hex =>
                have hch : Classical.choose hex = idx := hslotL_inj (Classical.choose_spec hex).1
                split
                · next hlt =>
                  split
                  · next hk =>
                    exfalso; apply hk_ne
                    have aux_k : ∀ (i : Fin (sys.altT cc.z).length) (hi : i = idx)
                        (h : e.val < (sys.reqParPools ((sys.altT cc.z).get i).1 (sys.altReqL cc.z i).1).length),
                        (sys.reqParPools ((sys.altT cc.z).get i).1 (sys.altReqL cc.z i).1).get ⟨e.val, h⟩ = pools.get e := by
                      rintro i rfl h; rfl
                    exact hk.symm.trans (aux_k _ hch hlt)
                  · rfl
                · rfl
              · rfl
            rw [hnone]
          · intro hni; exact absurd (Finset.mem_univ _) hni
        · intro e3 _ hnotmem
          apply Finset.sum_eq_zero; intro k _
          have hnone : cc.parEntry k (false, slotL idx, g0, e3) = none := by
            dsimp only [CopyChoice.parEntry]
            split
            · next hex =>
              have hch : Classical.choose hex = idx := hslotL_inj (Classical.choose_spec hex).1
              split
              · next hlt =>
                exfalso; apply hnotmem
                have hlt' : e3.val < pools.length := by
                  have aux_l : ∀ (i : Fin (sys.altT cc.z).length) (hi : i = idx),
                      (sys.reqParPools ((sys.altT cc.z).get i).1 (sys.altReqL cc.z i).1).length = pools.length := by
                    rintro i rfl; rfl
                  rwa [aux_l _ hch] at hlt
                exact Finset.mem_image.mpr ⟨⟨e3.val, hlt'⟩, Finset.mem_univ _, Fin.ext rfl⟩
              · rfl
            · rfl
          rw [hnone]
      · intro g _ hg_ne
        apply Finset.sum_eq_zero; intro e3 _
        apply Finset.sum_eq_zero; intro k _
        have hnone : cc.parEntry k (false, slotL idx, g, e3) = none := by
          dsimp only [CopyChoice.parEntry]
          split
          · next hex =>
            exfalso; apply hg_ne
            have hspec := Classical.choose_spec hex
            have hch : Classical.choose hex = idx := hslotL_inj hspec.1
            rw [← hspec.2, hch]
          · rfl
        rw [hnone]
      · intro hni; exact absurd (Finset.mem_univ _) hni
    · intro sl _ hnotmem
      apply Finset.sum_eq_zero; intro g _
      apply Finset.sum_eq_zero; intro e3 _
      apply Finset.sum_eq_zero; intro k _
      have hnone : cc.parEntry k (false, sl, g, e3) = none := by
        dsimp only [CopyChoice.parEntry]
        split
        · next hex =>
          exfalso; apply hnotmem
          exact Finset.mem_image.mpr ⟨Classical.choose hex, Finset.mem_univ _, (Classical.choose_spec hex).1⟩
        · rfl
      rw [hnone]
  · -- Right side (`side = true`)
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Pool))]
    let slotR : Fin (sys.altT' cc.z).length → Slot :=
      fun idx => ((sys.rightReqCalls cc.rR).get (idx.cast cc.len_reqR.symm)).1
    have hslotR_inj : Function.Injective slotR := by
      intro i₁ i₂ hEq
      have hnodup := List.nodup_iff_injective_get.mp (sys.rightReqCalls_nodup_slot cc.rR)
      have hfin := hnodup (by simpa [slotR] using hEq :
        ((sys.rightReqCalls cc.rR).map Prod.fst).get (i₁.cast (by simp [cc.len_reqR])) =
        ((sys.rightReqCalls cc.rR).map Prod.fst).get (i₂.cast (by simp [cc.len_reqR])))
      exact Fin.ext (by simpa using congrArg Fin.val hfin)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image slotR))]
    · rw [Finset.sum_image (fun x _ y _ h => hslotR_inj h)]
      refine Finset.sum_congr rfl fun idx _ => ?_
      let g0 := ((sys.altT' cc.z).get idx).1
      rw [Finset.sum_eq_single g0]
      · let pools := sys.reqParPools g0 (sys.altReqR cc.z idx).1
        have hlen3 : pools.length ≤ 3 := sys.reqParPools_len g0 _
        let embE : Fin pools.length → Fin 3 := fun e => ⟨e.val, lt_of_lt_of_le e.isLt hlen3⟩
        have hembE_inj : Function.Injective embE := fun a b h => Fin.ext (congrArg (fun u : Fin 3 => u.val) h)
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image embE))]
        · rw [Finset.sum_image (fun x _ y _ h => hembE_inj h)]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_eq_single (pools.get e)]
          · dsimp only [slotR, g0, embE, pools]
            rw [cc.parEntry_right_eq idx e]
          · intro k _ hk_ne
            have hnone : cc.parEntry k (true, slotR idx, g0, embE e) = none := by
              dsimp only [CopyChoice.parEntry]
              split
              · next hex =>
                have hch : Classical.choose hex = idx := hslotR_inj (Classical.choose_spec hex).1
                split
                · next hlt =>
                  split
                  · next hk =>
                    exfalso; apply hk_ne
                    have aux_k : ∀ (i : Fin (sys.altT' cc.z).length) (hi : i = idx)
                        (h : e.val < (sys.reqParPools ((sys.altT' cc.z).get i).1 (sys.altReqR cc.z i).1).length),
                        (sys.reqParPools ((sys.altT' cc.z).get i).1 (sys.altReqR cc.z i).1).get ⟨e.val, h⟩ = pools.get e := by
                      rintro i rfl h; rfl
                    exact hk.symm.trans (aux_k _ hch hlt)
                  · rfl
                · rfl
              · rfl
            rw [hnone]
          · intro hni; exact absurd (Finset.mem_univ _) hni
        · intro e3 _ hnotmem
          apply Finset.sum_eq_zero; intro k _
          have hnone : cc.parEntry k (true, slotR idx, g0, e3) = none := by
            dsimp only [CopyChoice.parEntry]
            split
            · next hex =>
              have hch : Classical.choose hex = idx := hslotR_inj (Classical.choose_spec hex).1
              split
              · next hlt =>
                exfalso; apply hnotmem
                have hlt' : e3.val < pools.length := by
                  have aux_l : ∀ (i : Fin (sys.altT' cc.z).length) (hi : i = idx),
                      (sys.reqParPools ((sys.altT' cc.z).get i).1 (sys.altReqR cc.z i).1).length = pools.length := by
                    rintro i rfl; rfl
                  rwa [aux_l _ hch] at hlt
                exact Finset.mem_image.mpr ⟨⟨e3.val, hlt'⟩, Finset.mem_univ _, Fin.ext rfl⟩
              · rfl
            · rfl
          rw [hnone]
      · intro g _ hg_ne
        apply Finset.sum_eq_zero; intro e3 _
        apply Finset.sum_eq_zero; intro k _
        have hnone : cc.parEntry k (true, slotR idx, g, e3) = none := by
          dsimp only [CopyChoice.parEntry]
          split
          · next hex =>
            exfalso; apply hg_ne
            have hspec := Classical.choose_spec hex
            have hch : Classical.choose hex = idx := hslotR_inj hspec.1
            rw [← hspec.2, hch]
          · rfl
        rw [hnone]
      · intro hni; exact absurd (Finset.mem_univ _) hni
    · intro sl _ hnotmem
      apply Finset.sum_eq_zero; intro g _
      apply Finset.sum_eq_zero; intro e3 _
      apply Finset.sum_eq_zero; intro k _
      have hnone : cc.parEntry k (true, sl, g, e3) = none := by
        dsimp only [CopyChoice.parEntry]
        split
        · next hex =>
          exfalso; apply hnotmem
          exact Finset.mem_image.mpr ⟨Classical.choose hex, Finset.mem_univ _, (Classical.choose_spec hex).1⟩
        · rfl
      rw [hnone]

/-- Master Copy `specCount` Conservation Identity:
    `specCount cc.word + cc.parSpec = cc.ownAndParSpec + ∑ idx, specCount (supW idx).1`. -/
theorem CopyChoice.specCount_add_par {σ supW} (cc : sys.CopyChoice σ supW) :
    specCount cc.word + cc.parSpec =
      cc.ownAndParSpec + ∑ idx : Fin (sigToList σ).length, specCount (supW idx).1 := by
  unfold CopyChoice.word
  rw [specCount_mergePW cc.left_right_disjoint]
  unfold CopyChoice.leftWord CopyChoice.rightWord
  rw [specCount_mergePWList cc.left_pieces_pw, specCount_mergePWList cc.right_pieces_pw]
  simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append,
    List.map_ofFn, Function.comp_def, List.sum_ofFn, specCount_embedSlotPrefix]
  rw [cc.parSpec_eq]
  unfold CopyChoice.ownAndParSpec jointSpecCount
  simp only [Finset.sum_add_distrib]
  have hsup_sum : (∑ idx : Fin (sys.leftSupMarks cc.rL).length,
      specCount (supW (idx.cast cc.len_sup)).1) =
      ∑ idx : Fin (sigToList σ).length, specCount (supW idx).1 := by
    exact Fintype.sum_equiv (finCongr cc.len_sup) _ _ fun _ => rfl
  rw [hsup_sum]
  omega

/-- Exact count of reserved parent slots consumed by copy `cc` of type `s = (k, a)`
    equals `sys.altParDemand cc.z (k, a)`! -/
theorem CopyChoice.parDemand_card {σ supW} (cc : sys.CopyChoice σ supW) (k : Pool) (a : Role) :
    (Finset.univ.filter fun ps : ParSlot =>
      (cc.parEntry k ps).map Prod.fst = some a).card = sys.altParDemand cc.z (k, a) := by
  rw [Finset.card_filter]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
  rw [add_comm]
  unfold altParDemand
  refine congrArg₂ (· + ·) ?_ ?_
  · -- Left side (`side = false`)
    let slotL : Fin (sys.altT cc.z).length → Slot :=
      fun idx => ((sys.leftReqCalls cc.rL).get (idx.cast cc.len_reqL.symm)).1
    have hslotL_inj : Function.Injective slotL := by
      intro i₁ i₂ hEq
      have hnodup := List.nodup_iff_injective_get.mp (sys.leftReqCalls_nodup_slot cc.rL)
      have hfin := hnodup (by simpa [slotL] using hEq :
        ((sys.leftReqCalls cc.rL).map Prod.fst).get (i₁.cast (by simp [cc.len_reqL])) =
        ((sys.leftReqCalls cc.rL).map Prod.fst).get (i₂.cast (by simp [cc.len_reqL])))
      exact Fin.ext (by simpa using congrArg Fin.val hfin)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image slotL))]
    · rw [Finset.sum_image (fun x _ y _ h => hslotL_inj h)]
      refine Finset.sum_congr rfl fun idx _ => ?_
      let g0 := ((sys.altT cc.z).get idx).1
      rw [Finset.sum_eq_single g0]
      · let pools := sys.reqParPools g0 (sys.altReqL cc.z idx).1
        have hlen3 : pools.length ≤ 3 := sys.reqParPools_len g0 _
        let embE : Fin pools.length → Fin 3 := fun e => ⟨e.val, lt_of_lt_of_le e.isLt hlen3⟩
        have hembE_inj : Function.Injective embE := fun x y h => Fin.ext (congrArg (fun u : Fin 3 => u.val) h)
        rw [Finset.card_filter, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image embE))]
        · rw [Finset.sum_image (fun x _ y _ h => hembE_inj h)]
          refine Finset.sum_congr rfl fun e _ => ?_
          have hiff : (cc.parEntry k (false, slotL idx, g0, embE e)).map Prod.fst = some a ↔
              (pools.get e, (sys.altReqL cc.z idx).2 e) = (k, a) := by
            constructor
            · intro h
              dsimp only [CopyChoice.parEntry] at h
              split at h
              · next hex =>
                have hch : Classical.choose hex = idx := hslotL_inj (Classical.choose_spec hex).1
                split at h
                · next hlt =>
                  split at h
                  · next hk =>
                    simp only [Option.map_some, Option.some.injEq] at h
                    have aux : ∀ (i : Fin (sys.altT cc.z).length) (hi : i = idx)
                        (h' : e.val < (sys.reqParPools ((sys.altT cc.z).get i).1 (sys.altReqL cc.z i).1).length),
                        (sys.reqParPools ((sys.altT cc.z).get i).1 (sys.altReqL cc.z i).1).get ⟨e.val, h'⟩ = k →
                        (sys.altReqL cc.z i).2 ⟨e.val, h'⟩ = a →
                        (pools.get e, (sys.altReqL cc.z idx).2 e) = (k, a) := by
                      rintro i rfl h' hk' ha'; exact Prod.ext hk' ha'
                    exact aux _ hch hlt hk h
                  · simp at h
                · simp at h
              · simp at h
            · intro hka
              have hk : pools.get e = k := congrArg Prod.fst hka
              have ha : (sys.altReqL cc.z idx).2 e = a := congrArg Prod.snd hka
              have hpe := cc.parEntry_left_eq idx e
              have aux : ∀ (k₁ k₂ : Pool) (hk' : k₁ = k₂) (ps : ParSlot) (r : Role) (w : Word5 (poolWidth k₁)),
                  cc.parEntry k₁ ps = some (r, w) → (cc.parEntry k₂ ps).map Prod.fst = some r := by
                rintro k₁ _ rfl ps r w h'; rw [h']; rfl
              rw [← ha]
              exact aux _ _ hk _ _ _ hpe
          by_cases h : (pools.get e, (sys.altReqL cc.z idx).2 e) = (k, a)
          · have h1 := hiff.mpr h; split_ifs; rfl
          · have h1 : ¬ ((cc.parEntry k (false, slotL idx, g0, embE e)).map Prod.fst = some a) :=
              fun hc => h (hiff.mp hc)
            split_ifs; rfl
        · intro e3 _ hnotmem
          have hnone : cc.parEntry k (false, slotL idx, g0, e3) = none := by
            dsimp only [CopyChoice.parEntry]
            split
            · next hex =>
              have hch : Classical.choose hex = idx := hslotL_inj (Classical.choose_spec hex).1
              split
              · next hlt =>
                exfalso; apply hnotmem
                have hlt' : e3.val < pools.length := by
                  have aux_l : ∀ (i : Fin (sys.altT cc.z).length) (hi : i = idx),
                      (sys.reqParPools ((sys.altT cc.z).get i).1 (sys.altReqL cc.z i).1).length = pools.length := by
                    rintro i rfl; rfl
                  rwa [aux_l _ hch] at hlt
                exact Finset.mem_image.mpr ⟨⟨e3.val, hlt'⟩, Finset.mem_univ _, Fin.ext rfl⟩
              · rfl
            · rfl
          rw [hnone]; simp
      · intro g _ hg_ne
        apply Finset.sum_eq_zero; intro e3 _
        have hnone : cc.parEntry k (false, slotL idx, g, e3) = none := by
          dsimp only [CopyChoice.parEntry]
          split
          · next hex =>
            exfalso; apply hg_ne
            have hspec := Classical.choose_spec hex
            have hch : Classical.choose hex = idx := hslotL_inj hspec.1
            rw [← hspec.2, hch]
          · rfl
        rw [hnone]; simp
      · intro hni; exact absurd (Finset.mem_univ _) hni
    · intro sl _ hnotmem
      apply Finset.sum_eq_zero; intro g _
      apply Finset.sum_eq_zero; intro e3 _
      have hnone : cc.parEntry k (false, sl, g, e3) = none := by
        dsimp only [CopyChoice.parEntry]
        split
        · next hex =>
          exfalso; apply hnotmem
          exact Finset.mem_image.mpr ⟨Classical.choose hex, Finset.mem_univ _, (Classical.choose_spec hex).1⟩
        · rfl
      rw [hnone]; simp
  · -- Right side (`side = true`)
    let slotR : Fin (sys.altT' cc.z).length → Slot :=
      fun idx => ((sys.rightReqCalls cc.rR).get (idx.cast cc.len_reqR.symm)).1
    have hslotR_inj : Function.Injective slotR := by
      intro i₁ i₂ hEq
      have hnodup := List.nodup_iff_injective_get.mp (sys.rightReqCalls_nodup_slot cc.rR)
      have hfin := hnodup (by simpa [slotR] using hEq :
        ((sys.rightReqCalls cc.rR).map Prod.fst).get (i₁.cast (by simp [cc.len_reqR])) =
        ((sys.rightReqCalls cc.rR).map Prod.fst).get (i₂.cast (by simp [cc.len_reqR])))
      exact Fin.ext (by simpa using congrArg Fin.val hfin)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image slotR))]
    · rw [Finset.sum_image (fun x _ y _ h => hslotR_inj h)]
      refine Finset.sum_congr rfl fun idx _ => ?_
      let g0 := ((sys.altT' cc.z).get idx).1
      rw [Finset.sum_eq_single g0]
      · let pools := sys.reqParPools g0 (sys.altReqR cc.z idx).1
        have hlen3 : pools.length ≤ 3 := sys.reqParPools_len g0 _
        let embE : Fin pools.length → Fin 3 := fun e => ⟨e.val, lt_of_lt_of_le e.isLt hlen3⟩
        have hembE_inj : Function.Injective embE := fun x y h => Fin.ext (congrArg (fun u : Fin 3 => u.val) h)
        rw [Finset.card_filter, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image embE))]
        · rw [Finset.sum_image (fun x _ y _ h => hembE_inj h)]
          refine Finset.sum_congr rfl fun e _ => ?_
          have hiff : (cc.parEntry k (true, slotR idx, g0, embE e)).map Prod.fst = some a ↔
              (pools.get e, (sys.altReqR cc.z idx).2 e) = (k, a) := by
            constructor
            · intro h
              dsimp only [CopyChoice.parEntry] at h
              split at h
              · next hex =>
                have hch : Classical.choose hex = idx := hslotR_inj (Classical.choose_spec hex).1
                split at h
                · next hlt =>
                  split at h
                  · next hk =>
                    simp only [Option.map_some, Option.some.injEq] at h
                    have aux : ∀ (i : Fin (sys.altT' cc.z).length) (hi : i = idx)
                        (h' : e.val < (sys.reqParPools ((sys.altT' cc.z).get i).1 (sys.altReqR cc.z i).1).length),
                        (sys.reqParPools ((sys.altT' cc.z).get i).1 (sys.altReqR cc.z i).1).get ⟨e.val, h'⟩ = k →
                        (sys.altReqR cc.z i).2 ⟨e.val, h'⟩ = a →
                        (pools.get e, (sys.altReqR cc.z idx).2 e) = (k, a) := by
                      rintro i rfl h' hk' ha'; exact Prod.ext hk' ha'
                    exact aux _ hch hlt hk h
                  · simp at h
                · simp at h
              · simp at h
            · intro hka
              have hk : pools.get e = k := congrArg Prod.fst hka
              have ha : (sys.altReqR cc.z idx).2 e = a := congrArg Prod.snd hka
              have hpe := cc.parEntry_right_eq idx e
              have aux : ∀ (k₁ k₂ : Pool) (hk' : k₁ = k₂) (ps : ParSlot) (r : Role) (w : Word5 (poolWidth k₁)),
                  cc.parEntry k₁ ps = some (r, w) → (cc.parEntry k₂ ps).map Prod.fst = some r := by
                rintro k₁ _ rfl ps r w h'; rw [h']; rfl
              rw [← ha]
              exact aux _ _ hk _ _ _ hpe
          by_cases h : (pools.get e, (sys.altReqR cc.z idx).2 e) = (k, a)
          · have h1 := hiff.mpr h; split_ifs; rfl
          · have h1 : ¬ ((cc.parEntry k (true, slotR idx, g0, embE e)).map Prod.fst = some a) :=
              fun hc => h (hiff.mp hc)
            split_ifs; rfl
        · intro e3 _ hnotmem
          have hnone : cc.parEntry k (true, slotR idx, g0, e3) = none := by
            dsimp only [CopyChoice.parEntry]
            split
            · next hex =>
              have hch : Classical.choose hex = idx := hslotR_inj (Classical.choose_spec hex).1
              split
              · next hlt =>
                exfalso; apply hnotmem
                have hlt' : e3.val < pools.length := by
                  have aux_l : ∀ (i : Fin (sys.altT' cc.z).length) (hi : i = idx),
                      (sys.reqParPools ((sys.altT' cc.z).get i).1 (sys.altReqR cc.z i).1).length = pools.length := by
                    rintro i rfl; rfl
                  rwa [aux_l _ hch] at hlt
                exact Finset.mem_image.mpr ⟨⟨e3.val, hlt'⟩, Finset.mem_univ _, Fin.ext rfl⟩
              · rfl
            · rfl
          rw [hnone]; simp
      · intro g _ hg_ne
        apply Finset.sum_eq_zero; intro e3 _
        have hnone : cc.parEntry k (true, slotR idx, g, e3) = none := by
          dsimp only [CopyChoice.parEntry]
          split
          · next hex =>
            exfalso; apply hg_ne
            have hspec := Classical.choose_spec hex
            have hch : Classical.choose hex = idx := hslotR_inj hspec.1
            rw [← hspec.2, hch]
          · rfl
        rw [hnone]; simp
      · intro hni; exact absurd (Finset.mem_univ _) hni
    · intro sl _ hnotmem
      apply Finset.sum_eq_zero; intro g _
      apply Finset.sum_eq_zero; intro e3 _
      have hnone : cc.parEntry k (true, sl, g, e3) = none := by
        dsimp only [CopyChoice.parEntry]
        split
        · next hex =>
          exfalso; apply hnotmem
          exact Finset.mem_image.mpr ⟨Classical.choose hex, Finset.mem_univ _, (Classical.choose_spec hex).1⟩
        · rfl
      rw [hnone]; simp

/-- Every parent word emitted by `cc.parEntry k ps` satisfies `sys.HasRole k a w`! -/
lemma CopyChoice.parEntry_hasRole {σ supW} (cc : sys.CopyChoice σ supW)
    {k : Pool} {ps : ParSlot} {a : Role} {w : Word5 (poolWidth k)}
    (h : cc.parEntry k ps = some (a, w)) :
    sys.HasRole k a w := by
  classical
  rcases ps with ⟨side, sl, g, eFin3⟩
  cases side with
  | false =>
    dsimp [CopyChoice.parEntry] at h
    split at h
    · next hex =>
      split at h
      · next hlt =>
        split at h
        · next hk =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨ha, hw⟩
          subst ha; subst hw
          have hmem := (cc.hjwL (Classical.choose hex)).1
          have hpr := (cc.hjwL (Classical.choose hex)).2.2
          have hrole := sys.jointWords_parRole false _ _ _ _ hmem ⟨eFin3.val, hlt⟩
          rw [hpr] at hrole
          have aux : ∀ (k₁ k₂ : Pool) (hk' : k₁ = k₂) (r : Role) (u : Word5 (poolWidth k₁)),
              sys.HasRole k₁ r u → sys.HasRole k₂ r (castWord5 hk' u) := by
            rintro k₁ _ rfl r u hr; exact hr
          exact aux _ _ hk _ _ hrole
        · simp at h
      · simp at h
    · simp at h
  | true =>
    dsimp [CopyChoice.parEntry] at h
    split at h
    · next hex =>
      split at h
      · next hlt =>
        split at h
        · next hk =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨ha, hw⟩
          subst ha; subst hw
          have hmem := (cc.hjwR (Classical.choose hex)).1
          have hpr := (cc.hjwR (Classical.choose hex)).2.2
          have hrole := sys.jointWords_parRole true _ _ _ _ hmem ⟨eFin3.val, hlt⟩
          rw [hpr] at hrole
          have aux : ∀ (k₁ k₂ : Pool) (hk' : k₁ = k₂) (r : Role) (u : Word5 (poolWidth k₁)),
              sys.HasRole k₁ r u → sys.HasRole k₂ r (castWord5 hk' u) := by
            rintro k₁ _ rfl r u hr; exact hr
          exact aux _ _ hk _ _ hrole
        · simp at h
      · simp at h
    · simp at h

/-! ## 2. Exact Single-Copy Expected Weight (`singleCopy_expected_weight`) -/

/-- Exact Fintype of copy choices for a fixed `(σ, supW, z)` (given `0 < supProbProd σ (altS z)`). -/
abbrev CopyChoiceZ (sys : BilateralSystem) (σ : Sig18) (supW : sys.SupWords σ) (z : sys.Alt σ) :=
  {cc : sys.CopyChoice σ supW // cc.z = z}

lemma leftTable_reqCalls_len {bp S T} {r : sys.LeftRow (leftBlock bp)}
    (hr : r ∈ sys.leftTable bp S T) :
    (sys.leftReqCalls r).length = T.length := by
  have h2 := congrArg List.length (Finset.mem_filter.mp hr).2.2
  simp only [List.length_map] at h2
  exact h2

lemma rightTable_reqCalls_len {bp T'} {r : sys.RightRow (rightBlock bp)}
    (hr : r ∈ sys.rightTable bp T') :
    (sys.rightReqCalls r).length = T'.length := by
  have h2 := congrArg List.length (Finset.mem_filter.mp hr).2
  simp only [List.length_map] at h2
  exact h2

/-- Constructive tuple type isomorphic to `CopyChoiceZ` when `0 < supProbProd`. -/
abbrev CopyTuple (sys : BilateralSystem) (σ : Sig18) (z : sys.Alt σ) :=
  Σ (rL : {r : sys.LeftRow (leftBlock (sys.altBp z)) //
      r ∈ sys.leftTable (sys.altBp z) (sys.altS z) (sys.altT z)}),
  Σ (rR : {r : sys.RightRow (rightBlock (sys.altBp z)) //
      r ∈ sys.rightTable (sys.altBp z) (sys.altT' z)}),
  {w // w ∈ sys.leftRemCode rL.1} ×
  {w // w ∈ sys.rightRemCode rR.1} ×
  (∀ idx : Fin (sys.altT z).length,
    let slot := ((sys.leftReqCalls rL.1).get (idx.cast (sys.leftTable_reqCalls_len rL.2).symm)).1
    {w // w ∈ (sys.jointWords false slot ((sys.altT z).get idx).1 (sys.altReqL z idx).1).filter
      (fun w => sys.jointKind false slot w = ((sys.altT z).get idx).2 ∧
                sys.jointParRoles false slot w = (sys.altReqL z idx).2)}) ×
  (∀ idx : Fin (sys.altT' z).length,
    let slot := ((sys.rightReqCalls rR.1).get (idx.cast (sys.rightTable_reqCalls_len rR.2).symm)).1
    {w // w ∈ (sys.jointWords true slot ((sys.altT' z).get idx).1 (sys.altReqR z idx).1).filter
      (fun w => sys.jointKind true slot w = ((sys.altT' z).get idx).2 ∧
                sys.jointParRoles true slot w = (sys.altReqR z idx).2)})

/-- Equivalence `CopyChoiceZ ≃ CopyTuple` when `0 < supProbProd`. -/
def copyChoiceZEquiv {σ : Sig18} (supW : sys.SupWords σ) (z : sys.Alt σ)
    (hpos : 0 < sys.supProbProd σ (sys.altS z)) :
    sys.CopyChoiceZ σ supW z ≃ sys.CopyTuple σ z where
  toFun := fun ⟨cc, hz⟩ => by
    cases hz
    refine ⟨⟨cc.rL, cc.hrL⟩, ⟨cc.rR, cc.hrR⟩, ⟨cc.remL, cc.hremL⟩, ⟨cc.remR, cc.hremR⟩,
      fun idx => ⟨cc.jwL idx, ?_⟩, fun idx => ⟨cc.jwR idx, ?_⟩⟩
    · rw [Finset.mem_filter]; exact ⟨(cc.hjwL idx).1, (cc.hjwL idx).2.1, (cc.hjwL idx).2.2⟩
    · rw [Finset.mem_filter]; exact ⟨(cc.hjwR idx).1, (cc.hjwR idx).2.1, (cc.hjwR idx).2.2⟩
  invFun := fun ⟨rL, rR, remL, remR, jwL, jwR⟩ =>
    ⟨{ z := z
       rL := rL.1
       hrL := rL.2
       rR := rR.1
       hrR := rR.2
       remL := remL.1
       hremL := remL.2
       remR := remR.1
       hremR := remR.2
       hsupW := fun idx => by
         have hlenS : (sigToList σ).length = (sys.altS z).length := by
           have hc := congrArg List.length (sys.altCompat z)
           simp only [List.length_map] at hc; exact hc
         have hp := sys.supProbProd_pos_imp hpos hlenS idx
         have hpolEq : ((sys.leftSupMarks rL.1).get (idx.cast (by
             have h2 := congrArg List.length (Finset.mem_filter.mp rL.2).2.1
             simp only [List.length_map] at h2; omega))).2.1 =
             ((sys.altS z).get (idx.cast hlenS)).1 := by
           have hS := (Finset.mem_filter.mp rL.2).2.1
           have h1 : ((sys.leftSupMarks rL.1).map Prod.snd)[idx.val]? = (sys.altS z)[idx.val]? := by rw [hS]
           have h2 := congrArg List.length hS
           simp only [List.length_map] at h2
           have hlt1 : idx.val < (sys.leftSupMarks rL.1).length := by omega
           have hlt2 : idx.val < (sys.altS z).length := by omega
           simp [hlt1, hlt2] at h1
           exact congrArg Prod.fst h1
         rw [hpolEq]
         exact sys.supProb_support _ _ hp
       jwL := fun idx => (jwL idx).1
       hjwL := fun idx => by
         have hm := Finset.mem_filter.mp (jwL idx).2
         exact ⟨hm.1, hm.2.1, hm.2.2⟩
       jwR := fun idx => (jwR idx).1
       hjwR := fun idx => by
         have hm := Finset.mem_filter.mp (jwR idx).2
         exact ⟨hm.1, hm.2.1, hm.2.2⟩ }, rfl⟩
  left_inv := fun ⟨cc, hz⟩ => by
    cases hz
    cases cc
    rfl
  right_inv := fun ⟨rL, rR, remL, remR, jwL, jwR⟩ => rfl

/-- Transport a `ReqInstr` across a policy equality without `▸` issues. -/
def castReqInstr {g₁ g₂ : Pol} (h : g₁ = g₂) (v : sys.ReqInstr g₂) : sys.ReqInstr g₁ := by
  subst h; exact v

lemma castReqInstr_heq {g₁ g₂ : Pol} (h : g₁ = g₂) (v : sys.ReqInstr g₂) :
    HEq (sys.castReqInstr h v) v := by
  subst h; rfl

lemma reqProb_castReqInstr {g₁ g₂ : Pol} (h : g₁ = g₂) (v : sys.ReqInstr g₂) :
    sys.reqProb g₁ (sys.castReqInstr h v) = sys.reqProb g₂ v := by
  subst h; rfl

open scoped Classical in
/-- Exact schedule probability that a single-copy schedule `sc` matches fixed `(σ, z, rL, rR)`. -/
lemma sum_singleCopyProb_matching {σ : Sig18} {supW : sys.SupWords σ} (cc : sys.CopyChoice σ supW) :
    (∑ sc : sys.SingleCopySched, if cc.matchesSched sc then sys.singleCopyProb sc else 0) =
    sys.supProbProd σ (sys.altS cc.z) *
    (∏ idx : Fin (sys.altT cc.z).length, sys.reqProb ((sys.altT cc.z).get idx).1 (sys.altReqL cc.z idx).1) *
    (∏ idx : Fin (sys.altT' cc.z).length, sys.reqProb ((sys.altT' cc.z).get idx).1 (sys.altReqR cc.z idx).1) := by
  -- Split `SingleCopySched` into independent `sup` and `req` functions via `singleCopySchedEquiv`!
  rw [← Equiv.sum_comp sys.singleCopySchedEquiv.symm, Fintype.sum_prod_type]
  -- Define the constrained supply subset `Usup ⊆ Slot × sys.SupPol` and target pools:
  let supAddr (idx : Fin (sys.leftSupMarks cc.rL).length) : Slot × sys.SupPol :=
    let tag := (sys.leftSupMarks cc.rL).get idx
    (tag.1, ⟨tag.2.1, (sys.leftSupMarks_pol cc.rL tag (List.get_mem _ idx)).1⟩)
  have hsupAddr_inj : Function.Injective supAddr := by
    intro i₁ i₂ hEq
    have hslot : ((sys.leftSupMarks cc.rL).get i₁).1 = ((sys.leftSupMarks cc.rL).get i₂).1 := by
      have h1 := congrArg Prod.fst hEq
      exact h1
    have hnodup := List.nodup_iff_injective_get.mp (sys.leftSupMarks_nodup_slot cc.rL)
    have hfin := hnodup (by simpa using hslot :
      ((sys.leftSupMarks cc.rL).map Prod.fst).get (i₁.cast (by simp)) =
      ((sys.leftSupMarks cc.rL).map Prod.fst).get (i₂.cast (by simp)))
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  let Usup : Finset (Slot × sys.SupPol) := Finset.univ.image supAddr
  let targetSup : ∀ a ∈ Usup, Pool := fun a ha =>
    let idx := Classical.choose (Finset.mem_image.mp ha)
    ((sigToList σ).get (idx.cast cc.len_sup)).1
  have htargetSup_eq : ∀ idx : Fin (sys.leftSupMarks cc.rL).length,
      targetSup (supAddr idx) (Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, rfl⟩) =
      ((sigToList σ).get (idx.cast cc.len_sup)).1 := by
    intro idx
    dsimp [targetSup]
    have hspec := Classical.choose_spec (Finset.mem_image.mp
      (Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, rfl⟩ : supAddr idx ∈ Usup))
    have hi : Classical.choose (Finset.mem_image.mp
      (Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, rfl⟩ : supAddr idx ∈ Usup)) = idx :=
      hsupAddr_inj hspec.2
    rw [hi]
  -- Define the constrained request subset `Ureq ⊆ Bool × Slot × sys.ReqPol` (disjoint left & right!):
  let reqAddrL (idx : Fin (sys.altT cc.z).length) : Bool × Slot × sys.ReqPol :=
    let rc := (sys.leftReqCalls cc.rL).get (idx.cast cc.len_reqL.symm)
    (false, rc.1, ⟨rc.2.1, sys.leftReqCalls_pol cc.rL rc (List.get_mem _ _)⟩)
  let reqAddrR (idx : Fin (sys.altT' cc.z).length) : Bool × Slot × sys.ReqPol :=
    let rc := (sys.rightReqCalls cc.rR).get (idx.cast cc.len_reqR.symm)
    (true, rc.1, ⟨rc.2.1, sys.rightReqCalls_pol cc.rR rc (List.get_mem _ _)⟩)
  let reqAddr : Fin (sys.altT cc.z).length ⊕ Fin (sys.altT' cc.z).length → Bool × Slot × sys.ReqPol :=
    Sum.elim reqAddrL reqAddrR
  have hreqAddr_inj : Function.Injective reqAddr := by
    rintro (i₁ | i₁) (i₂ | i₂) hEq
    · have hslot : ((sys.leftReqCalls cc.rL).get (i₁.cast cc.len_reqL.symm)).1 =
                   ((sys.leftReqCalls cc.rL).get (i₂.cast cc.len_reqL.symm)).1 :=
        congrArg (fun a => a.2.1) hEq
      have hnodup := List.nodup_iff_injective_get.mp (sys.leftReqCalls_nodup_slot cc.rL)
      have hfin := hnodup (by simpa using hslot :
        ((sys.leftReqCalls cc.rL).map Prod.fst).get (i₁.cast (by simp [cc.len_reqL])) =
        ((sys.leftReqCalls cc.rL).map Prod.fst).get (i₂.cast (by simp [cc.len_reqL])))
      exact congrArg Sum.inl (Fin.ext (by simpa using congrArg Fin.val hfin))
    · have := congrArg Prod.fst hEq; simp [reqAddr, reqAddrL, reqAddrR] at this
    · have := congrArg Prod.fst hEq; simp [reqAddr, reqAddrL, reqAddrR] at this
    · have hslot : ((sys.rightReqCalls cc.rR).get (i₁.cast cc.len_reqR.symm)).1 =
                   ((sys.rightReqCalls cc.rR).get (i₂.cast cc.len_reqR.symm)).1 :=
        congrArg (fun a => a.2.1) hEq
      have hnodup := List.nodup_iff_injective_get.mp (sys.rightReqCalls_nodup_slot cc.rR)
      have hfin := hnodup (by simpa using hslot :
        ((sys.rightReqCalls cc.rR).map Prod.fst).get (i₁.cast (by simp [cc.len_reqR])) =
        ((sys.rightReqCalls cc.rR).map Prod.fst).get (i₂.cast (by simp [cc.len_reqR])))
      exact congrArg Sum.inr (Fin.ext (by simpa using congrArg Fin.val hfin))
  let Ureq : Finset (Bool × Slot × sys.ReqPol) := Finset.univ.image reqAddr
  let reqTargetOf : ∀ x : Fin (sys.altT cc.z).length ⊕ Fin (sys.altT' cc.z).length,
      sys.ReqInstr (reqAddr x).2.2.1
    | Sum.inl idx =>
      sys.castReqInstr
        (by
          have h := congrArg Prod.fst (cc.reqL_snd_eq (idx.cast cc.len_reqL.symm))
          have hc : ((idx.cast cc.len_reqL.symm).cast cc.len_reqL) = idx := by ext; rfl
          rwa [hc] at h)
        (sys.altReqL cc.z idx).1
    | Sum.inr idx =>
      sys.castReqInstr
        (by
          have h := congrArg Prod.fst (cc.reqR_snd_eq (idx.cast cc.len_reqR.symm))
          have hc : ((idx.cast cc.len_reqR.symm).cast cc.len_reqR) = idx := by ext; rfl
          rwa [hc] at h)
        (sys.altReqR cc.z idx).1
  let targetReq : ∀ a ∈ Ureq, sys.ReqInstr a.2.2.1 := fun a ha =>
    let x := Classical.choose (Finset.mem_image.mp ha)
    have hx : reqAddr x = a := (Classical.choose_spec (Finset.mem_image.mp ha)).2
    hx ▸ reqTargetOf x
  have htargetReq_eq : ∀ x,
      targetReq (reqAddr x) (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩) = reqTargetOf x := by
    intro x
    dsimp [targetReq]
    have hspec := Classical.choose_spec (Finset.mem_image.mp
      (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩ : reqAddr x ∈ Ureq))
    have hx : Classical.choose (Finset.mem_image.mp
      (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩ : reqAddr x ∈ Ureq)) = x :=
      hreqAddr_inj hspec.2
    have aux : ∀ (y : Fin (sys.altT cc.z).length ⊕ Fin (sys.altT' cc.z).length)
        (hy : y = x) (h : reqAddr y = reqAddr x), h ▸ reqTargetOf y = reqTargetOf x := by
      rintro y rfl h; rfl
    exact aux _ hx hspec.2
  -- Show `cc.matchesSched (symm (f, g)) ↔ (f matches targetSup on Usup) ∧ (g matches targetReq on Ureq)`!
  have hiff : ∀ (f : Slot × sys.SupPol → Pool)
      (g : ∀ a : Bool × Slot × sys.ReqPol, sys.ReqInstr a.2.2.1),
      cc.matchesSched (sys.singleCopySchedEquiv.symm (f, g)) ↔
      (∀ a (ha : a ∈ Usup), f a = targetSup a ha) ∧
      (∀ a (ha : a ∈ Ureq), g a = targetReq a ha) := by
    intro f g
    constructor
    · rintro ⟨hs, hrl, hrr⟩
      refine ⟨?_, ?_⟩
      · intro a ha
        rcases Finset.mem_image.mp ha with ⟨idx, _, rfl⟩
        rw [htargetSup_eq idx]
        exact hs idx
      · intro a ha
        rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
        rw [htargetReq_eq x]
        cases x with
        | inl idx =>
          exact eq_of_heq ((hrl idx).trans (sys.castReqInstr_heq _ _).symm)
        | inr idx =>
          exact eq_of_heq ((hrr idx).trans (sys.castReqInstr_heq _ _).symm)
    · rintro ⟨hf, hg⟩
      refine ⟨?_, ?_, ?_⟩
      · intro idx
        have h1 := hf (supAddr idx) (Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, rfl⟩)
        rw [htargetSup_eq idx] at h1
        exact h1
      · intro idx
        have h1 := hg (reqAddr (Sum.inl idx)) (Finset.mem_image.mpr ⟨Sum.inl idx, Finset.mem_univ _, rfl⟩)
        rw [htargetReq_eq (Sum.inl idx)] at h1
        exact (heq_of_eq h1).trans (sys.castReqInstr_heq _ _)
      · intro idx
        have h1 := hg (reqAddr (Sum.inr idx)) (Finset.mem_image.mpr ⟨Sum.inr idx, Finset.mem_univ _, rfl⟩)
        rw [htargetReq_eq (Sum.inr idx)] at h1
        exact (heq_of_eq h1).trans (sys.castReqInstr_heq _ _)
  -- Factor the double sum over `(f, g)` using `sum_pi_prob_eq_prod_subset` on BOTH factors!
  have hfactor : ∀ (f : Slot × sys.SupPol → Pool)
      (g : ∀ a : Bool × Slot × sys.ReqPol, sys.ReqInstr a.2.2.1),
      (if cc.matchesSched (sys.singleCopySchedEquiv.symm (f, g))
        then sys.singleCopyProb (sys.singleCopySchedEquiv.symm (f, g)) else 0) =
      (if ∀ a (ha : a ∈ Usup), f a = targetSup a ha
        then ∏ a : Slot × sys.SupPol, sys.supProb a.2.1 (f a) else 0) *
      (if ∀ a (ha : a ∈ Ureq), g a = targetReq a ha
        then ∏ a : Bool × Slot × sys.ReqPol, sys.reqProb a.2.2.1 (g a) else 0) := by
    intro f g
    have hprob_eq : sys.singleCopyProb (sys.singleCopySchedEquiv.symm (f, g)) =
        (∏ a : Slot × sys.SupPol, sys.supProb a.2.1 (f a)) *
        (∏ a : Bool × Slot × sys.ReqPol, sys.reqProb a.2.2.1 (g a)) := rfl
    rw [hprob_eq, hiff f g]
    by_cases h1 : ∀ a (ha : a ∈ Usup), f a = targetSup a ha <;>
    by_cases h2 : ∀ a (ha : a ∈ Ureq), g a = targetReq a ha <;>
    split_ifs <;> first | rfl | exact (mul_zero _).symm | exact (zero_mul _).symm | tauto
  simp_rw [hfactor, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_pi_prob_eq_prod_subset (fun _ => Pool) (fun a k => sys.supProb a.2.1 k)
        (fun a => sys.supProb_sum a.2.1 a.2.2) Usup targetSup,
      sum_pi_prob_eq_prod_subset (fun a : Bool × Slot × sys.ReqPol => sys.ReqInstr a.2.2.1)
        (fun a inst => sys.reqProb a.2.2.1 inst)
        (fun a => sys.reqProb_sum a.2.2.1 a.2.2.2) Ureq targetReq]
  -- Evaluate the first product = `supProbProd σ (altS cc.z)` and the second = `reqL * reqR`!
  have hP1 : (∏ a ∈ Usup.attach, sys.supProb a.1.2.1 (targetSup a.1 a.2)) =
      sys.supProbProd σ (sys.altS cc.z) := by
    have hbij : (∏ a ∈ Usup.attach, sys.supProb a.1.2.1 (targetSup a.1 a.2)) =
        ∏ idx : Fin (sys.leftSupMarks cc.rL).length,
          sys.supProb ((sys.leftSupMarks cc.rL).get idx).2.1 ((sigToList σ).get (idx.cast cc.len_sup)).1 := by
      refine Finset.prod_bij (fun a _ => Classical.choose (Finset.mem_image.mp a.2)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a₁ _ a₂ _ hEq
        have hs1 := (Classical.choose_spec (Finset.mem_image.mp a₁.2)).2
        have hs2 := (Classical.choose_spec (Finset.mem_image.mp a₂.2)).2
        exact Subtype.ext (hs1.symm.trans ((congrArg supAddr hEq).trans hs2))
      · intro idx _
        refine ⟨⟨supAddr idx, Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, rfl⟩⟩, Finset.mem_attach _ _, ?_⟩
        exact hsupAddr_inj (Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, rfl⟩ : supAddr idx ∈ Usup))).2
      · intro a _
        have hspec := (Classical.choose_spec (Finset.mem_image.mp a.2)).2
        dsimp [targetSup]
        have hpol_eq : a.1.2.1 = ((sys.leftSupMarks cc.rL).get (Classical.choose (Finset.mem_image.mp a.2))).2.1 :=
          (congrArg (fun x : Slot × sys.SupPol => x.2.1) hspec).symm
        rw [hpol_eq]
        simp only [List.get_eq_getElem]
    rw [hbij]
    -- Match `∏ idx` with `foldl` in `supProbProd`!
    have hlenS : (sigToList σ).length = (sys.altS cc.z).length := by
      have hc := congrArg List.length (sys.altCompat cc.z)
      simp only [List.length_map] at hc; exact hc
    have hpolS : ∀ idx : Fin (sys.leftSupMarks cc.rL).length,
        ((sys.leftSupMarks cc.rL).get idx).2.1 =
        ((sys.altS cc.z).get (idx.cast (cc.len_sup.trans hlenS))).1 := by
      intro idx
      have hS := (Finset.mem_filter.mp cc.hrL).2.1
      have h1 : ((sys.leftSupMarks cc.rL).map Prod.snd)[idx.val]? = (sys.altS cc.z)[idx.val]? := by rw [hS]
      have hlt1 : idx.val < (sys.leftSupMarks cc.rL).length := idx.isLt
      have hlt2 : idx.val < (sys.altS cc.z).length := (cc.len_sup.trans hlenS) ▸ idx.isLt
      simp [hlt1, hlt2] at h1
      exact congrArg Prod.fst h1
    simp_rw [hpolS]
    have hfold_eq : ∀ (l : List (Typ × (Pol × Role))) (acc : ℝ),
        l.foldl (fun a p => a * sys.supProb p.2.1 p.1.1) acc =
        acc * ∏ i : Fin l.length, sys.supProb (l.get i).2.1 (l.get i).1.1 := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons x xs ih =>
        intro acc
        rw [List.foldl_cons, ih]
        have hprod : (∏ i : Fin (x :: xs).length, sys.supProb ((x :: xs).get i).2.1 ((x :: xs).get i).1.1) =
            sys.supProb x.2.1 x.1.1 * ∏ i : Fin xs.length, sys.supProb (xs.get i).2.1 (xs.get i).1.1 :=
          Fin.prod_univ_succ (n := xs.length)
            (fun i => sys.supProb ((x :: xs).get i).2.1 ((x :: xs).get i).1.1)
        rw [hprod]
        ring
    unfold supProbProd
    rw [hfold_eq, one_mul]
    have hzlen : ((sigToList σ).zip (sys.altS cc.z)).length = (sys.leftSupMarks cc.rL).length := by
      simp [cc.len_sup, hlenS]
    symm
    exact Fintype.prod_equiv (finCongr hzlen) _ _ fun i => by simp
  have hP2 : (∏ a ∈ Ureq.attach, sys.reqProb a.1.2.2.1 (targetReq a.1 a.2)) =
      (∏ idx : Fin (sys.altT cc.z).length, sys.reqProb ((sys.altT cc.z).get idx).1 (sys.altReqL cc.z idx).1) *
      (∏ idx : Fin (sys.altT' cc.z).length, sys.reqProb ((sys.altT' cc.z).get idx).1 (sys.altReqR cc.z idx).1) := by
    have hbij : (∏ a ∈ Ureq.attach, sys.reqProb a.1.2.2.1 (targetReq a.1 a.2)) =
        ∏ x : Fin (sys.altT cc.z).length ⊕ Fin (sys.altT' cc.z).length,
          sys.reqProb (reqAddr x).2.2.1 (reqTargetOf x) := by
      refine Finset.prod_bij (fun a _ => Classical.choose (Finset.mem_image.mp a.2)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a₁ _ a₂ _ hEq
        have hs1 := (Classical.choose_spec (Finset.mem_image.mp a₁.2)).2
        have hs2 := (Classical.choose_spec (Finset.mem_image.mp a₂.2)).2
        exact Subtype.ext (hs1.symm.trans ((congrArg reqAddr hEq).trans hs2))
      · intro x _
        refine ⟨⟨reqAddr x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩, Finset.mem_attach _ _, ?_⟩
        exact hreqAddr_inj (Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩ : reqAddr x ∈ Ureq))).2
      · intro a _
        have hspec := (Classical.choose_spec (Finset.mem_image.mp a.2)).2
        dsimp [targetReq]
        have aux : ∀ (a₁ a₂ : Bool × Slot × sys.ReqPol) (ha : a₁ = a₂) (v : sys.ReqInstr a₁.2.2.1),
            sys.reqProb a₂.2.2.1 (ha ▸ v) = sys.reqProb a₁.2.2.1 v := by
          rintro a₁ _ rfl v; rfl
        exact aux _ _ hspec _
    rw [hbij, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun idx _ => ?_
      exact sys.reqProb_castReqInstr _ _
    · refine Finset.prod_congr rfl fun idx _ => ?_
      exact sys.reqProb_castReqInstr _ _
  rw [hP1, hP2, mul_assoc]

/-- Exact product of prices `∏ s : Typ, (x s)^(altParDemand z s)` equals the product over
    all parent entries of all left and right requests of `z`. -/
lemma prod_x_altParDemand {σ : Sig18} (z : sys.Alt σ) :
    (∏ s : Typ, (sys.x s) ^ (sys.altParDemand z s)) =
    (∏ idx : Fin (sys.altT z).length,
      let pools := sys.reqParPools ((sys.altT z).get idx).1 (sys.altReqL z idx).1
      ∏ e : Fin pools.length, sys.x (pools.get e, (sys.altReqL z idx).2 e)) *
    (∏ idx : Fin (sys.altT' z).length,
      let pools := sys.reqParPools ((sys.altT' z).get idx).1 (sys.altReqR z idx).1
      ∏ e : Fin pools.length, sys.x (pools.get e, (sys.altReqR z idx).2 e)) := by
  classical
  have hfib : ∀ {ι : Type} [Fintype ι] (g : ι → Typ),
      (∏ s : Typ, (sys.x s) ^ ((Finset.univ.filter fun i : ι => g i = s).card)) =
      ∏ i : ι, sys.x (g i) := by
    intro ι _ g
    rw [← Finset.prod_fiberwise_of_maps_to (g := g) (t := (Finset.univ : Finset Typ))
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun s _ => ?_
    trans (∏ _i ∈ Finset.univ.filter (fun i : ι => g i = s), sys.x s)
    · rw [Finset.prod_const]
    · exact Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  unfold altParDemand
  simp_rw [pow_add, Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
  congr 1
  · rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun idx _ => ?_
    exact hfib fun e => ((sys.reqParPools ((sys.altT z).get idx).1 (sys.altReqL z idx).1).get e,
      (sys.altReqL z idx).2 e)
  · rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun idx _ => ?_
    exact hfib fun e => ((sys.reqParPools ((sys.altT' z).get idx).1 (sys.altReqR z idx).1).get e,
      (sys.altReqR z idx).2 e)

private lemma sum_prod4 {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (fA : A → ℝ) (fB : B → ℝ) (fC : C → ℝ) (fD : D → ℝ) :
    (∑ y : A × B × C × D, fA y.1 * fB y.2.1 * fC y.2.2.1 * fD y.2.2.2) =
    (∑ a : A, fA a) * (∑ b : B, fB b) * (∑ c : C, fC c) * (∑ d : D, fD d) := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

open scoped Classical in
/-- **Master Single-Copy Expected Weight Identity**:
    For any signature `σ`, legal supply words `supW`, and alternative `z : sys.Alt σ` with
    `0 < supProbProd σ (altS z)`, averaging the weighted sum over all matching copy choices
    for `z` across `SingleCopySched` equals `sys.altExactWt z` EXACTLY! -/
theorem singleCopy_expected_weight {σ : Sig18} (supW : sys.SupWords σ) (z : sys.Alt σ)
    (hpos : 0 < sys.supProbProd σ (sys.altS z)) :
    let _ : Fintype (sys.CopyChoiceZ σ supW z) :=
      Fintype.ofEquiv _ (sys.copyChoiceZEquiv supW z hpos).symm
    (∑ sc : sys.SingleCopySched, sys.singleCopyProb sc *
      ∑ cc : sys.CopyChoiceZ σ supW z,
        if cc.1.matchesSched sc then
          (sys.t⁻¹) ^ cc.1.ownAndParSpec * ∏ s : Typ, (sys.x s) ^ (sys.altParDemand z s)
        else 0) = sys.altExactWt z := by
  let _ : Fintype (sys.CopyChoiceZ σ supW z) :=
    Fintype.ofEquiv _ (sys.copyChoiceZEquiv supW z hpos).symm
  -- Swap `∑ sc` and `∑ cc`, then evaluate `∑ sc, if matchesSched sc then singleCopyProb sc else 0`!
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ cc : sys.CopyChoiceZ σ supW z,
      (∑ sc : sys.SingleCopySched, sys.singleCopyProb sc *
        if cc.1.matchesSched sc then
          (sys.t⁻¹) ^ cc.1.ownAndParSpec * ∏ s : Typ, (sys.x s) ^ (sys.altParDemand z s)
        else 0) =
      (sys.t⁻¹) ^ cc.1.ownAndParSpec * (∏ s : Typ, (sys.x s) ^ (sys.altParDemand z s)) *
      (sys.supProbProd σ (sys.altS z) *
        (∏ idx : Fin (sys.altT z).length, sys.reqProb ((sys.altT z).get idx).1 (sys.altReqL z idx).1) *
        (∏ idx : Fin (sys.altT' z).length, sys.reqProb ((sys.altT' z).get idx).1 (sys.altReqR z idx).1)) := by
    intro cc
    have hite : ∀ sc : sys.SingleCopySched,
        sys.singleCopyProb sc *
          (if cc.1.matchesSched sc then
            (sys.t⁻¹) ^ cc.1.ownAndParSpec * ∏ s : Typ, (sys.x s) ^ (sys.altParDemand z s)
          else 0) =
        ((sys.t⁻¹) ^ cc.1.ownAndParSpec * ∏ s : Typ, (sys.x s) ^ (sys.altParDemand z s)) *
          (if cc.1.matchesSched sc then sys.singleCopyProb sc else 0) := by
      intro sc; by_cases h : cc.1.matchesSched sc <;> simp [h, mul_comm]
    simp_rw [hite, ← Finset.mul_sum]
    rw [BilateralSystem.sum_singleCopyProb_matching cc.1, cc.2]
  simp_rw [hinner, ← Finset.sum_mul]
  -- Now reindex `∑ cc : CopyChoiceZ` along `copyChoiceZEquiv` to factor the product of sums!
  rw [← Equiv.sum_comp (sys.copyChoiceZEquiv supW z hpos).symm]
  have hwt_tuple : ∀ tup : sys.CopyTuple σ z,
      (sys.t⁻¹) ^ ((sys.copyChoiceZEquiv supW z hpos).symm tup).1.ownAndParSpec =
      (sys.t⁻¹) ^ (specCount tup.2.2.1.1) *
      (sys.t⁻¹) ^ (specCount tup.2.2.2.1.1) *
      (∏ idx : Fin (sys.altT z).length, (sys.t⁻¹) ^ (jointSpecCount (tup.2.2.2.2.1 idx).1)) *
      (∏ idx : Fin (sys.altT' z).length, (sys.t⁻¹) ^ (jointSpecCount (tup.2.2.2.2.2 idx).1)) := by
    rintro ⟨rL, rR, remL, remR, jwL, jwR⟩
    dsimp [copyChoiceZEquiv, CopyChoice.ownAndParSpec]
    rw [pow_add, pow_add, pow_add, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  simp_rw [hwt_tuple]
  -- Evaluate the nested Sigma/Prod sum!
  rw [Fintype.sum_sigma]
  have hrowL : ∀ rL : {r // r ∈ sys.leftTable (sys.altBp z) (sys.altS z) (sys.altT z)},
      (∑ x : Σ (rR : {r // r ∈ sys.rightTable (sys.altBp z) (sys.altT' z)}),
          {w // w ∈ sys.leftRemCode rL.1} × {w // w ∈ sys.rightRemCode rR.1} ×
          (∀ idx : Fin (sys.altT z).length,
            let slot := ((sys.leftReqCalls rL.1).get (idx.cast (sys.leftTable_reqCalls_len rL.2).symm)).1
            {w // w ∈ (sys.jointWords false slot ((sys.altT z).get idx).1 (sys.altReqL z idx).1).filter
              (fun w => sys.jointKind false slot w = ((sys.altT z).get idx).2 ∧
                        sys.jointParRoles false slot w = (sys.altReqL z idx).2)}) ×
          (∀ idx : Fin (sys.altT' z).length,
            let slot := ((sys.rightReqCalls rR.1).get (idx.cast (sys.rightTable_reqCalls_len rR.2).symm)).1
            {w // w ∈ (sys.jointWords true slot ((sys.altT' z).get idx).1 (sys.altReqR z idx).1).filter
              (fun w => sys.jointKind true slot w = ((sys.altT' z).get idx).2 ∧
                        sys.jointParRoles true slot w = (sys.altReqR z idx).2)}),
        (sys.t⁻¹) ^ specCount x.2.1.1 * (sys.t⁻¹) ^ specCount x.2.2.1.1 *
        (∏ idx : Fin (sys.altT z).length, (sys.t⁻¹) ^ jointSpecCount (x.2.2.2.1 idx).1) *
        (∏ idx : Fin (sys.altT' z).length, (sys.t⁻¹) ^ jointSpecCount (x.2.2.2.2 idx).1)) =
      pwWeight sys.t (sys.leftRemCode rL.1) *
      (∑ rR ∈ sys.rightTable (sys.altBp z) (sys.altT' z), pwWeight sys.t (sys.rightRemCode rR)) *
      (∏ idx : Fin (sys.altT z).length,
        sys.jointClassWt ((sys.altT z).get idx).1 (sys.altReqL z idx).1
          ((sys.altT z).get idx).2 (sys.altReqL z idx).2) *
      (∏ idx : Fin (sys.altT' z).length,
        sys.jointClassWt ((sys.altT' z).get idx).1 (sys.altReqR z idx).1
          ((sys.altT' z).get idx).2 (sys.altReqR z idx).2) := by
    intro rL
    rw [Fintype.sum_sigma]
    have hrowR : ∀ rR : {r // r ∈ sys.rightTable (sys.altBp z) (sys.altT' z)},
        (∑ y : {w // w ∈ sys.leftRemCode rL.1} × {w // w ∈ sys.rightRemCode rR.1} ×
            (∀ idx : Fin (sys.altT z).length,
              let slot := ((sys.leftReqCalls rL.1).get (idx.cast (sys.leftTable_reqCalls_len rL.2).symm)).1
              {w // w ∈ (sys.jointWords false slot ((sys.altT z).get idx).1 (sys.altReqL z idx).1).filter
                (fun w => sys.jointKind false slot w = ((sys.altT z).get idx).2 ∧
                          sys.jointParRoles false slot w = (sys.altReqL z idx).2)}) ×
            (∀ idx : Fin (sys.altT' z).length,
              let slot := ((sys.rightReqCalls rR.1).get (idx.cast (sys.rightTable_reqCalls_len rR.2).symm)).1
              {w // w ∈ (sys.jointWords true slot ((sys.altT' z).get idx).1 (sys.altReqR z idx).1).filter
                (fun w => sys.jointKind true slot w = ((sys.altT' z).get idx).2 ∧
                          sys.jointParRoles true slot w = (sys.altReqR z idx).2)}),
          (sys.t⁻¹) ^ specCount y.1.1 * (sys.t⁻¹) ^ specCount y.2.1.1 *
          (∏ idx : Fin (sys.altT z).length, (sys.t⁻¹) ^ jointSpecCount (y.2.2.1 idx).1) *
          (∏ idx : Fin (sys.altT' z).length, (sys.t⁻¹) ^ jointSpecCount (y.2.2.2 idx).1)) =
        pwWeight sys.t (sys.leftRemCode rL.1) *
        pwWeight sys.t (sys.rightRemCode rR.1) *
        (∏ idx : Fin (sys.altT z).length,
          sys.jointClassWt ((sys.altT z).get idx).1 (sys.altReqL z idx).1
            ((sys.altT z).get idx).2 (sys.altReqL z idx).2) *
        (∏ idx : Fin (sys.altT' z).length,
          sys.jointClassWt ((sys.altT' z).get idx).1 (sys.altReqR z idx).1
            ((sys.altT' z).get idx).2 (sys.altReqR z idx).2) := by
      intro rR
      let A := {w // w ∈ sys.leftRemCode rL.1}
      let B := {w // w ∈ sys.rightRemCode rR.1}
      let C_elem (idx : Fin (sys.altT z).length) :=
        let slot := ((sys.leftReqCalls rL.1).get (idx.cast (sys.leftTable_reqCalls_len rL.2).symm)).1
        {w // w ∈ (sys.jointWords false slot ((sys.altT z).get idx).1 (sys.altReqL z idx).1).filter
          (fun w => sys.jointKind false slot w = ((sys.altT z).get idx).2 ∧
                    sys.jointParRoles false slot w = (sys.altReqL z idx).2)}
      let D_elem (idx : Fin (sys.altT' z).length) :=
        let slot := ((sys.rightReqCalls rR.1).get (idx.cast (sys.rightTable_reqCalls_len rR.2).symm)).1
        {w // w ∈ (sys.jointWords true slot ((sys.altT' z).get idx).1 (sys.altReqR z idx).1).filter
          (fun w => sys.jointKind true slot w = ((sys.altT' z).get idx).2 ∧
                    sys.jointParRoles true slot w = (sys.altReqR z idx).2)}
      let C := ∀ idx : Fin (sys.altT z).length, C_elem idx
      let D := ∀ idx : Fin (sys.altT' z).length, D_elem idx
      change (∑ y : A × B × C × D,
          (sys.t⁻¹) ^ specCount y.1.1 * (sys.t⁻¹) ^ specCount y.2.1.1 *
          (∏ idx : Fin (sys.altT z).length, (sys.t⁻¹) ^ jointSpecCount (y.2.2.1 idx).1) *
          (∏ idx : Fin (sys.altT' z).length, (sys.t⁻¹) ^ jointSpecCount (y.2.2.2 idx).1)) = _
      rw [sum_prod4
        (fun a : A => (sys.t⁻¹) ^ specCount a.1)
        (fun b : B => (sys.t⁻¹) ^ specCount b.1)
        (fun c : C => ∏ idx : Fin (sys.altT z).length, (sys.t⁻¹) ^ jointSpecCount (c idx).1)
        (fun d : D => ∏ idx : Fin (sys.altT' z).length, (sys.t⁻¹) ^ jointSpecCount (d idx).1)]
      have hLrem : (∑ w : A, (sys.t⁻¹) ^ specCount w.1) =
          pwWeight sys.t (sys.leftRemCode rL.1) := by
        rw [Finset.sum_coe_sort (sys.leftRemCode rL.1) (fun w => (sys.t⁻¹) ^ specCount w)]; rfl
      have hRrem : (∑ w : B, (sys.t⁻¹) ^ specCount w.1) =
          pwWeight sys.t (sys.rightRemCode rR.1) := by
        rw [Finset.sum_coe_sort (sys.rightRemCode rR.1) (fun w => (sys.t⁻¹) ^ specCount w)]; rfl
      have hJL : (∑ c : C, ∏ idx : Fin (sys.altT z).length, (sys.t⁻¹) ^ jointSpecCount (c idx).1) =
          ∏ idx : Fin (sys.altT z).length,
            sys.jointClassWt ((sys.altT z).get idx).1 (sys.altReqL z idx).1
              ((sys.altT z).get idx).2 (sys.altReqL z idx).2 := by
        have hps : (∏ idx : Fin (sys.altT z).length,
            ∑ w : C_elem idx, (sys.t⁻¹) ^ jointSpecCount w.1) =
            ∑ c : C, ∏ idx : Fin (sys.altT z).length, (sys.t⁻¹) ^ jointSpecCount (c idx).1 :=
          Fintype.prod_sum (fun idx (w : C_elem idx) => (sys.t⁻¹) ^ jointSpecCount w.1)
        rw [← hps]
        refine Finset.prod_congr rfl fun idx _ => ?_
        rw [Finset.sum_coe_sort _ (fun w => (sys.t⁻¹) ^ jointSpecCount w), ← sys.jointClassWt_eq]
      have hJR : (∑ d : D, ∏ idx : Fin (sys.altT' z).length, (sys.t⁻¹) ^ jointSpecCount (d idx).1) =
          ∏ idx : Fin (sys.altT' z).length,
            sys.jointClassWt ((sys.altT' z).get idx).1 (sys.altReqR z idx).1
              ((sys.altT' z).get idx).2 (sys.altReqR z idx).2 := by
        have hps : (∏ idx : Fin (sys.altT' z).length,
            ∑ w : D_elem idx, (sys.t⁻¹) ^ jointSpecCount w.1) =
            ∑ d : D, ∏ idx : Fin (sys.altT' z).length, (sys.t⁻¹) ^ jointSpecCount (d idx).1 :=
          Fintype.prod_sum (fun idx (w : D_elem idx) => (sys.t⁻¹) ^ jointSpecCount w.1)
        rw [← hps]
        refine Finset.prod_congr rfl fun idx _ => ?_
        rw [Finset.sum_coe_sort _ (fun w => (sys.t⁻¹) ^ jointSpecCount w), ← sys.jointClassWt_eq]
      rw [hLrem, hRrem, hJL, hJR]
    simp_rw [hrowR]
    have hfactorR : (∑ rR : {r // r ∈ sys.rightTable (sys.altBp z) (sys.altT' z)},
        pwWeight sys.t (sys.leftRemCode rL.1) * pwWeight sys.t (sys.rightRemCode rR.1) *
        (∏ idx : Fin (sys.altT z).length,
          sys.jointClassWt ((sys.altT z).get idx).1 (sys.altReqL z idx).1
            ((sys.altT z).get idx).2 (sys.altReqL z idx).2) *
        (∏ idx : Fin (sys.altT' z).length,
          sys.jointClassWt ((sys.altT' z).get idx).1 (sys.altReqR z idx).1
            ((sys.altT' z).get idx).2 (sys.altReqR z idx).2)) =
        pwWeight sys.t (sys.leftRemCode rL.1) *
        (∑ rR : {r // r ∈ sys.rightTable (sys.altBp z) (sys.altT' z)},
          pwWeight sys.t (sys.rightRemCode rR.1)) *
        (∏ idx : Fin (sys.altT z).length,
          sys.jointClassWt ((sys.altT z).get idx).1 (sys.altReqL z idx).1
            ((sys.altT z).get idx).2 (sys.altReqL z idx).2) *
        (∏ idx : Fin (sys.altT' z).length,
          sys.jointClassWt ((sys.altT' z).get idx).1 (sys.altReqR z idx).1
            ((sys.altT' z).get idx).2 (sys.altReqR z idx).2) := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hfactorR, Finset.sum_coe_sort (sys.rightTable (sys.altBp z) (sys.altT' z))
      (fun rR => pwWeight sys.t (sys.rightRemCode rR))]
  simp_rw [hrowL, ← Finset.sum_mul]
  rw [Finset.sum_coe_sort (sys.leftTable (sys.altBp z) (sys.altS z) (sys.altT z))
    (fun rL => pwWeight sys.t (sys.leftRemCode rL))]
  -- Combine with `prod_x_altParDemand` and `altExactWt`!
  rw [sys.prod_x_altParDemand z]
  unfold altExactWt
  simp_rw [Finset.prod_mul_distrib]
  ring

/-! ## 3. Multi-Copy Local Completion Lower Bound (`node_local_completion_bound`) -/

/-- Total number of alternatives across all active signatures. -/
def totalAlts (sys : BilateralSystem) : ℕ :=
  ∑ σ ∈ sys.activeSigs, Fintype.card (sys.Alt σ)

/-- Sum of rounded integer weights for signature `σ`: `V_σ = ∑ z, N_alt σ z`. -/
def sigV (sys : BilateralSystem) (σ : Sig18) : ℕ :=
  ∑ z : sys.Alt σ, sys.N_alt σ z

/-- Exact multinomial fiber-assignment cardinality lemma:
    the number of functions `f : Fin m → ι` achieving exact count `c i` for every `i ∈ s`
    (with `∑ i ∈ s, c i = m` and `c i = 0` outside `s`) equals `Nat.multinomial s c`. -/
lemma card_exact_counts {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (m : ℕ) (c : ι → ℕ)
    (hsum : ∑ i ∈ s, c i = m) (hsupp : ∀ i, c i ≠ 0 → i ∈ s) :
    Fintype.card {f : Fin m → ι // ∀ i : ι, (Finset.univ.filter fun k : Fin m => f k = i).card = c i} =
    Nat.multinomial s c := by
  classical
  -- Biject `(Σ f : ExactCounts, ∀ i : ι, {k // f k = i} ≃ Fin (c i))` with `Fin m ≃ Σ i : ι, Fin (c i)`!
  let Exact := {f : Fin m → ι // ∀ i : ι, (Finset.univ.filter fun k : Fin m => f k = i).card = c i}
  let Fiber (f : Exact) := ∀ i : ι, {k : Fin m // f.1 k = i} ≃ Fin (c i)
  have hsum_all : ∑ i : ι, c i = m := by
    rw [← hsum]; symm
    refine Finset.sum_subset (Finset.subset_univ s) fun i _ hni => ?_
    by_contra hne; exact hni (hsupp i hne)
  have hcard_fiber : ∀ f : Exact, Fintype.card (Fiber f) = ∏ i : ι, (c i).factorial := by
    intro f
    dsimp [Fiber]
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hc : Fintype.card {k : Fin m // f.1 k = i} = c i := by
      rw [Fintype.card_subtype]; exact f.2 i
    let e := Fintype.equivFinOfCardEq hc
    rw [Fintype.card_congr (Equiv.equivCongr e (Equiv.refl _)), Fintype.card_perm, Fintype.card_fin]
  have hcard_rhs : Fintype.card (Fin m ≃ Σ i : ι, Fin (c i)) = m.factorial := by
    have hcard_sig : Fintype.card (Σ i : ι, Fin (c i)) = m := by
      rw [Fintype.card_sigma]; simp_rw [Fintype.card_fin]; exact hsum_all
    let e := Fintype.equivFinOfCardEq hcard_sig
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) e), Fintype.card_perm, Fintype.card_fin]
  let mkBij : (Σ f : Exact, Fiber f) → (Fin m ≃ Σ i : ι, Fin (c i)) := fun ⟨f, e⟩ =>
    { toFun := fun k => ⟨f.1 k, e (f.1 k) ⟨k, rfl⟩⟩
      invFun := fun ⟨i, j⟩ => ((e i).symm j).1
      left_inv := fun k => by simp
      right_inv := fun ⟨i, j⟩ => by
        have h1 : f.1 ((e i).symm j).1 = i := ((e i).symm j).2
        refine Sigma.ext h1 ?_
        have aux : ∀ (i₁ i₂ : ι) (hi : i₁ = i₂) (k : Fin m) (hk₁ : f.1 k = i₁) (hk₂ : f.1 k = i₂),
            HEq (e i₁ ⟨k, hk₁⟩) (e i₂ ⟨k, hk₂⟩) := by
          rintro i _ rfl k hk₁ hk₂; rfl
        have h2 := aux (f.1 ((e i).symm j).1) i h1 ((e i).symm j).1 rfl h1
        exact h2.trans (heq_of_eq (by simp)) }
  have hbij : Function.Bijective mkBij := by
    constructor
    · rintro ⟨f₁, e₁⟩ ⟨f₂, e₂⟩ hEq
      have hf : f₁ = f₂ := by
        apply Subtype.ext; funext k
        exact congrArg Sigma.fst (Equiv.congr_fun hEq k)
      subst hf
      refine Sigma.ext rfl (heq_of_eq ?_)
      funext i
      apply Equiv.ext
      rintro ⟨k, rfl⟩
      have hval := Equiv.congr_fun hEq k
      dsimp [mkBij] at hval
      exact eq_of_heq (Sigma.mk.inj_iff.mp hval).2
    · intro π
      let f0 : Fin m → ι := fun k => (π k).1
      have hf0 : ∀ i : ι, (Finset.univ.filter fun k : Fin m => f0 k = i).card = c i := by
        intro i
        rw [← Fintype.card_fin (c i), ← Fintype.card_coe]
        refine Fintype.card_of_bijective (f := fun k =>
          (k.2 |> fun hk => by
            have h1 : (π k.1).1 = i := (Finset.mem_filter.mp hk).2
            exact h1 ▸ (π k.1).2)) ?_
        constructor
        · intro k₁ k₂ hEq
          have h1 : (π k₁.1).1 = i := (Finset.mem_filter.mp k₁.2).2
          have h2 : (π k₂.1).1 = i := (Finset.mem_filter.mp k₂.2).2
          have hπ : π k₁.1 = π k₂.1 := by
            refine Sigma.ext (h1.trans h2.symm) ?_
            have aux : ∀ (a b : ι) (ha : a = i) (hb : b = i) (u : Fin (c a)) (v : Fin (c b)),
                (ha ▸ u : Fin (c i)) = (hb ▸ v : Fin (c i)) → HEq u v := by
              rintro _ _ rfl rfl u v h; exact heq_of_eq h
            exact aux _ _ h1 h2 _ _ hEq
          exact Subtype.ext (π.injective hπ)
        · intro j
          let k := π.symm ⟨i, j⟩
          have hk : k ∈ Finset.univ.filter (fun x : Fin m => f0 x = i) := by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            dsimp [f0, k]; rw [Equiv.apply_symm_apply]
          refine ⟨⟨k, hk⟩, ?_⟩
          have hπk : π k = ⟨i, j⟩ := Equiv.apply_symm_apply π ⟨i, j⟩
          have aux : ∀ (p : Σ i : ι, Fin (c i)) (hp : p = ⟨i, j⟩) (h1 : p.1 = i),
              (h1 ▸ p.2 : Fin (c i)) = j := by
            rintro _ rfl _; rfl
          exact aux (π k) hπk (Finset.mem_filter.mp hk).2
      let f : Exact := ⟨f0, hf0⟩
      let ef : Fiber f := fun i =>
        { toFun := fun ⟨k, hk⟩ => hk ▸ (π k).2
          invFun := fun j => ⟨π.symm ⟨i, j⟩, by dsimp [f, f0]; rw [Equiv.apply_symm_apply]⟩
          left_inv := fun ⟨k, hk⟩ => by
            apply Subtype.ext
            dsimp only
            have hEq : (⟨i, hk ▸ (π k).2⟩ : Σ i : ι, Fin (c i)) = π k := by
              refine Sigma.ext hk.symm ?_
              have aux : ∀ (a : ι) (ha : a = i) (v : Fin (c a)), HEq (ha ▸ v : Fin (c i)) v := by
                rintro _ rfl _; rfl
              exact aux _ hk _
            rw [hEq, Equiv.symm_apply_apply]
          right_inv := fun j => by
            have hπk : π (π.symm ⟨i, j⟩) = ⟨i, j⟩ := Equiv.apply_symm_apply π ⟨i, j⟩
            have aux : ∀ (p : Σ i : ι, Fin (c i)) (hp : p = ⟨i, j⟩) (h1 : p.1 = i),
                (h1 ▸ p.2 : Fin (c i)) = j := by rintro _ rfl _; rfl
            exact aux _ hπk _ }
      refine ⟨⟨f, ef⟩, ?_⟩
      apply Equiv.ext
      intro k
      dsimp [mkBij, ef, f, f0]
  have hmul : Fintype.card Exact * (∏ i : ι, (c i).factorial) = m.factorial := by
    have h1 := Fintype.card_of_bijective hbij
    rw [Fintype.card_sigma, hcard_rhs] at h1
    simp_rw [hcard_fiber] at h1
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
    exact h1
  have hspec := Nat.multinomial_spec s c
  rw [hsum] at hspec
  have hprod_eq : (∏ i : ι, (c i).factorial) = ∏ i ∈ s, (c i).factorial := by
    symm
    refine Finset.prod_subset (Finset.subset_univ s) fun i _ hni => ?_
    have hc0 : c i = 0 := by by_contra hne; exact hni (hsupp i hne)
    rw [hc0]; rfl
  rw [hprod_eq] at hmul
  have hpos_p : 0 < ∏ i ∈ s, (c i).factorial := Finset.prod_pos fun _ _ => Nat.factorial_pos _
  exact Nat.eq_of_mul_eq_mul_right hpos_p (hmul.trans (by rw [mul_comm]; exact hspec.symm))

end BilateralSystem

/-- Master Multi-Copy Node Local Completion Lower Bound (`matching_count.tex` §3.3):
    For any `sys : CertifiedBilateralSystem`, any positive `mult`, `n = mult * sys.Z`,
    any signature assignment `sigAssign : Fin n → Sig18` with exact counts `mult * C_sig σ * V_σ`,
    and any legal supply words `supW`:
    summing over all node schedules `sched : Fin n → SingleCopySched` and all valid completions
    choosing exact alternative counts `mult * C_sig σ * N_alt σ z` per `(σ, z)` gives
      `((n + 1 : ℝ) ^ totalAlts) * (∏ s, (x s) ^ (mult * B s)) * E[localWt] ≥ ∏ σ ∈ activeSigs, (V_σ / G6) ^ (mult * C_sig σ * V_σ)`! -/
theorem node_local_completion_bound (sys : CertifiedBilateralSystem)
    {mult : ℕ} (hmult : 0 < mult)
    (sigAssign : Fin (mult * sys.Z) → Sig18)
    (hsig_cnt : ∀ σ : Sig18,
      (Finset.univ.filter fun c : Fin (mult * sys.Z) => sigAssign c = σ).card =
      mult * sys.C_sig σ * sys.toBilateralSystem.sigV σ)
    (supW : ∀ c : Fin (mult * sys.Z), sys.toBilateralSystem.SupWords (sigAssign c)) :
    let B := sys.toBilateralSystem
    let n := mult * sys.Z
    -- Exact alternative assignments: for each active σ and z, count of copies with (σ, z) is mult * C_sig σ * N_alt σ z
    let ValidAltAssign :=
      {alt : ∀ c : Fin n, B.Alt (sigAssign c) //
        ∀ σ ∈ sys.activeSigs, ∀ z : B.Alt σ,
          (Finset.univ.filter fun c : Fin n =>
            ∃ h : sigAssign c = σ, h ▸ alt c = z).card = mult * sys.C_sig σ * sys.N_alt σ z}
    let ValidComp (sched : Fin n → B.SingleCopySched) :=
      {p : Σ alt : ValidAltAssign, ∀ c : Fin n, B.CopyChoiceZ (sigAssign c) (supW c) (alt.1 c) //
        ∀ c : Fin n, (p.2 c).1.matchesSched (sched c)}
    -- Note: every copy `c` of a ValidAltAssign has `0 < supProbProd` whenever `N_alt > 0`, so ValidComp is finite!
    ∀ (_hfin : ∀ sched, Fintype (ValidComp sched)),
    ((n + 1 : ℝ) ^ B.totalAlts) * (∏ s : Typ, (sys.x s) ^ (mult * sys.B s)) *
      (∑ sched : Fin n → B.SingleCopySched,
        (∏ c : Fin n, B.singleCopyProb (sched c)) *
        (∑ comp : ValidComp sched, ∏ c : Fin n, (sys.t⁻¹) ^ (comp.1.2 c).1.ownAndParSpec)) ≥
    ∏ σ ∈ sys.activeSigs, ((B.sigV σ : ℝ) / sys.G6) ^ (mult * sys.C_sig σ * B.sigV σ) := by
  classical
  intro B n ValidAltAssign ValidComp _hfin
  -- Step 1: Every `alt : ValidAltAssign` has total parent demand `∑ c, altParDemand (alt c) s = mult * B s`,
  -- AND every `c` has `0 < N_alt (sigAssign c) (alt c)`, hence `0 < altExactWt (alt c)` and `0 < supProbProd`!
  have halt_mem_active : ∀ c : Fin n, sigAssign c ∈ sys.activeSigs := by
    intro c
    by_contra hni
    have h0 : (Finset.univ.filter fun x : Fin n => sigAssign x = sigAssign c).card =
        mult * sys.C_sig (sigAssign c) * B.sigV (sigAssign c) := hsig_cnt (sigAssign c)
    rw [sys.hC_zero (sigAssign c) hni, mul_zero, zero_mul] at h0
    have hpos : 0 < (Finset.univ.filter fun x : Fin n => sigAssign x = sigAssign c).card :=
      Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    omega
  have halt_Npos : ∀ (alt : ValidAltAssign) (c : Fin n),
      0 < sys.N_alt (sigAssign c) (alt.1 c) := by
    intro alt c
    have hcnt := alt.2 (sigAssign c) (halt_mem_active c) (alt.1 c)
    have hpos : 0 < (Finset.univ.filter fun x : Fin n =>
        ∃ h : sigAssign x = sigAssign c, h ▸ alt.1 x = alt.1 c).card :=
      Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨rfl, rfl⟩⟩⟩
    have hmul_pos : 0 < mult * sys.C_sig (sigAssign c) * sys.N_alt (sigAssign c) (alt.1 c) := by omega
    exact Nat.pos_of_mul_pos_left hmul_pos
  have halt_supPos : ∀ (alt : ValidAltAssign) (c : Fin n),
      0 < B.supProbProd (sigAssign c) (sys.altS (alt.1 c)) := by
    intro alt c
    have hN := halt_Npos alt c
    have hle := sys.hN_le (sigAssign c) (halt_mem_active c) (alt.1 c)
    have hwt_pos : 0 < B.altExactWt (alt.1 c) :=
      lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hN) sys.hG6_pos) hle
    by_contra hle0
    have h0 : B.supProbProd (sigAssign c) (sys.altS (alt.1 c)) = 0 :=
      le_antisymm (not_lt.mp hle0) (B.supProbProd_nonneg _ _)
    unfold BilateralSystem.altExactWt at hwt_pos
    rw [h0, mul_zero, zero_mul, zero_mul] at hwt_pos
    exact lt_irrefl 0 hwt_pos
  have halt_demand : ∀ (alt : ValidAltAssign) (s : Typ),
      (∑ c : Fin n, B.altParDemand (alt.1 c) s) = mult * sys.B s := by
    intro alt s
    rw [sys.hBalance s, Finset.mul_sum]
    -- Group `Fin n` by `sigAssign c = σ`, then by `alt.1 c = z`!
    rw [← Finset.sum_fiberwise_of_maps_to (g := sigAssign) (t := sys.activeSigs)
      (fun c _ => halt_mem_active c)]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    have hfib_z : (∑ c ∈ Finset.univ.filter (fun c : Fin n => sigAssign c = σ),
        B.altParDemand (alt.1 c) s) =
        ∑ z : B.Alt σ,
          (Finset.univ.filter fun c : Fin n => ∃ h : sigAssign c = σ, h ▸ alt.1 c = z).card *
          B.altParDemand z s := by
      let Sσ := Finset.univ.filter (fun c : Fin n => sigAssign c = σ)
      rw [← Finset.sum_coe_sort Sσ (fun c => B.altParDemand (alt.1 c) s)]
      let g : Sσ → B.Alt σ := fun c => (Finset.mem_filter.mp c.2).2 ▸ alt.1 c.1
      rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := (Finset.univ : Finset (B.Alt σ)))
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hconst : ∀ c ∈ Finset.univ.filter (fun x : Sσ => g x = z),
          B.altParDemand (alt.1 c.1) s = B.altParDemand z s := by
        intro c hc
        have hgz : g c = z := (Finset.mem_filter.mp hc).2
        have hsig : sigAssign c.1 = σ := (Finset.mem_filter.mp c.2).2
        have aux : ∀ (σ₁ σ₂ : Sig18) (h : σ₁ = σ₂) (z₁ : B.Alt σ₁),
            B.altParDemand (h ▸ z₁) s = B.altParDemand z₁ s := by rintro _ _ rfl _; rfl
        rw [← hgz]; exact (aux _ _ hsig _).symm
      have hsum_c : (∑ c ∈ Finset.univ.filter (fun x : Sσ => g x = z), B.altParDemand (alt.1 c.1) s) =
          ∑ _c ∈ Finset.univ.filter (fun x : Sσ => g x = z), B.altParDemand z s :=
        Finset.sum_congr rfl hconst
      rw [hsum_c, Finset.sum_const, smul_eq_mul]
      congr 1
      refine Finset.card_bij (fun c _ => c.1) ?_ ?_ ?_
      · intro c hc
        rw [Finset.mem_filter] at hc ⊢
        exact ⟨Finset.mem_univ _, ⟨(Finset.mem_filter.mp c.2).2, hc.2⟩⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro c hc
        rw [Finset.mem_filter] at hc
        rcases hc.2 with ⟨hsig, hgz⟩
        refine ⟨⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsig⟩⟩, ?_, rfl⟩
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hgz⟩
    rw [hfib_z]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [alt.2 σ hσ z]; ring
  -- Step 2: Multiply the expected weight by `∏ s, (x s)^(mult * B s)`, push inside each `alt`,
  -- swap `∑ sched` and `∑ alt`, and apply `singleCopy_expected_weight` independently at each copy `c`!
  have hx_prod : ∀ alt : ValidAltAssign,
      (∏ s : Typ, (sys.x s) ^ (mult * sys.B s)) =
      ∏ c : Fin n, ∏ s : Typ, (sys.x s) ^ (B.altParDemand (alt.1 c) s) := by
    intro alt
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [Finset.prod_pow_eq_pow_sum, halt_demand alt s]
  have hE_eq : (∏ s : Typ, (sys.x s) ^ (mult * sys.B s)) *
      (∑ sched : Fin n → B.SingleCopySched,
        (∏ c : Fin n, B.singleCopyProb (sched c)) *
        (∑ comp : ValidComp sched, ∏ c : Fin n, (sys.t⁻¹) ^ (comp.1.2 c).1.ownAndParSpec)) =
      ∑ alt : ValidAltAssign, ∏ c : Fin n, B.altExactWt (alt.1 c) := by
    let instCC : ∀ (alt : ValidAltAssign) (c : Fin n),
        Fintype (B.CopyChoiceZ (sigAssign c) (supW c) (alt.1 c)) :=
      fun alt c => Fintype.ofEquiv _ (B.copyChoiceZEquiv (supW c) (alt.1 c) (halt_supPos alt c)).symm
    let instPi : ∀ (alt : ValidAltAssign),
        Fintype (∀ c : Fin n, B.CopyChoiceZ (sigAssign c) (supW c) (alt.1 c)) :=
      fun alt => @Pi.instFintype (Fin n)
        (fun c => B.CopyChoiceZ (sigAssign c) (supW c) (alt.1 c))
        inferInstance inferInstance (instCC alt)
    rw [Finset.mul_sum]
    have hre : ∀ sched : Fin n → B.SingleCopySched,
        (∏ s : Typ, (sys.x s) ^ (mult * sys.B s)) *
          ((∏ c : Fin n, B.singleCopyProb (sched c)) *
           (∑ comp : ValidComp sched, ∏ c : Fin n, (sys.t⁻¹) ^ (comp.1.2 c).1.ownAndParSpec)) =
        ∑ alt : ValidAltAssign,
          ∏ c : Fin n, B.singleCopyProb (sched c) *
            (@Finset.univ _ (instCC alt c)).sum (fun cc =>
              if cc.1.matchesSched (sched c) then
                (sys.t⁻¹) ^ cc.1.ownAndParSpec * ∏ s : Typ, (sys.x s) ^ (B.altParDemand (alt.1 c) s)
              else 0) := by
      intro sched
      have hcomp_sum : (∑ comp : ValidComp sched, ∏ c : Fin n, (sys.t⁻¹) ^ (comp.1.2 c).1.ownAndParSpec) =
          ∑ alt : ValidAltAssign,
            (@Finset.univ _ (instPi alt)).sum (fun ccs =>
              if ∀ c : Fin n, (ccs c).1.matchesSched (sched c)
              then ∏ c : Fin n, (sys.t⁻¹) ^ (ccs c).1.ownAndParSpec else 0) := by
        symm
        let _ := instPi
        trans (∑ p : Σ alt : ValidAltAssign, ∀ c : Fin n, B.CopyChoiceZ (sigAssign c) (supW c) (alt.1 c),
            if ∀ c : Fin n, (p.2 c).1.matchesSched (sched c)
            then ∏ c : Fin n, (sys.t⁻¹) ^ (p.2 c).1.ownAndParSpec else (0 : ℝ))
        · exact (Fintype.sum_sigma (fun p : Σ alt : ValidAltAssign, ∀ c : Fin n, B.CopyChoiceZ (sigAssign c) (supW c) (alt.1 c) =>
            if ∀ c : Fin n, (p.2 c).1.matchesSched (sched c)
            then ∏ c : Fin n, (sys.t⁻¹) ^ (p.2 c).1.ownAndParSpec else (0 : ℝ))).symm
        · rw [← Finset.sum_filter]
          symm
          refine Finset.sum_bij (fun comp _ => comp.1) ?_ ?_ ?_ ?_
          · intro comp _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, comp.2⟩
          · intro a _ b _ h; exact Subtype.ext h
          · intro p hp; exact ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩
          · intro _ _; rfl
      rw [hcomp_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun alt _ => ?_
      rw [hx_prod alt, Finset.mul_sum, Finset.mul_sum]
      have hprod_in : ∀ ccs : (∀ c : Fin n, B.CopyChoiceZ (sigAssign c) (supW c) (alt.1 c)),
          (∏ c : Fin n, ∏ s : Typ, (sys.x s) ^ (B.altParDemand (alt.1 c) s)) *
            ((∏ c : Fin n, B.singleCopyProb (sched c)) *
             (if ∀ c : Fin n, (ccs c).1.matchesSched (sched c)
              then ∏ c : Fin n, (sys.t⁻¹) ^ (ccs c).1.ownAndParSpec else 0)) =
          ∏ c : Fin n, B.singleCopyProb (sched c) *
            if (ccs c).1.matchesSched (sched c) then
              (sys.t⁻¹) ^ (ccs c).1.ownAndParSpec * ∏ s : Typ, (sys.x s) ^ (B.altParDemand (alt.1 c) s)
            else 0 := by
        intro ccs
        by_cases hall : ∀ c : Fin n, (ccs c).1.matchesSched (sched c)
        · have hleft : (if ∀ c : Fin n, (ccs c).1.matchesSched (sched c)
              then ∏ c : Fin n, (sys.t⁻¹) ^ (ccs c).1.ownAndParSpec else 0) =
              ∏ c : Fin n, (sys.t⁻¹) ^ (ccs c).1.ownAndParSpec := by split_ifs; rfl
          have hright : (∏ c : Fin n, B.singleCopyProb (sched c) *
              if (ccs c).1.matchesSched (sched c) then
                (sys.t⁻¹) ^ (ccs c).1.ownAndParSpec * ∏ s : Typ, (sys.x s) ^ (B.altParDemand (alt.1 c) s)
              else 0) =
              ∏ c : Fin n, B.singleCopyProb (sched c) *
                ((sys.t⁻¹) ^ (ccs c).1.ownAndParSpec * ∏ s : Typ, (sys.x s) ^ (B.altParDemand (alt.1 c) s)) :=
            Finset.prod_congr rfl fun c _ => by have hc := hall c; split_ifs; rfl
          rw [hleft, hright, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun c _ => by ring
        · have hleft : (if ∀ c : Fin n, (ccs c).1.matchesSched (sched c)
              then ∏ c : Fin n, (sys.t⁻¹) ^ (ccs c).1.ownAndParSpec else 0) = 0 := by split_ifs; rfl
          rw [hleft, mul_zero, mul_zero]
          push Not at hall
          rcases hall with ⟨c₀, hc₀⟩
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ c₀) (by split_ifs; exact mul_zero _)
      simp_rw [hprod_in]
      let _ := instCC alt
      have hps : (∏ c : Fin n,
          (@Finset.univ _ (instCC alt c)).sum (fun cc : B.CopyChoiceZ (sigAssign c) (supW c) (alt.1 c) =>
            B.singleCopyProb (sched c) *
              if cc.1.matchesSched (sched c) then
                (sys.t⁻¹) ^ cc.1.ownAndParSpec * ∏ s : Typ, (sys.x s) ^ (B.altParDemand (alt.1 c) s)
              else 0)) =
          (@Finset.univ _ (instPi alt)).sum (fun ccs =>
            ∏ c : Fin n, B.singleCopyProb (sched c) *
              if (ccs c).1.matchesSched (sched c) then
                (sys.t⁻¹) ^ (ccs c).1.ownAndParSpec * ∏ s : Typ, (sys.x s) ^ (B.altParDemand (alt.1 c) s)
              else 0) := by
        exact Fintype.prod_sum (fun c (cc : B.CopyChoiceZ (sigAssign c) (supW c) (alt.1 c)) =>
          B.singleCopyProb (sched c) *
            if cc.1.matchesSched (sched c) then
              (sys.t⁻¹) ^ cc.1.ownAndParSpec * ∏ s : Typ, (sys.x s) ^ (B.altParDemand (alt.1 c) s)
            else 0)
      rw [← hps]
      refine Finset.prod_congr rfl fun c _ => ?_
      rw [← Finset.mul_sum]
    simp_rw [hre]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun alt _ => ?_
    have hps2 : (∏ c : Fin n,
        ∑ sc : B.SingleCopySched, B.singleCopyProb sc *
          (@Finset.univ _ (instCC alt c)).sum (fun cc : B.CopyChoiceZ (sigAssign c) (supW c) (alt.1 c) =>
            if cc.1.matchesSched sc then
              (sys.t⁻¹) ^ cc.1.ownAndParSpec * ∏ s : Typ, (sys.x s) ^ (B.altParDemand (alt.1 c) s)
            else 0)) =
        ∑ sched : Fin n → B.SingleCopySched,
          ∏ c : Fin n, B.singleCopyProb (sched c) *
            (@Finset.univ _ (instCC alt c)).sum (fun cc : B.CopyChoiceZ (sigAssign c) (supW c) (alt.1 c) =>
              if cc.1.matchesSched (sched c) then
                (sys.t⁻¹) ^ cc.1.ownAndParSpec * ∏ s : Typ, (sys.x s) ^ (B.altParDemand (alt.1 c) s)
              else 0) :=
      Fintype.prod_sum (fun c sc => B.singleCopyProb sc *
        (@Finset.univ _ (instCC alt c)).sum (fun cc : B.CopyChoiceZ (sigAssign c) (supW c) (alt.1 c) =>
          if cc.1.matchesSched sc then
            (sys.t⁻¹) ^ cc.1.ownAndParSpec * ∏ s : Typ, (sys.x s) ^ (B.altParDemand (alt.1 c) s)
          else 0))
    rw [← hps2]
    refine Finset.prod_congr rfl fun c _ => ?_
    exact B.singleCopy_expected_weight (supW c) (alt.1 c) (halt_supPos alt c)
  rw [mul_assoc, hE_eq]
  -- Helper: nonnegative product monotonicity
  have hprod_mono : ∀ {α : Type} (s : Finset α) (f g : α → ℝ),
      (∀ a ∈ s, 0 ≤ f a) → (∀ a ∈ s, f a ≤ g a) → ∏ a ∈ s, f a ≤ ∏ a ∈ s, g a := by
    intro α s f g hf hfg
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
      have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
      have hft : ∀ x ∈ t, 0 ≤ f x := fun x hx => hf x (Finset.mem_insert_of_mem hx)
      have hfgt : ∀ x ∈ t, f x ≤ g x := fun x hx => hfg x (Finset.mem_insert_of_mem hx)
      exact mul_le_mul hfga (ih hft hfgt) (Finset.prod_nonneg hft) (le_trans hfa hfga)
  -- Step 3: Bound each `altExactWt (alt c) ≥ N_alt / G6` and compute `Fintype.card ValidAltAssign`
  -- as `∏ σ ∈ activeSigs, Nat.multinomial univ (fun z => mult * C_sig σ * N_alt σ z)`!
  have hlower_alt : ∀ alt : ValidAltAssign,
      ∏ σ ∈ sys.activeSigs, ∏ z : B.Alt σ,
        ((sys.N_alt σ z : ℝ) / sys.G6) ^ (mult * sys.C_sig σ * sys.N_alt σ z) ≤
      ∏ c : Fin n, B.altExactWt (alt.1 c) := by
    intro alt
    have hstep1 : ∏ c : Fin n, ((sys.N_alt (sigAssign c) (alt.1 c) : ℝ) / sys.G6) ≤
        ∏ c : Fin n, B.altExactWt (alt.1 c) :=
      hprod_mono Finset.univ _ _
        (fun c _ => div_nonneg (Nat.cast_nonneg _) sys.hG6_pos.le)
        (fun c _ => sys.hN_le (sigAssign c) (halt_mem_active c) (alt.1 c))
    refine le_trans (le_of_eq ?_) hstep1
    symm
    rw [← Finset.prod_fiberwise_of_maps_to (g := sigAssign) (t := sys.activeSigs)
      (fun c _ => halt_mem_active c)]
    refine Finset.prod_congr rfl fun σ hσ => ?_
    let Sσ := Finset.univ.filter (fun c : Fin n => sigAssign c = σ)
    rw [← Finset.prod_coe_sort Sσ (fun c => ((sys.N_alt (sigAssign c) (alt.1 c) : ℝ) / sys.G6))]
    let g : Sσ → B.Alt σ := fun c => (Finset.mem_filter.mp c.2).2 ▸ alt.1 c.1
    rw [← Finset.prod_fiberwise_of_maps_to (g := g) (t := (Finset.univ : Finset (B.Alt σ)))
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun z _ => ?_
    have hconst : ∀ c ∈ Finset.univ.filter (fun x : Sσ => g x = z),
        ((sys.N_alt (sigAssign c.1) (alt.1 c.1) : ℝ) / sys.G6) = (sys.N_alt σ z : ℝ) / sys.G6 := by
      intro c hc
      have hgz : g c = z := (Finset.mem_filter.mp hc).2
      have hsig : sigAssign c.1 = σ := (Finset.mem_filter.mp c.2).2
      have aux : ∀ (σ₁ σ₂ : Sig18) (h : σ₁ = σ₂) (z₁ : B.Alt σ₁),
          sys.N_alt σ₂ (h ▸ z₁) = sys.N_alt σ₁ z₁ := by rintro _ _ rfl _; rfl
      rw [← hgz, aux _ _ hsig]
    have hprod_c : (∏ c ∈ Finset.univ.filter (fun x : Sσ => g x = z),
        ((sys.N_alt (sigAssign c.1) (alt.1 c.1) : ℝ) / sys.G6)) =
        ∏ _c ∈ Finset.univ.filter (fun x : Sσ => g x = z), (sys.N_alt σ z : ℝ) / sys.G6 :=
      Finset.prod_congr rfl hconst
    rw [hprod_c, Finset.prod_const]
    congr 1
    rw [← alt.2 σ hσ z]
    refine Finset.card_bij (fun c _ => c.1) ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_filter] at hc ⊢
      exact ⟨Finset.mem_univ _, ⟨(Finset.mem_filter.mp c.2).2, hc.2⟩⟩
    · intro a _ b _ h; exact Subtype.ext h
    · intro c hc
      rw [Finset.mem_filter] at hc
      rcases hc.2 with ⟨hsig, hgz⟩
      refine ⟨⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsig⟩⟩, ?_, rfl⟩
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hgz⟩
  have hcard_alt : Fintype.card ValidAltAssign =
      ∏ σ ∈ sys.activeSigs,
        Nat.multinomial Finset.univ (fun z : B.Alt σ => mult * sys.C_sig σ * sys.N_alt σ z) := by
    -- Product across active σ of exact-count maps on `Fin (mult * C_sig σ * V_σ) → B.Alt σ`!
    let Sσ (σ : Sig18) := Finset.univ.filter (fun c : Fin n => sigAssign c = σ)
    let eS (σ : Sig18) : {c : Fin n // c ∈ Sσ σ} ≃ Fin (mult * sys.C_sig σ * B.sigV σ) :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hsig_cnt σ)
    let FiberAlt (σ : Sig18) :=
      {f : Fin (mult * sys.C_sig σ * B.sigV σ) → B.Alt σ //
        ∀ z : B.Alt σ, (Finset.univ.filter fun k => f k = z).card = mult * sys.C_sig σ * sys.N_alt σ z}
    have hbij : Fintype.card ValidAltAssign = Fintype.card (∀ σ : sys.activeSigs, FiberAlt σ.1) := by
      refine Fintype.card_of_bijective (f := fun alt σ =>
        ⟨fun k =>
          let c := (eS σ.1).symm k
          (Finset.mem_filter.mp c.2).2 ▸ alt.1 c.1,
         fun z => by
           rw [← alt.2 σ.1 σ.2 z]
           refine Finset.card_bij (fun k _ => ((eS σ.1).symm k).1) ?_ ?_ ?_
           · intro k hk
             rw [Finset.mem_filter] at hk ⊢
             exact ⟨Finset.mem_univ _, ⟨(Finset.mem_filter.mp ((eS σ.1).symm k).2).2, hk.2⟩⟩
           · intro k₁ _ k₂ _ hEq
             exact (eS σ.1).symm.injective (Subtype.ext hEq)
           · intro c hc
             rw [Finset.mem_filter] at hc
             rcases hc.2 with ⟨hsig, hgz⟩
             let cs : {x : Fin n // x ∈ Sσ σ.1} := ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsig⟩⟩
             refine ⟨eS σ.1 cs, ?_, by simp [cs]⟩
             rw [Finset.mem_filter]
             refine ⟨Finset.mem_univ _, ?_⟩
             have hsym : (eS σ.1).symm (eS σ.1 cs) = cs := (eS σ.1).symm_apply_apply cs
             have aux_c : ∀ (y : {x : Fin n // x ∈ Sσ σ.1}) (hy : y = cs),
                 ((Finset.mem_filter.mp y.2).2 ▸ alt.1 y.1 : B.Alt σ.1) = z := by
               rintro y rfl; exact hgz
             exact aux_c _ hsym⟩) ?_
      constructor
      · intro a₁ a₂ hEq
        apply Subtype.ext; funext c
        let σ := sigAssign c
        have hσ := halt_mem_active c
        let cs : {x : Fin n // x ∈ Sσ σ} := ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        have hfun := congrArg (fun F => (F ⟨σ, hσ⟩).1 (eS σ cs)) hEq
        have hsym : (eS σ).symm (eS σ cs) = cs := (eS σ).symm_apply_apply cs
        have aux_eq : ∀ (y : {x : Fin n // x ∈ Sσ σ}) (hy : y = cs),
            ((Finset.mem_filter.mp y.2).2 ▸ a₁.1 y.1 : B.Alt σ) =
            ((Finset.mem_filter.mp y.2).2 ▸ a₂.1 y.1 : B.Alt σ) → a₁.1 c = a₂.1 c := by
          rintro y rfl h; exact h
        exact aux_eq _ hsym hfun
      · intro F
        let alt0 : ∀ c : Fin n, B.Alt (sigAssign c) := fun c =>
          (F ⟨sigAssign c, halt_mem_active c⟩).1
            (eS (sigAssign c) ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
        have halt0_tr : ∀ (σ : Sig18) (hσ : σ ∈ sys.activeSigs) (c : Fin n) (hsig : sigAssign c = σ),
            (hsig ▸ alt0 c : B.Alt σ) =
            (F ⟨σ, hσ⟩).1 (eS σ ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsig⟩⟩) := by
          intro σ hσ c hsig
          dsimp only [alt0]
          have aux : ∀ (σ₁ σ₂ : Sig18) (h : σ₁ = σ₂) (h₁ : σ₁ ∈ sys.activeSigs) (h₂ : σ₂ ∈ sys.activeSigs)
              (hc1 : c ∈ Sσ σ₁) (hc2 : c ∈ Sσ σ₂),
              (h ▸ (F ⟨σ₁, h₁⟩).1 (eS σ₁ ⟨c, hc1⟩) : B.Alt σ₂) =
              (F ⟨σ₂, h₂⟩).1 (eS σ₂ ⟨c, hc2⟩) := by
            rintro _ _ rfl _ _ _ _; rfl
          exact aux (sigAssign c) σ hsig (halt_mem_active c) hσ _ _
        refine ⟨⟨alt0, fun σ hσ z => by
            rw [← (F ⟨σ, hσ⟩).2 z]
            refine Finset.card_bij
              (fun c hc => eS σ ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2.1⟩⟩)
              ?_ ?_ ?_
            · intro c hc
              rw [Finset.mem_filter] at hc ⊢
              rcases hc.2 with ⟨hsig, hgz⟩
              refine ⟨Finset.mem_univ _, ?_⟩
              rw [← halt0_tr σ hσ c hsig, hgz]
            · intro c₁ _ c₂ _ hEq
              exact congrArg Subtype.val ((eS σ).injective hEq)
            · intro k hk
              rw [Finset.mem_filter] at hk
              let cs := (eS σ).symm k
              have hsig : sigAssign cs.1 = σ := (Finset.mem_filter.mp cs.2).2
              refine ⟨cs.1, ?_, by simp [cs]⟩
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ⟨hsig, ?_⟩⟩
              rw [halt0_tr σ hσ cs.1 hsig]
              simpa [cs] using hk.2⟩, ?_⟩
        funext ⟨σ, hσ⟩
        apply Subtype.ext; funext k
        let cs := (eS σ).symm k
        have hsig : sigAssign cs.1 = σ := (Finset.mem_filter.mp cs.2).2
        dsimp only
        rw [halt0_tr σ hσ cs.1 hsig]
        simp [cs]
    rw [hbij, Fintype.card_pi]
    trans (∏ σ ∈ sys.activeSigs, Fintype.card (FiberAlt σ))
    · exact Finset.prod_coe_sort sys.activeSigs (fun σ => Fintype.card (FiberAlt σ))
    · refine Finset.prod_congr rfl fun σ _ => ?_
      apply BilateralSystem.card_exact_counts Finset.univ (mult * sys.C_sig σ * B.sigV σ)
        (fun z => mult * sys.C_sig σ * sys.N_alt σ z)
      · rw [← Finset.mul_sum]; rfl
      · intro _ _; exact Finset.mem_univ _
  -- Step 4: Apply `multinomial_bounds` for each `σ ∈ sys.activeSigs` and multiply!
  have hsum_ge :
      (Fintype.card ValidAltAssign : ℝ) *
        (∏ σ ∈ sys.activeSigs, ∏ z : B.Alt σ,
          ((sys.N_alt σ z : ℝ) / sys.G6) ^ (mult * sys.C_sig σ * sys.N_alt σ z)) ≤
      ∑ alt : ValidAltAssign, ∏ c : Fin n, B.altExactWt (alt.1 c) := by
    calc (Fintype.card ValidAltAssign : ℝ) * _
        = ∑ _alt : ValidAltAssign,
            (∏ σ ∈ sys.activeSigs, ∏ z : B.Alt σ,
              ((sys.N_alt σ z : ℝ) / sys.G6) ^ (mult * sys.C_sig σ * sys.N_alt σ z)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ alt : ValidAltAssign, ∏ c : Fin n, B.altExactWt (alt.1 c) :=
          Finset.sum_le_sum fun alt _ => hlower_alt alt
  calc ((n + 1 : ℝ) ^ B.totalAlts) * (∑ alt : ValidAltAssign, ∏ c : Fin n, B.altExactWt (alt.1 c))
      ≥ ((n + 1 : ℝ) ^ B.totalAlts) *
          ((Fintype.card ValidAltAssign : ℝ) *
            (∏ σ ∈ sys.activeSigs, ∏ z : B.Alt σ,
              ((sys.N_alt σ z : ℝ) / sys.G6) ^ (mult * sys.C_sig σ * sys.N_alt σ z))) := by
        exact mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    _ = ∏ σ ∈ sys.activeSigs,
          (((n + 1 : ℝ) ^ Fintype.card (B.Alt σ)) *
           ((Nat.multinomial Finset.univ (fun z : B.Alt σ => mult * sys.C_sig σ * sys.N_alt σ z) : ℝ) *
            ∏ z : B.Alt σ, ((sys.N_alt σ z : ℝ) / sys.G6) ^ (mult * sys.C_sig σ * sys.N_alt σ z))) := by
        rw [hcard_alt, Nat.cast_prod]
        unfold BilateralSystem.totalAlts
        rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    _ ≥ ∏ σ ∈ sys.activeSigs, ((B.sigV σ : ℝ) / sys.G6) ^ (mult * sys.C_sig σ * B.sigV σ) := by
        apply hprod_mono sys.activeSigs _ _
          (fun σ _ => pow_nonneg (div_nonneg (Nat.cast_nonneg _) sys.hG6_pos.le) _)
        intro σ hσ
        -- Apply `multinomial_bounds` to `m_σ = mult * C_sig σ * V_σ > 0`!
        let mσ := mult * sys.C_sig σ * B.sigV σ
        have hmσ_pos : 0 < mσ := Nat.mul_pos (Nat.mul_pos hmult (sys.hC_pos σ hσ)) (sys.hV_pos σ hσ)
        have hmσ_le : mσ ≤ n := by
          calc mσ = mult * (sys.C_sig σ * B.sigV σ) := mul_assoc _ _ _
            _ ≤ ∑ τ ∈ sys.activeSigs, mult * (sys.C_sig τ * B.sigV τ) :=
                Finset.single_le_sum (f := fun τ => mult * (sys.C_sig τ * B.sigV τ))
                  (fun _ _ => Nat.zero_le _) hσ
            _ = n := by dsimp [n]; rw [sys.hZ_eq, Finset.mul_sum]; rfl
        have hmb := (multinomial_bounds (Finset.univ : Finset (B.Alt σ)) hmσ_pos
          (fun z => mult * sys.C_sig σ * sys.N_alt σ z)
          (by rw [← Finset.mul_sum]; rfl) (fun _ _ => Finset.mem_univ _)).2
        have hratio : ∀ z : B.Alt σ,
            (((mult * sys.C_sig σ * sys.N_alt σ z : ℕ) : ℝ) / (mσ : ℝ)) =
            ((sys.N_alt σ z : ℝ) / (B.sigV σ : ℝ)) := by
          intro z
          have hmult_ne : (mult : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmult.ne'
          have hC_ne : (sys.C_sig σ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (sys.hC_pos σ hσ).ne'
          dsimp [mσ]
          push_cast
          field_simp
        simp_rw [hratio] at hmb
        -- Factor out `((B.sigV σ : ℝ) / sys.G6) ^ mσ`!
        have hV_pos : (0 : ℝ) < (B.sigV σ : ℝ) := Nat.cast_pos.mpr (sys.hV_pos σ hσ)
        have hsplit_prod : (∏ z : B.Alt σ, ((sys.N_alt σ z : ℝ) / sys.G6) ^ (mult * sys.C_sig σ * sys.N_alt σ z)) =
            ((B.sigV σ : ℝ) / sys.G6) ^ mσ *
            (∏ z : B.Alt σ, ((sys.N_alt σ z : ℝ) / (B.sigV σ : ℝ)) ^ (mult * sys.C_sig σ * sys.N_alt σ z)) := by
          have hmσ_sum : mσ = ∑ z : B.Alt σ, mult * sys.C_sig σ * sys.N_alt σ z := by
            dsimp [mσ]; rw [← Finset.mul_sum]; rfl
          rw [hmσ_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun z _ => ?_
          rw [← mul_pow]
          congr 1
          field_simp
        rw [hsplit_prod]
        have hpow_mono : ((mσ + 1 : ℝ) ^ Fintype.card (B.Alt σ)) ≤ ((n + 1 : ℝ) ^ Fintype.card (B.Alt σ)) := by
          exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmσ_le 1) _
        have hcard_u : (Finset.univ : Finset (B.Alt σ)).card = Fintype.card (B.Alt σ) := Finset.card_univ
        rw [hcard_u] at hmb
        have hbase_nn : 0 ≤ ((B.sigV σ : ℝ) / sys.G6) ^ mσ :=
          pow_nonneg (div_nonneg (Nat.cast_nonneg _) sys.hG6_pos.le) _
        have htail_nn : 0 ≤ ((Nat.multinomial Finset.univ (fun z : B.Alt σ => mult * sys.C_sig σ * sys.N_alt σ z) : ℝ) *
            ∏ z : B.Alt σ, ((sys.N_alt σ z : ℝ) / (B.sigV σ : ℝ)) ^ (mult * sys.C_sig σ * sys.N_alt σ z)) :=
          mul_nonneg (Nat.cast_nonneg _)
            (Finset.prod_nonneg fun _ _ => pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)
        calc ((B.sigV σ : ℝ) / sys.G6) ^ mσ
            = ((B.sigV σ : ℝ) / sys.G6) ^ mσ * 1 := (mul_one _).symm
          _ ≤ ((B.sigV σ : ℝ) / sys.G6) ^ mσ *
              (((mσ + 1 : ℝ) ^ Fintype.card (B.Alt σ)) *
               ((Nat.multinomial Finset.univ (fun z : B.Alt σ => mult * sys.C_sig σ * sys.N_alt σ z) : ℝ) *
                ∏ z : B.Alt σ, ((sys.N_alt σ z : ℝ) / (B.sigV σ : ℝ)) ^ (mult * sys.C_sig σ * sys.N_alt σ z))) := by
              exact mul_le_mul_of_nonneg_left hmb hbase_nn
          _ ≤ ((B.sigV σ : ℝ) / sys.G6) ^ mσ *
              (((n + 1 : ℝ) ^ Fintype.card (B.Alt σ)) *
               ((Nat.multinomial Finset.univ (fun z : B.Alt σ => mult * sys.C_sig σ * sys.N_alt σ z) : ℝ) *
                ∏ z : B.Alt σ, ((sys.N_alt σ z : ℝ) / (B.sigV σ : ℝ)) ^ (mult * sys.C_sig σ * sys.N_alt σ z))) := by
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_mono htail_nn) hbase_nn
          _ = _ := by ring

end C9aShannon
