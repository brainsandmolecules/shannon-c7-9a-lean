module

public import C9a.BlocksProof
public import C9a.AggKernelShapes0
public import C9a.AggKernelShapes1
public import C9a.AggKernelShapes2
public import C9a.AggKernelShapes3
public import C9a.AggKernelBlocks0
public import C9a.AggKernelBlocks1
public import C9a.AggKernelBlocks2
public import C9a.AggKernelBlocks3
public import C9a.AggKernelBlocks4
public import C9a.AggKernelReq
public import C9a.AggKernelList0
public import C9a.AggKernelList1
public import C9a.AggKernelList2
public import C9a.AggKernelList3
public import C9a.AggKernelList4
public import C9a.AggKernelList5
public import C9a.AggKernelList6
public import C9a.AggKernelList7

@[expose] public section

namespace C9aShannon.Agg

open C9aShannon C9aShannon.FastLookup C9aShannon.PrivDAGData C9aShannon.PrivateDAG
open C9aShannon.JointData C9aShannon.JointCodes C9aShannon.JointEmbed
open C9aShannon.GrammarData C9aShannon.Grammar C9aShannon.BlocksData C9aShannon.Blocks
open C9aShannon.AggData C9aShannon.AggShapeData C9aShannon.AggIndexData C9aShannon.AggKernel

/-!
# Pillar 6: Full v2 Aggregation, `C9aAlt` Lower Bounds, 72-Type Balance & Gain Floor (`C9a/AggregateProof.lean`)

Connects the 6,809 left & 6,155 right verified bilateral block rows (`BlocksProof`), the 107
ordinary + 43 coupled policies & 24 correlated switching mode classes (`JointEmbed`), the
1,045-signature exact integer equilibrium across 72 types (`BilateralBalance`), and all 18
zero-Mathlib kernel shards (`AggKernel*`) to discharge every remaining field of
`CertifiedBilateralSystem` for Constant 9a v2 (`recordBound = 3258852557788651 / 10^15`).
-/

/-! ## 1. Bottom-Up `T8` Lookup Soundness, `vPowData`, & Zero-Mathlib Bridges -/

private lemma pack8_get {α : Type} (defT : T8 α) :
    ∀ (xs : List (T8 α)) (k : ℕ) (hk : k < xs.length),
      ∃ hq : k / 8 < (pack8 defT xs).length,
        t8Child ((pack8 defT xs)[k / 8]'hq) (k % 8) = xs[k]'hk
  | [], _, hk => by simp at hk
  | [_], k, hk => by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; exact ⟨Nat.zero_lt_succ _, rfl⟩
  | [_, _], k, hk => by
    have hk' : k < 2 := by simpa using hk
    interval_cases k <;> exact ⟨Nat.zero_lt_succ _, rfl⟩
  | [_, _, _], k, hk => by
    have hk' : k < 3 := by simpa using hk
    interval_cases k <;> exact ⟨Nat.zero_lt_succ _, rfl⟩
  | [_, _, _, _], k, hk => by
    have hk' : k < 4 := by simpa using hk
    interval_cases k <;> exact ⟨Nat.zero_lt_succ _, rfl⟩
  | [_, _, _, _, _], k, hk => by
    have hk' : k < 5 := by simpa using hk
    interval_cases k <;> exact ⟨Nat.zero_lt_succ _, rfl⟩
  | [_, _, _, _, _, _], k, hk => by
    have hk' : k < 6 := by simpa using hk
    interval_cases k <;> exact ⟨Nat.zero_lt_succ _, rfl⟩
  | [_, _, _, _, _, _, _], k, hk => by
    have hk' : k < 7 := by simpa using hk
    interval_cases k <;> exact ⟨Nat.zero_lt_succ _, rfl⟩
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest, k, hk => by
    by_cases hlt8 : k < 8
    · interval_cases k <;> exact ⟨Nat.zero_lt_succ _, rfl⟩
    · have hkr : k - 8 < rest.length := by simp at hk; omega
      rcases pack8_get defT rest (k - 8) hkr with ⟨hq, heq⟩
      have hdiv : k / 8 = (k - 8) / 8 + 1 := by omega
      have hmod : k % 8 = (k - 8) % 8 := by omega
      refine ⟨by simp only [pack8, List.length_cons, hdiv]; omega, ?_⟩
      simp only [pack8, hdiv, hmod, List.getElem_cons_succ]
      rw [heq]
      have hidx : (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest)[k]'hk =
          rest[k - 8]'hkr := by
        match k, hk, hlt8, hkr with
        | n + 8, _, _, _ => rfl
      exact hidx.symm

lemma b8Get3_b8OfList3 {α : Type} [Inhabited α] (defVal : α) (xs : List α)
    (hle : xs.length ≤ 512) (j : ℕ) (hj : j < xs.length) :
    b8Get3 defVal (b8OfList3 defVal xs) j = xs[j]! := by
  let d0 := T8.leaf defVal
  let l0 := xs.map T8.leaf
  let l1 := pack8 d0 l0
  let d1 := T8.node d0 d0 d0 d0 d0 d0 d0 d0
  let l2 := pack8 d1 l1
  let d2 := T8.node d1 d1 d1 d1 d1 d1 d1 d1
  let l3 := pack8 d2 l2
  rcases pack8_get d0 l0 j (by simp [l0]; exact hj) with ⟨h1, e1⟩
  rcases pack8_get d1 l1 (j / 8) h1 with ⟨h2, e2⟩
  rcases pack8_get d2 l2 (j / 8 / 8) h2 with ⟨h3, e3⟩
  have hq3 : j / 8 / 8 / 8 = 0 := by omega
  have hm3 : j / 8 / 8 % 8 = j / 64 := by omega
  have hm2 : j / 8 % 8 = (j % 64) / 8 := by omega
  have hm1 : j % 8 = (j % 64) % 8 := by omega
  have hdiv_rfl : ∀ a b : ℕ, Nat.div a b = a / b := fun _ _ => rfl
  have hmod_rfl : ∀ a b : ℕ, Nat.mod a b = a % b := fun _ _ => rfl
  unfold b8OfList3
  change b8Get3 defVal (match l3 with | t :: _ => t | [] => d2) j = xs[j]!
  cases hl3 : l3 with
  | nil =>
    have h3' : j / 8 / 8 / 8 < l3.length := h3
    rw [hl3] at h3'; simp at h3'
  | cons root tl =>
    simp only [b8Get3, hdiv_rfl, hmod_rfl]
    have hroot : t8Child root (j / 64) = l2[j / 8 / 8]'h2 := by
      rw [← hm3]
      have e3' : t8Child (l3[0]'(by rw [hl3]; exact Nat.zero_lt_succ _)) (j / 8 / 8 % 8) = l2[j / 8 / 8]'h2 := by
        simpa [hq3] using e3
      simpa [hl3] using e3'
    rw [hroot, ← hm2, e2, ← hm1, e1]
    simp [l0, t8Leaf, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]

lemma b8Get4_b8OfList4 {α : Type} [Inhabited α] (defVal : α) (xs : List α)
    (hle : xs.length ≤ 4096) (j : ℕ) (hj : j < xs.length) :
    b8Get4 defVal (b8OfList4 defVal xs) j = xs[j]! := by
  let d0 := T8.leaf defVal
  let l0 := xs.map T8.leaf
  let l1 := pack8 d0 l0
  let d1 := T8.node d0 d0 d0 d0 d0 d0 d0 d0
  let l2 := pack8 d1 l1
  let d2 := T8.node d1 d1 d1 d1 d1 d1 d1 d1
  let l3 := pack8 d2 l2
  let d3 := T8.node d2 d2 d2 d2 d2 d2 d2 d2
  let l4 := pack8 d3 l3
  rcases pack8_get d0 l0 j (by simp [l0]; exact hj) with ⟨h1, e1⟩
  rcases pack8_get d1 l1 (j / 8) h1 with ⟨h2, e2⟩
  rcases pack8_get d2 l2 (j / 8 / 8) h2 with ⟨h3, e3⟩
  rcases pack8_get d3 l3 (j / 8 / 8 / 8) h3 with ⟨h4, e4⟩
  have hq4 : j / 8 / 8 / 8 / 8 = 0 := by omega
  have hm4 : j / 8 / 8 / 8 % 8 = j / 512 := by omega
  have hm3 : j / 8 / 8 % 8 = (j % 512) / 64 := by omega
  have hm2 : j / 8 % 8 = ((j % 512) % 64) / 8 := by omega
  have hm1 : j % 8 = ((j % 512) % 64) % 8 := by omega
  have hdiv_rfl : ∀ a b : ℕ, Nat.div a b = a / b := fun _ _ => rfl
  have hmod_rfl : ∀ a b : ℕ, Nat.mod a b = a % b := fun _ _ => rfl
  unfold b8OfList4
  change b8Get4 defVal (match l4 with | t :: _ => t | [] => d3) j = xs[j]!
  cases hl4 : l4 with
  | nil =>
    have h4' : j / 8 / 8 / 8 / 8 < l4.length := h4
    rw [hl4] at h4'; simp at h4'
  | cons root tl =>
    simp only [b8Get4, hdiv_rfl, hmod_rfl]
    have hroot : t8Child root (j / 512) = l3[j / 8 / 8 / 8]'h3 := by
      rw [← hm4]
      have e4' : t8Child (l4[0]'(by rw [hl4]; exact Nat.zero_lt_succ _)) (j / 8 / 8 / 8 % 8) = l3[j / 8 / 8 / 8]'h3 := by
        simpa [hq4] using e4
      simpa [hl4] using e4'
    rw [hroot, ← hm3, e3, ← hm2, e2, ← hm1, e1]
    simp [l0, t8Leaf, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]

lemma wtPolyFast_eq {p : Poly} (hp : p.all (fun x => decide (x.1 < 70)) = true) :
    wtPolyFast vPowData p = wtPoly p := by
  unfold wtPolyFast wtPoly
  congr 1
  induction p with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨d, c⟩
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    simp only [wtPolyFastSum, wtPolySum, vPowData_eq ⟨d, hp.1⟩, ih hp.2]

private lemma seedXPowHistB_eq : ∀ n : ℕ, seedXPowHistB n = seedXPowHist n
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by unfold seedXPowHistB seedXPowHist; rw [seedXPowHistB_eq (m + 1)]

private lemma addRolePolyB_eq (roles : List (Option Bool)) (p : Poly) :
    ∀ l, addRolePolyB roles p l = addRolePoly roles p l
  | [] => rfl
  | (r, q) :: rest => by
    unfold addRolePolyB addRolePoly
    split_ifs
    · rfl
    · exact congrArg ((r, q) :: ·) (addRolePolyB_eq roles p rest)

private lemma entryRolePolysB_eq (k : Int) (o : Option ℕ) :
    entryRolePolysB k o = entryRolePolys k o := by
  unfold entryRolePolysB entryRolePolys
  split_ifs <;> cases o <;> rfl

private lemma rowRolePolysB_eq : ∀ ps, rowRolePolysB ps = rowRolePolys ps
  | [] => rfl
  | (k, o) :: rest => by
    unfold rowRolePolysB rowRolePolys
    dsimp +zetaHave
    rw [entryRolePolysB_eq, rowRolePolysB_eq rest]
    congr 1; funext x acc; congr 1; funext y acc2
    exact addRolePolyB_eq _ _ _

private lemma computeShapeTableB_eq (s : ℕ) :
    computeShapeTableB s = computeShapeTable s := by
  unfold computeShapeTableB computeShapeTable rowsetForShapeB rowsetForShape
  dsimp +zetaHave
  generalize jointShapes[s]! = sh
  split_ifs
  · rfl
  · rfl
  · rfl
  · rw [seedXPowHistB_eq]
  · congr 1; funext r acc
    rw [rowRolePolysB_eq]
    congr 1; funext y acc2
    exact addRolePolyB_eq _ _ _

lemma shapeTablesData_eq (s : ℕ) (hs : s < numJointShapes) :
    allShapeTables[s]! = getShapeTableFast s := by
  rw [allShapeTables_getElem! s hs, ← computeShapeTableB_eq s]
  unfold numJointShapes at hs
  by_cases h0 : s < 96
  · exact beq_iff_eq.mp (List.all_eq_true.mp shapeTablesData_eq_0 s (List.mem_range.mpr h0))
  · by_cases h1 : s < 192
    · have h := List.all_eq_true.mp shapeTablesData_eq_1 (s - 96) (List.mem_range.mpr (by omega))
      dsimp only at h; rw [show s - 96 + 96 = s by omega] at h; exact beq_iff_eq.mp h
    · by_cases h2 : s < 288
      · have h := List.all_eq_true.mp shapeTablesData_eq_2 (s - 192) (List.mem_range.mpr (by omega))
        dsimp only at h; rw [show s - 192 + 192 = s by omega] at h; exact beq_iff_eq.mp h
      · have h := List.all_eq_true.mp shapeTablesData_eq_3 (s - 288) (List.mem_range.mpr (by omega))
        dsimp only at h; rw [show s - 288 + 288 = s by omega] at h; exact beq_iff_eq.mp h

lemma allShapeTables_deg_lt_70 :
    (List.range numJointShapes).all (fun s =>
      (allShapeTables[s]!).all fun (_, p) => p.all fun x => decide (x.1 < 70)) = true := by
  rw [List.all_eq_true]
  intro s hs
  have hlt : s < numJointShapes := List.mem_range.mp hs
  rw [shapeTablesData_eq s hlt]
  unfold numJointShapes at hlt
  by_cases h0 : s < 96
  · exact List.all_eq_true.mp shapeTablesData_deg_lt_70_0 s (List.mem_range.mpr h0)
  · by_cases h1 : s < 192
    · have h := List.all_eq_true.mp shapeTablesData_deg_lt_70_1 (s - 96) (List.mem_range.mpr (by omega))
      dsimp only at h; rwa [show s - 96 + 96 = s by omega] at h
    · by_cases h2 : s < 288
      · have h := List.all_eq_true.mp shapeTablesData_deg_lt_70_2 (s - 192) (List.mem_range.mpr (by omega))
        dsimp only at h; rwa [show s - 192 + 192 = s by omega] at h
      · have h := List.all_eq_true.mp shapeTablesData_deg_lt_70_3 (s - 288) (List.mem_range.mpr (by omega))
        dsimp only at h; rwa [show s - 288 + 288 = s by omega] at h

private lemma isPubPoolEntryB_eq (e : Int) : isPubPoolEntryB e = isPubPoolEntry e := rfl

private lemma poolOfEntry_val {e : Int} (he : isPubPoolEntry e = true) :
    (poolOfEntry e).val = poolOfEntryNat e := by
  unfold isPubPoolEntry at he
  rw [decide_eq_true_eq] at he
  unfold poolOfEntry poolOfEntryNat
  rcases he with ⟨h1, h18⟩ | ⟨h101, h118⟩
  · have hv : e.toNat - 1 < 36 := by omega
    simp only [h18, ↓reduceIte, hv, ↓reduceDIte]
  · have hn18 : ¬ (e ≤ 18) := by omega
    have hv : e.toNat - 83 < 36 := by omega
    simp only [hn18, ↓reduceIte, hv, ↓reduceDIte]

private lemma isSupPolB_eq (g : Pol) : isSupPolB g.val = c9aIsSupPol g := rfl
private lemma supProbNumB_eq (g : Pol) (k : Pool) : supProbNumB g.val k.val = supProbNum g k := rfl

private theorem modeClasses_meta_ok :
    (modeClasses.size == numModeClasses) &&
    (List.finRange numModeClasses).all (fun c =>
      let mc := modeClasses[c.val]!
      decide (mc.partnerPol < numPolicies) &&
      mc.pairs.all fun (pk, pl, _) => decide (pk < 36) && decide (pl < 36)) = true := by
  decide +kernel

private lemma modeClasses_size_eq : modeClasses.size = numModeClasses := by
  have h := modeClasses_meta_ok; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1

private lemma modePartnerPolB_eq (c : C9aModeClass) :
    modePartnerPolB c.val = (c9aModePartner c).val := by
  have hsz := modeClasses_size_eq
  have hlt : c.val < modeClasses.size := by omega
  have hm := modeClasses_meta_ok
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hm
  have hpol : (modeClasses[c.val]!).partnerPol < numPolicies := (hm.2 c (List.mem_finRange c)).1
  have h192 : (modeClasses[c.val]!).partnerPol < 192 := by unfold numPolicies at hpol; omega
  unfold modePartnerPolB c9aModePartner
  rw [dite_eq_left_of_eq_true (eq_true hlt), dite_eq_left_of_eq_true (eq_true h192)]
  dsimp only
  rw [getElem!_pos modeClasses c.val hlt]

private lemma modePartnerPolB_lt (c : C9aModeClass) : modePartnerPolB c.val < numPolicies := by
  have hsz := modeClasses_size_eq
  have hlt : c.val < modeClasses.size := by omega
  have hm := modeClasses_meta_ok
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hm
  have hpol : (modeClasses[c.val]!).partnerPol < numPolicies := (hm.2 c (List.mem_finRange c)).1
  unfold modePartnerPolB; rw [dite_eq_left_of_eq_true (eq_true hlt)]
  rwa [← getElem!_pos modeClasses c.val hlt]

private lemma modeProbNumB_eq (c : C9aModeClass) (k l : Pool) :
    modeProbNumB c.val k.val l.val = modeProbNum c k l := by
  have hsz := modeClasses_size_eq
  have hlt : c.val < modeClasses.size := by omega
  unfold modeProbNumB modeProbNum
  rw [dite_eq_left_of_eq_true (eq_true hlt), getElem!_pos modeClasses c.val hlt]

private lemma foldl_cond_add_eq {α : Type} (p : α → Bool) (v : α → ℕ) :
    ∀ (l : List α) (a : ℕ),
      l.foldl (fun acc x => if p x then acc + v x else acc) a =
      a + (l.map fun x => if p x then v x else 0).sum
  | [], a => by simp
  | x :: xs, a => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    cases p x <;> simp only [Bool.false_eq_true, ↓reduceIte, foldl_cond_add_eq p v xs] <;> omega

private lemma foldl_pairs_rowSum_eq (k : Pool) (ps : List (ℕ × ℕ × ℕ))
    (hps' : ∀ p ∈ ps, p.2.1 < 36) :
    ps.foldl (fun acc p => if p.1 == k.val then acc + p.2.2 else acc) 0 =
    ∑ l : Pool, ps.foldl (fun acc p => if (p.1 == k.val && p.2.1 == l.val) then acc + p.2.2 else acc) 0 := by
  rw [foldl_cond_add_eq (fun p : ℕ × ℕ × ℕ => p.1 == k.val) (fun p => p.2.2) ps 0, Nat.zero_add]
  have h2 : ∀ l : Pool,
      ps.foldl (fun acc p => if (p.1 == k.val && p.2.1 == l.val) then acc + p.2.2 else acc) 0 =
      (ps.map fun p => if (p.1 == k.val && p.2.1 == l.val) then p.2.2 else 0).sum := fun l => by
    rw [foldl_cond_add_eq (fun p : ℕ × ℕ × ℕ => p.1 == k.val && p.2.1 == l.val) (fun p => p.2.2) ps 0, Nat.zero_add]
  simp_rw [h2]
  clear h2
  induction ps with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    rw [ih (fun p hp => hps' p (List.mem_cons_of_mem _ hp))]
    apply congrArg (· + _)
    have hpl : q.2.1 < 36 := hps' q List.mem_cons_self
    by_cases hpk : q.1 == k.val
    · simp only [hpk, Bool.true_and, ↓reduceIte]
      rw [Finset.sum_eq_single (⟨q.2.1, hpl⟩ : Pool)]
      · simp
      · intro l _ hne
        have hne' : (q.2.1 == l.val) = false := beq_false_of_ne fun e => hne (Fin.ext e.symm)
        simp [hne']
      · intro hni; exact absurd (Finset.mem_univ _) hni
    · simp [hpk]

private lemma foldl_pairs_total_eq (ps : List (ℕ × ℕ × ℕ)) (hps' : ∀ p ∈ ps, p.1 < 36) :
    ps.foldl (fun acc p => acc + p.2.2) 0 =
    ∑ k : Pool, ps.foldl (fun acc p => if p.1 == k.val then acc + p.2.2 else acc) 0 := by
  have h1 : ∀ (qs : List (ℕ × ℕ × ℕ)) (a : ℕ),
      qs.foldl (fun acc p => acc + p.2.2) a = a + (qs.map fun p => p.2.2).sum := by
    intro qs; induction qs with
    | nil => intro a; simp
    | cons q qs ih => intro a; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  rw [h1 ps 0, Nat.zero_add]
  have h2 : ∀ k : Pool,
      ps.foldl (fun acc p => if p.1 == k.val then acc + p.2.2 else acc) 0 =
      (ps.map fun p => if p.1 == k.val then p.2.2 else 0).sum := fun k => by
    rw [foldl_cond_add_eq (fun p : ℕ × ℕ × ℕ => p.1 == k.val) (fun p => p.2.2) ps 0, Nat.zero_add]
  simp_rw [h2]
  clear h1 h2
  induction ps with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    rw [ih (fun p hp => hps' p (List.mem_cons_of_mem _ hp))]
    apply congrArg (· + _)
    have hpk : q.1 < 36 := hps' q List.mem_cons_self
    rw [Finset.sum_eq_single (⟨q.1, hpk⟩ : Pool)]
    · simp
    · intro k _ hne
      have hne' : (q.1 == k.val) = false := beq_false_of_ne fun e => hne (Fin.ext e.symm)
      simp [hne']
    · intro hni; exact absurd (Finset.mem_univ _) hni

private lemma modeRowSumNumB_eq (c : C9aModeClass) (k : Pool) :
    modeRowSumNumB c.val k.val = ∑ l : Pool, modeProbNum c k l := by
  have hsz := modeClasses_size_eq
  have hlt : c.val < modeClasses.size := by omega
  have hm := modeClasses_meta_ok
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hm
  have hps : ∀ p ∈ (modeClasses[c.val]!).pairs, p.1 < 36 ∧ p.2.1 < 36 := (hm.2 c (List.mem_finRange c)).2
  unfold modeRowSumNumB modeProbNum
  rw [dite_eq_left_of_eq_true (eq_true hlt), ← getElem!_pos modeClasses c.val hlt]
  exact foldl_pairs_rowSum_eq k (modeClasses[c.val]!).pairs fun p hp => (hps p hp).2

private lemma modeTotalNumB_eq (c : C9aModeClass) :
    modeTotalNumB c.val = ∑ k : Pool, ∑ l : Pool, modeProbNum c k l := by
  have hsz := modeClasses_size_eq
  have hlt : c.val < modeClasses.size := by omega
  have hm := modeClasses_meta_ok
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hm
  have hps : ∀ p ∈ (modeClasses[c.val]!).pairs, p.1 < 36 ∧ p.2.1 < 36 := (hm.2 c (List.mem_finRange c)).2
  simp_rw [← modeRowSumNumB_eq c]
  unfold modeTotalNumB modeRowSumNumB
  rw [dite_eq_left_of_eq_true (eq_true hlt)]
  simp_rw [dite_eq_left_of_eq_true (eq_true hlt)]
  rw [← getElem!_pos modeClasses c.val hlt]
  exact foldl_pairs_total_eq (modeClasses[c.val]!).pairs fun p hp => (hps p hp).1

private lemma descParIndicesB_eq (d : ReqDesc) :
    descParIndicesB d.entries d.isCoupled d.posJ d.posK = descParIndices d := rfl

private lemma descKindOfRolesB_eq (d : ReqDesc) (rs : List (Option Bool)) :
    descKindOfRolesB d.isCoupled d.posJ d.posK rs = (descKindOfRoles d rs).val := by
  unfold descKindOfRolesB descKindOfRoles
  cases d.isCoupled
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases rs[d.posJ]! with
    | none => rfl
    | some b1 =>
      cases b1 with
      | false => rfl
      | true =>
        cases rs[d.posK]! with
        | none => rfl
        | some b2 => cases b2 <;> rfl

/-! ## 2. 72-Type / Signature Bijection (`Pool := Fin 36`) -/

def idxOfTyp (s : Typ) : ℕ := 2 * s.1.val + (if s.2 then 1 else 0)

def typOfIdx (t : ℕ) : Typ :=
  (⟨(t / 2) % 36, Nat.mod_lt _ (by omega)⟩, t % 2 == 1)

lemma idxOfTyp_lt (s : Typ) : idxOfTyp s < 72 := by
  unfold idxOfTyp; cases s.2 <;> have := s.1.isLt <;> simp <;> omega

lemma typOfIdx_idxOfTyp (s : Typ) : typOfIdx (idxOfTyp s) = s := by
  rcases s with ⟨⟨k, hk⟩, b⟩
  unfold typOfIdx idxOfTyp
  cases b <;> ext <;> simp <;> omega

lemma idxOfTyp_typOfIdx {t : ℕ} (ht : t < 72) : idxOfTyp (typOfIdx t) = t := by
  unfold idxOfTyp typOfIdx
  by_cases h : t % 2 = 1 <;> simp [h] <;> omega

lemma idxOfTyp_inj {s₁ s₂ : Typ} (h : idxOfTyp s₁ = idxOfTyp s₂) : s₁ = s₂ := by
  have := congrArg typOfIdx h
  rwa [typOfIdx_idxOfTyp, typOfIdx_idxOfTyp] at this

def sigToNatList (σ : Sig18) : List ℕ :=
  (sigToList σ).map idxOfTyp

def natListToSig : List ℕ → Sig18
  | [] => none
  | [t] => some (typOfIdx t, none)
  | [t1, t2] => some (typOfIdx t1, some (typOfIdx t2))
  | _ => none

lemma natListToSig_sigToNatList (σ : Sig18) : natListToSig (sigToNatList σ) = σ := by
  rcases σ with _ | ⟨s₁, _ | s₂⟩ <;>
    simp [sigToNatList, sigToList, natListToSig, typOfIdx_idxOfTyp]

lemma sigToNatList_natListToSig {l : List ℕ} (hlen : l.length ≤ 2) (hb : ∀ t ∈ l, t < 72) :
    sigToNatList (natListToSig l) = l := by
  match l with
  | [] => rfl
  | [t] =>
    simp [natListToSig, sigToNatList, sigToList, idxOfTyp_typOfIdx (hb t List.mem_cons_self)]
  | [t1, t2] =>
    simp [natListToSig, sigToNatList, sigToList,
      idxOfTyp_typOfIdx (hb t1 List.mem_cons_self),
      idxOfTyp_typOfIdx (hb t2 (List.mem_cons_of_mem _ List.mem_cons_self))]
  | _ :: _ :: _ :: _ => simp at hlen

lemma sigMult_eq_count (σ : Sig18) (s : Typ) :
    sigMult σ s = (sigToNatList σ).count (idxOfTyp s) := by
  unfold sigMult sigToNatList
  have aux : ∀ l : List Typ, l.count s = (l.map idxOfTyp).count (idxOfTyp s) := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.count_cons, ih]
      by_cases h : x = s
      · subst h; simp
      · have hne : idxOfTyp x ≠ idxOfTyp s := fun e => h (idxOfTyp_inj e)
        simp [beq_false_of_ne h, beq_false_of_ne hne]
  exact aux (sigToList σ)

/-! ## 3. Bitmask Partition, Kronecker Substitution, & Left/Right Bin Verification -/

private lemma foldl_or_shift_testBit (l : List ℕ) (acc i : ℕ) :
    (l.foldl (fun m x => m ||| (1 <<< x)) acc).testBit i = (acc.testBit i || decide (i ∈ l)) := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, Nat.testBit_shiftLeft, List.mem_cons]
    have hx : (decide (x ≤ i) && (1 : ℕ).testBit (i - x)) = decide (i = x) := by
      by_cases h : i = x
      · subst h; simp
      · have hfalse : decide (i = x) = false := decide_eq_false h
        rw [hfalse]
        by_cases hle : x ≤ i
        · simp only [hle, decide_true, Bool.true_and]
          have hne0 : i - x ≠ 0 := by omega
          exact Bool.eq_false_iff.mpr fun ht => hne0 (Nat.testBit_one_eq_true_iff_self_eq_zero.mp ht)
        · simp [hle]
    rw [hx]
    by_cases h1 : i = x <;> by_cases h2 : i ∈ xs <;> cases acc.testBit i <;> simp [h1, h2]

private lemma one_shiftLeft_sub_one_testBit (n i : ℕ) (hi : i < n) :
    ((1 <<< n) - 1).testBit i = true := by
  have hpow : (1 : ℕ) <<< n = 2 ^ n := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hpow, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hi

private lemma nodup_of_toFinset_card_eq {α : Type*} [DecidableEq α] :
    ∀ l : List α, l.toFinset.card = l.length → l.Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons x xs ih =>
    intro hcard
    simp only [List.toFinset_cons, List.length_cons] at hcard
    by_cases hx : x ∈ xs.toFinset
    · rw [Finset.insert_eq_of_mem hx] at hcard
      have hle := List.toFinset_card_le xs
      omega
    · rw [Finset.card_insert_of_notMem hx] at hcard
      exact List.nodup_cons.mpr ⟨fun hm => hx (List.mem_toFinset.mpr hm), ih (by omega)⟩

private lemma bitmask_partition_sound {l : List ℕ} {n : ℕ}
    (hlen : l.length = n)
    (hmask : l.foldl (fun m x => m ||| (1 <<< x)) 0 = (1 <<< n) - 1) :
    l.Nodup ∧ ∀ i < n, i ∈ l := by
  have hmem : ∀ i < n, i ∈ l := by
    intro i hi
    have htb := congrArg (fun m => Nat.testBit m i) hmask
    rw [foldl_or_shift_testBit, Nat.zero_testBit, Bool.false_or,
        one_shiftLeft_sub_one_testBit n i hi, decide_eq_true_eq] at htb
    exact htb
  refine ⟨?_, hmem⟩
  apply nodup_of_toFinset_card_eq
  have hsub : (List.range n).toFinset ⊆ l.toFinset := by
    intro i hi
    exact List.mem_toFinset.mpr (hmem i (List.mem_range.mp (List.mem_toFinset.mp hi)))
  have hge : n ≤ l.toFinset.card := by
    have hr := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup List.nodup_range, List.length_range] at hr
  have hle := List.toFinset_card_le l
  omega

lemma nodupB_sound {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List α}, nodupB l = true → l.Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons x xs ih =>
    intro h
    unfold nodupB at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at h
    exact List.nodup_cons.mpr ⟨fun hm => h.1 x hm (beq_self_eq_true x), ih h.2⟩

def toSupSrcRole (p : ℕ × ℕ) : SupSrc C9aModeClass × Role :=
  (toSupSrc p.1, p.2 == 1)

def toPolKind (p : ℕ × ℕ) : Pol × Fin 3 :=
  (⟨p.1 % 192, Nat.mod_lt _ (by omega)⟩, ⟨p.2 % 3, Nat.mod_lt _ (by omega)⟩)

def binMC (lb : LeftBin) : ModeCond C9aModeClass := toModeCond lb.modeKind
def binS (lb : LeftBin) : List (SupSrc C9aModeClass × Role) := lb.supKey.map toSupSrcRole
def binT (lb : LeftBin) : List (Pol × Fin 3) := lb.reqKey.map toPolKind
def binT' (rb : RightBin) : List (Pol × Fin 3) := rb.reqKey.map toPolKind

private lemma blockBins_ok (b : Fin 5) : checkBlockBins b.val = true := by
  fin_cases b
  · exact blockBins_ok_0
  · exact blockBins_ok_1
  · exact blockBins_ok_2
  · exact blockBins_ok_3
  · exact blockBins_ok_4

private lemma toModeCond_inj {m₁ m₂ : ℕ}
    (h1 : m₁ ≤ 2 * numModeClasses) (h2 : m₂ ≤ 2 * numModeClasses)
    (heq : toModeCond m₁ = toModeCond m₂) : m₁ = m₂ := by
  unfold toModeCond at heq
  by_cases hz1 : m₁ = 0 <;> by_cases hz2 : m₂ = 0
  · omega
  · have hf2 : (m₂ == 0) = false := beq_false_of_ne hz2
    simp only [hz1, beq_self_eq_true, ↓reduceIte, hf2, Bool.false_eq_true] at heq
    split_ifs at heq
  · have hf1 : (m₁ == 0) = false := beq_false_of_ne hz1
    simp only [hz2, beq_self_eq_true, ↓reduceIte, hf1, Bool.false_eq_true] at heq
    split_ifs at heq
  · have hf1 : (m₁ == 0) = false := beq_false_of_ne hz1
    have hf2 : (m₂ == 0) = false := beq_false_of_ne hz2
    simp only [hf1, hf2, Bool.false_eq_true, ↓reduceIte] at heq
    have hd1 : (m₁ - 1) / 2 < numModeClasses := by unfold numModeClasses at h1 ⊢; omega
    have hd2 : (m₂ - 1) / 2 < numModeClasses := by unfold numModeClasses at h2 ⊢; omega
    by_cases hp1 : (m₁ - 1) % 2 = 0 <;> by_cases hp2 : (m₂ - 1) % 2 = 0
    · simp only [hp1, hp2, beq_self_eq_true, ↓reduceIte, ModeCond.off.injEq, Fin.mk.injEq] at heq
      rw [Nat.mod_eq_of_lt hd1, Nat.mod_eq_of_lt hd2] at heq; omega
    · have hpf2 : ((m₂ - 1) % 2 == 0) = false := beq_false_of_ne hp2
      simp only [hp1, beq_self_eq_true, hpf2, Bool.false_eq_true, ↓reduceIte] at heq; cases heq
    · have hpf1 : ((m₁ - 1) % 2 == 0) = false := beq_false_of_ne hp1
      simp only [hp2, beq_self_eq_true, hpf1, Bool.false_eq_true, ↓reduceIte] at heq; cases heq
    · have hpf1 : ((m₁ - 1) % 2 == 0) = false := beq_false_of_ne hp1
      have hpf2 : ((m₂ - 1) % 2 == 0) = false := beq_false_of_ne hp2
      simp only [hpf1, hpf2, Bool.false_eq_true, ↓reduceIte, ModeCond.on.injEq, Fin.mk.injEq] at heq
      rw [Nat.mod_eq_of_lt hd1, Nat.mod_eq_of_lt hd2] at heq; omega

private lemma toSupSrcRole_inj {p q : ℕ × ℕ}
    (hp : (p.1 < 192 ∨ (192 ≤ p.1 ∧ p.1 < 192 + numModeClasses)) ∧ p.2 < 2)
    (hq : (q.1 < 192 ∨ (192 ≤ q.1 ∧ q.1 < 192 + numModeClasses)) ∧ q.2 < 2)
    (heq : toSupSrcRole p = toSupSrcRole q) : p = q := by
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  simp only [toSupSrcRole, Prod.mk.injEq] at heq
  have h1 : p1 = q1 := by
    have hs := heq.1
    unfold toSupSrc at hs
    rcases hp.1 with hp1 | ⟨hp1a, hp1b⟩ <;> rcases hq.1 with hq1 | ⟨hq1a, hq1b⟩
    · simp only [hp1, hq1, ↓reduceDIte, Sum.inl.injEq, Fin.mk.injEq] at hs; exact hs
    · have hnq : ¬ q1 < 192 := by omega
      simp only [hp1, hnq, ↓reduceDIte] at hs; cases hs
    · have hnp : ¬ p1 < 192 := by omega
      simp only [hnp, hq1, ↓reduceDIte] at hs; cases hs
    · have hnp : ¬ p1 < 192 := by omega
      have hnq : ¬ q1 < 192 := by omega
      simp only [hnp, hnq, ↓reduceDIte, Sum.inr.injEq, Fin.mk.injEq] at hs
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hs; omega
  have h2 : p2 = q2 := by
    have hb := heq.2; have hp2 := hp.2; have hq2 := hq.2
    interval_cases p2 <;> interval_cases q2 <;> simp at hb ⊢
  subst h1; subst h2; rfl

private lemma toPolKind_inj {p q : ℕ × ℕ} (hp : p.1 < 192 ∧ p.2 < 3) (hq : q.1 < 192 ∧ q.2 < 3)
    (heq : toPolKind p = toPolKind q) : p = q := by
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  simp only [toPolKind, Prod.mk.injEq, Fin.mk.injEq] at heq
  have h1 : p1 = q1 := by rw [Nat.mod_eq_of_lt hp.1, Nat.mod_eq_of_lt hq.1] at heq; exact heq.1
  have h2 : p2 = q2 := by rw [Nat.mod_eq_of_lt hp.2, Nat.mod_eq_of_lt hq.2] at heq; exact heq.2
  subst h1; subst h2; rfl

private lemma map_toSupSrcRole_inj {xs ys : List (ℕ × ℕ)}
    (hx : ∀ p ∈ xs, (p.1 < 192 ∨ (192 ≤ p.1 ∧ p.1 < 192 + numModeClasses)) ∧ p.2 < 2)
    (hy : ∀ q ∈ ys, (q.1 < 192 ∨ (192 ≤ q.1 ∧ q.1 < 192 + numModeClasses)) ∧ q.2 < 2)
    (h : xs.map toSupSrcRole = ys.map toSupSrcRole) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [toSupSrcRole_inj (hx x List.mem_cons_self) (hy y List.mem_cons_self) h.1,
          ih (fun p hp => hx p (List.mem_cons_of_mem _ hp))
             (fun q hq => hy q (List.mem_cons_of_mem _ hq)) h.2]

private lemma map_toPolKind_inj {xs ys : List (ℕ × ℕ)}
    (hx : ∀ p ∈ xs, p.1 < 192 ∧ p.2 < 3) (hy : ∀ q ∈ ys, q.1 < 192 ∧ q.2 < 3)
    (h : xs.map toPolKind = ys.map toPolKind) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [toPolKind_inj (hx x List.mem_cons_self) (hy y List.mem_cons_self) h.1,
          ih (fun p hp => hx p (List.mem_cons_of_mem _ hp))
             (fun q hq => hy q (List.mem_cons_of_mem _ hq)) h.2]

private lemma leftBinModeShape_bounds {lb : LeftBin} (h : checkLeftBinModeShape lb = true) :
    lb.modeKind ≤ 2 * numModeClasses ∧
    ∀ p ∈ lb.supKey, (p.1 < 192 ∨ (192 ≤ p.1 ∧ p.1 < 192 + numModeClasses)) ∧ p.2 < 2 := by
  unfold checkLeftBinModeShape at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  by_cases hm0 : lb.modeKind = 0
  · simp only [hm0, beq_self_eq_true, ↓reduceIte, List.all_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h2
    intro p hp; have hpi := h2 p hp
    have h192 : p.1 < 192 := by have := hpi.1.1; unfold numPolicies at this; omega
    exact ⟨Or.inl h192, hpi.2⟩
  · have hmf : (lb.modeKind == 0) = false := beq_false_of_ne hm0
    simp only [hmf, Bool.false_eq_true, ↓reduceIte] at h2
    have hcid : (lb.modeKind - 1) / 2 < numModeClasses := by unfold numModeClasses at h ⊢; omega
    have hppol : modePartnerPolB ((lb.modeKind - 1) / 2) < 192 := by
      have hltp : modePartnerPolB ((lb.modeKind - 1) / 2) < numPolicies :=
        modePartnerPolB_lt ⟨(lb.modeKind - 1) / 2, hcid⟩
      unfold numPolicies at hltp; omega
    by_cases hev : (lb.modeKind - 1) % 2 == 0
    · simp only [hev, ↓reduceIte] at h2
      cases hsk : lb.supKey with
      | nil => intro _ hp; cases hp
      | cons a rest =>
        cases rest with
        | cons _ _ => rw [hsk] at h2; cases h2
        | nil =>
          rw [hsk] at h2; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
          intro p hp; simp only [List.mem_singleton] at hp; subst hp
          exact ⟨Or.inl (by omega), h2.2⟩
    · have hevf : ((lb.modeKind - 1) % 2 == 0) = false := Bool.eq_false_iff.mpr hev
      simp only [hevf, Bool.false_eq_true, ↓reduceIte] at h2
      cases hsk : lb.supKey with
      | nil => rw [hsk] at h2; cases h2
      | cons a rest =>
        cases rest with
        | nil =>
          rw [hsk] at h2; simp only [Bool.and_eq_true, beq_iff_eq] at h2
          intro p hp; simp only [List.mem_singleton] at hp; subst hp
          exact ⟨Or.inl (by omega), by omega⟩
        | cons b rest2 =>
          cases rest2 with
          | cons _ _ => rw [hsk] at h2; cases h2
          | nil =>
            rw [hsk] at h2; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
            intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · exact ⟨Or.inl (by omega), by omega⟩
            · exact ⟨Or.inr ⟨by omega, by omega⟩, h2.2⟩

/-! ### Kronecker Substitution Soundness (`B = 2^544`) -/

private def polyCoeff (p : Poly) (d : ℕ) : ℕ :=
  p.foldr (fun x acc => if x.1 = d then x.2 + acc else acc) 0

private lemma kroneckerLim_eq : kroneckerLim = 2 ^ kroneckerK := by
  unfold kroneckerLim
  change (1 <<< kroneckerK) = 2 ^ kroneckerK
  rw [Nat.shiftLeft_eq, Nat.one_mul]

private lemma kroneckerLim_pos : 0 < kroneckerLim := by
  rw [kroneckerLim_eq]; exact Nat.two_pow_pos _

private lemma shiftLeft_mul_kronecker (c d : ℕ) :
    Nat.shiftLeft c (Nat.mul d kroneckerK) = c * kroneckerLim ^ d := by
  change c <<< (d * kroneckerK) = c * kroneckerLim ^ d
  rw [Nat.shiftLeft_eq, kroneckerLim_eq, ← pow_mul, Nat.mul_comm d kroneckerK]

private lemma polyEval_eq_sum_polyCoeff (t : ℝ) {p : Poly} {N : ℕ}
    (h : p.all (fun x => decide (x.1 < N)) = true) :
    polyEval t p = ∑ d ∈ Finset.range N, (polyCoeff p d : ℝ) * (t⁻¹) ^ (5 * d) := by
  induction p with
  | nil => simp [polyEval, polyCoeff]
  | cons a rest ih =>
    rcases a with ⟨d0, c0⟩
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [polyEval, ih h.2]
    have hstep : ∀ d, (polyCoeff ((d0, c0) :: rest) d : ℝ) * (t⁻¹) ^ (5 * d) =
        (if d0 = d then (c0 : ℝ) * (t⁻¹) ^ (5 * d) else 0) +
        (polyCoeff rest d : ℝ) * (t⁻¹) ^ (5 * d) := by
      intro d; unfold polyCoeff; simp only [List.foldr_cons]
      split_ifs <;> push_cast <;> ring
    simp_rw [hstep, Finset.sum_add_distrib]
    congr 1
    have hmem : d0 ∈ Finset.range N := Finset.mem_range.mpr h.1
    rw [Finset.sum_eq_single d0]
    · simp
    · intro d _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd hmem hnot

private lemma packPoly_eq_sum_polyCoeff {p : Poly} {N : ℕ}
    (h : p.all (fun x => decide (x.1 < N)) = true) :
    packPoly p = ∑ d ∈ Finset.range N, polyCoeff p d * kroneckerLim ^ d := by
  induction p with
  | nil => simp [packPoly, polyCoeff]
  | cons a rest ih =>
    rcases a with ⟨d0, c0⟩
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    unfold packPoly
    change Nat.shiftLeft c0 (Nat.mul d0 kroneckerK) + packPoly rest = _
    rw [shiftLeft_mul_kronecker, ih h.2]
    have hstep : ∀ d, polyCoeff ((d0, c0) :: rest) d * kroneckerLim ^ d =
        (if d0 = d then c0 * kroneckerLim ^ d else 0) + polyCoeff rest d * kroneckerLim ^ d := by
      intro d; unfold polyCoeff; simp only [List.foldr_cons]
      split_ifs <;> ring
    simp_rw [hstep, Finset.sum_add_distrib]
    congr 1
    have hmem : d0 ∈ Finset.range N := Finset.mem_range.mpr h.1
    rw [Finset.sum_eq_single d0]
    · simp
    · intro d _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd hmem hnot

private lemma polyEval1_eq_sum_polyCoeff {p : Poly} {N : ℕ}
    (h : p.all (fun x => decide (x.1 < N)) = true) :
    polyEval1 p = ∑ d ∈ Finset.range N, polyCoeff p d := by
  induction p with
  | nil => simp [polyEval1, polyCoeff]
  | cons a rest ih =>
    rcases a with ⟨d0, c0⟩
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    unfold polyEval1
    change c0 + polyEval1 rest = _
    rw [ih h.2]
    have hstep : ∀ d, polyCoeff ((d0, c0) :: rest) d =
        (if d0 = d then c0 else 0) + polyCoeff rest d := by
      intro d; unfold polyCoeff; simp only [List.foldr_cons]; split_ifs <;> omega
    simp_rw [hstep, Finset.sum_add_distrib]
    congr 1
    have hmem : d0 ∈ Finset.range N := Finset.mem_range.mpr h.1
    rw [Finset.sum_eq_single d0]
    · simp
    · intro d _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd hmem hnot

private lemma packPoly_addFuel :
    ∀ (k : ℕ) (p q : Poly), p.length + q.length < k →
      packPoly (polyAddFuel k p q) = packPoly p + packPoly q
  | 0, _, _, hk => by omega
  | _ + 1, [], q, _ => by simp [polyAddFuel, packPoly]
  | _ + 1, p, [], _ => by cases p <;> simp [polyAddFuel, packPoly]
  | k + 1, (d1, c1) :: p, (d2, c2) :: q, hk => by
    simp only [List.length_cons] at hk
    unfold polyAddFuel
    by_cases hlt : Nat.blt d1 d2 = true
    · simp only [hlt, ↓reduceIte, packPoly]
      change Nat.shiftLeft c1 (Nat.mul d1 kroneckerK) + packPoly (polyAddFuel k p ((d2, c2) :: q)) = _
      rw [packPoly_addFuel k p ((d2, c2) :: q) (by simp; omega)]
      simp only [packPoly]; change _ = (Nat.shiftLeft c1 (Nat.mul d1 kroneckerK) + packPoly p) + _; omega
    · by_cases hgt : Nat.blt d2 d1 = true
      · simp only [hlt, hgt, Bool.false_eq_true, ↓reduceIte, packPoly]
        change Nat.shiftLeft c2 (Nat.mul d2 kroneckerK) + packPoly (polyAddFuel k ((d1, c1) :: p) q) = _
        rw [packPoly_addFuel k ((d1, c1) :: p) q (by simp; omega)]
        simp only [packPoly]; change _ = _ + (Nat.shiftLeft c2 (Nat.mul d2 kroneckerK) + packPoly q); omega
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
          rw [packPoly_addFuel k p q (by omega)]
          have h0 : Nat.shiftLeft 0 (Nat.mul d1 kroneckerK) = 0 := Nat.zero_shiftLeft _
          simp only [packPoly, h0]
          change packPoly p + packPoly q = (0 + packPoly p) + (0 + packPoly q); omega
        · simp only [hcz, Bool.false_eq_true, ↓reduceIte, packPoly]
          change Nat.shiftLeft (c1 + c2) (Nat.mul d1 kroneckerK) + packPoly (polyAddFuel k p q) =
              (Nat.shiftLeft c1 (Nat.mul d1 kroneckerK) + packPoly p) +
              (Nat.shiftLeft c2 (Nat.mul d1 kroneckerK) + packPoly q)
          rw [packPoly_addFuel k p q (by omega), shiftLeft_mul_kronecker,
              shiftLeft_mul_kronecker, shiftLeft_mul_kronecker]
          ring

private lemma packPoly_add (p q : Poly) : packPoly (polyAdd p q) = packPoly p + packPoly q :=
  packPoly_addFuel (p.length + q.length + 1) p q (by omega)

private lemma packPoly_scale (c : ℕ) (p : Poly) : packPoly (polyScale c p) = c * packPoly p := by
  induction p with
  | nil => simp [polyScale, packPoly]
  | cons a p ih =>
    rcases a with ⟨d, v⟩
    unfold polyScale
    by_cases hc : Nat.beq c 0 = true
    · simp only [hc, ↓reduceIte, packPoly]
      have hc0 : c = 0 := Nat.eq_of_beq_eq_true hc; subst hc0; simp
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, packPoly]
      change Nat.shiftLeft (c * v) (Nat.mul d kroneckerK) + packPoly (polyScale c p) =
          c * (Nat.shiftLeft v (Nat.mul d kroneckerK) + packPoly p)
      rw [ih, shiftLeft_mul_kronecker, shiftLeft_mul_kronecker]; ring

private lemma packPoly_shift (s : ℕ) (p : Poly) :
    packPoly (polyShift s p) = kroneckerLim ^ s * packPoly p := by
  induction p with
  | nil => simp [polyShift, packPoly]
  | cons a p ih =>
    rcases a with ⟨d, v⟩
    simp only [polyShift, packPoly]
    change Nat.shiftLeft v (Nat.mul (d + s) kroneckerK) + packPoly (polyShift s p) =
        kroneckerLim ^ s * (Nat.shiftLeft v (Nat.mul d kroneckerK) + packPoly p)
    rw [ih, shiftLeft_mul_kronecker, shiftLeft_mul_kronecker, pow_add]; ring

private lemma packPoly_mul (p q : Poly) : packPoly (polyMul p q) = packPoly p * packPoly q := by
  induction p with
  | nil => simp [polyMul, packPoly]
  | cons a p ih =>
    rcases a with ⟨d, c⟩
    simp only [polyMul, packPoly_add, packPoly_shift, packPoly_scale, ih, packPoly]
    change kroneckerLim ^ d * (c * packPoly q) + packPoly p * packPoly q =
        (Nat.shiftLeft c (Nat.mul d kroneckerK) + packPoly p) * packPoly q
    rw [shiftLeft_mul_kronecker]; ring

private lemma packPoly_sum (ps : List Poly) : packPoly (polySum ps) = (ps.map packPoly).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [polySum, packPoly_add, ih]

private lemma polyEval1_addFuel :
    ∀ (k : ℕ) (p q : Poly), p.length + q.length < k →
      polyEval1 (polyAddFuel k p q) = polyEval1 p + polyEval1 q
  | 0, _, _, hk => by omega
  | _ + 1, [], q, _ => by simp [polyAddFuel, polyEval1]
  | _ + 1, p, [], _ => by cases p <;> simp [polyAddFuel, polyEval1]
  | k + 1, (d1, c1) :: p, (d2, c2) :: q, hk => by
    simp only [List.length_cons] at hk
    unfold polyAddFuel
    by_cases hlt : Nat.blt d1 d2 = true
    · simp only [hlt, ↓reduceIte, polyEval1]
      change c1 + polyEval1 (polyAddFuel k p ((d2, c2) :: q)) = _
      rw [polyEval1_addFuel k p ((d2, c2) :: q) (by simp; omega)]
      simp only [polyEval1]; change _ = (c1 + polyEval1 p) + _; omega
    · by_cases hgt : Nat.blt d2 d1 = true
      · simp only [hlt, hgt, Bool.false_eq_true, ↓reduceIte, polyEval1]
        change c2 + polyEval1 (polyAddFuel k ((d1, c1) :: p) q) = _
        rw [polyEval1_addFuel k ((d1, c1) :: p) q (by simp; omega)]
        simp only [polyEval1]; change _ = _ + (c2 + polyEval1 q); omega
      · have h1 : ¬ d1 < d2 := fun h => hlt (Nat.blt_eq.mpr h)
        have h2 : ¬ d2 < d1 := fun h => hgt (Nat.blt_eq.mpr h)
        have hdeq : d1 = d2 := by omega
        subst hdeq
        simp only [hlt, Bool.false_eq_true, ↓reduceIte]
        by_cases hcz : Nat.beq (c1 + c2) 0 = true
        · simp only [hcz, ↓reduceIte]
          have hc0 : c1 + c2 = 0 := Nat.eq_of_beq_eq_true hcz
          rw [polyEval1_addFuel k p q (by omega)]
          simp only [polyEval1]; change _ = (c1 + polyEval1 p) + (c2 + polyEval1 q); omega
        · simp only [hcz, Bool.false_eq_true, ↓reduceIte, polyEval1]
          change (c1 + c2) + polyEval1 (polyAddFuel k p q) = _
          rw [polyEval1_addFuel k p q (by omega)]
          change _ = (c1 + polyEval1 p) + (c2 + polyEval1 q); omega

private lemma polyEval1_add (p q : Poly) : polyEval1 (polyAdd p q) = polyEval1 p + polyEval1 q :=
  polyEval1_addFuel (p.length + q.length + 1) p q (by omega)

private lemma polyEval1_scale (c : ℕ) (p : Poly) : polyEval1 (polyScale c p) = c * polyEval1 p := by
  induction p with
  | nil => simp [polyScale, polyEval1]
  | cons a p ih =>
    rcases a with ⟨d, v⟩
    unfold polyScale
    by_cases hc : Nat.beq c 0 = true
    · simp only [hc, ↓reduceIte, polyEval1]
      have hc0 : c = 0 := Nat.eq_of_beq_eq_true hc; subst hc0; simp
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, polyEval1]
      change c * v + polyEval1 (polyScale c p) = c * (v + polyEval1 p)
      rw [ih]; ring

private lemma polyEval1_shift (s : ℕ) (p : Poly) : polyEval1 (polyShift s p) = polyEval1 p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rcases a with ⟨d, v⟩
    simp only [polyShift, polyEval1]; change v + polyEval1 (polyShift s p) = v + polyEval1 p; rw [ih]

private lemma polyEval1_mul (p q : Poly) : polyEval1 (polyMul p q) = polyEval1 p * polyEval1 q := by
  induction p with
  | nil => simp [polyMul, polyEval1]
  | cons a p ih =>
    rcases a with ⟨d, c⟩
    simp only [polyMul, polyEval1_add, polyEval1_shift, polyEval1_scale, ih, polyEval1]
    change c * polyEval1 q + polyEval1 p * polyEval1 q = (c + polyEval1 p) * polyEval1 q; ring

private lemma polyEval1_sum (ps : List Poly) : polyEval1 (polySum ps) = (ps.map polyEval1).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [polySum, polyEval1_add, ih]

private lemma polyAddFuel_all_lt (N : ℕ) :
    ∀ (k : ℕ) (p q : Poly),
      p.all (fun x => decide (x.1 < N)) = true →
      q.all (fun x => decide (x.1 < N)) = true →
      (polyAddFuel k p q).all (fun x => decide (x.1 < N)) = true
  | 0, _, _, _, _ => rfl
  | _ + 1, [], _, _, hq => hq
  | _ + 1, p, [], hp, _ => by cases p <;> exact hp
  | k + 1, (d1, c1) :: p, (d2, c2) :: q, hp, hq => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp hq
    unfold polyAddFuel
    by_cases hlt : Nat.blt d1 d2 = true
    · simp only [hlt, ↓reduceIte, List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hp.1, polyAddFuel_all_lt N k p ((d2, c2) :: q) hp.2 (by simp [hq.1, hq.2])⟩
    · by_cases hgt : Nat.blt d2 d1 = true
      · simp only [hlt, hgt, Bool.false_eq_true, ↓reduceIte, List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hq.1, polyAddFuel_all_lt N k ((d1, c1) :: p) q (by simp [hp.1, hp.2]) hq.2⟩
      · simp only [hlt, hgt, Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · exact polyAddFuel_all_lt N k p q hp.2 hq.2
        · simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hp.1, polyAddFuel_all_lt N k p q hp.2 hq.2⟩

private lemma polyAdd_all_lt {N : ℕ} {p q : Poly}
    (hp : p.all (fun x => decide (x.1 < N)) = true)
    (hq : q.all (fun x => decide (x.1 < N)) = true) :
    (polyAdd p q).all (fun x => decide (x.1 < N)) = true :=
  polyAddFuel_all_lt N _ p q hp hq

private lemma polyScale_all_lt {N : ℕ} (c : ℕ) {p : Poly}
    (hp : p.all (fun x => decide (x.1 < N)) = true) :
    (polyScale c p).all (fun x => decide (x.1 < N)) = true := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rcases a with ⟨d, v⟩
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    unfold polyScale; split_ifs
    · rfl
    · simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hp.1, ih hp.2⟩

private lemma polyShift_all_lt {N : ℕ} (s : ℕ) {p : Poly}
    (hp : p.all (fun x => decide (x.1 < N)) = true) :
    (polyShift s p).all (fun x => decide (x.1 < N + s)) = true := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rcases a with ⟨d, v⟩
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    simp only [polyShift, List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, ih hp.2⟩

private lemma polyMul_all_lt {A B : ℕ} {p q : Poly}
    (hp : p.all (fun x => decide (x.1 < A)) = true)
    (hq : q.all (fun x => decide (x.1 < B)) = true) :
    (polyMul p q).all (fun x => decide (x.1 < A + B)) = true := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rcases a with ⟨d, c⟩
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    unfold polyMul
    apply polyAdd_all_lt _ (ih hp.2)
    have hsh := polyShift_all_lt d (polyScale_all_lt c hq)
    rw [List.all_eq_true] at hsh ⊢
    intro x hx; have := decide_eq_true_eq.mp (hsh x hx); exact decide_eq_true (by omega)

private lemma polySum_all_lt {N : ℕ} {ps : List Poly}
    (hps : ∀ p ∈ ps, p.all (fun x => decide (x.1 < N)) = true) :
    (polySum ps).all (fun x => decide (x.1 < N)) = true := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    exact polyAdd_all_lt (hps p List.mem_cons_self) (ih fun q hq => hps q (List.mem_cons_of_mem _ hq))

private lemma base_repr_unique (B : ℕ) (hB : 0 < B) :
    ∀ (N : ℕ) (a b : ℕ → ℕ),
      (∑ d ∈ Finset.range N, a d) < B →
      (∑ d ∈ Finset.range N, b d) < B →
      (∑ d ∈ Finset.range N, a d * B ^ d) = (∑ d ∈ Finset.range N, b d * B ^ d) →
      ∀ d < N, a d = b d := by
  intro N
  induction N with
  | zero => intro _ _ _ _ _ d hd; omega
  | succ N ih =>
    intro a b ha hb heq d hd
    rw [Finset.sum_range_succ'] at ha hb
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at heq
    have ha0 : a 0 < B := by omega
    have hb0 : b 0 < B := by omega
    have hpow_fac : ∀ f : ℕ → ℕ,
        ∑ k ∈ Finset.range N, f (k + 1) * B ^ (k + 1) =
        B * ∑ k ∈ Finset.range N, f (k + 1) * B ^ k := by
      intro f; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring
    rw [hpow_fac a, hpow_fac b, pow_zero, Nat.mul_one, Nat.mul_one] at heq
    have hmod := congrArg (· % B) heq
    rw [Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_left,
        Nat.mod_eq_of_lt ha0, Nat.mod_eq_of_lt hb0] at hmod
    cases d with
    | zero => exact hmod
    | succ k =>
      have hrest : ∑ j ∈ Finset.range N, a (j + 1) * B ^ j =
          ∑ j ∈ Finset.range N, b (j + 1) * B ^ j := by
        apply Nat.mul_left_cancel hB
        omega
      exact ih (fun j => a (j + 1)) (fun j => b (j + 1)) (by omega) (by omega) hrest k (by omega)

private lemma polyEval_eq_of_kronecker (t : ℝ) {p q : Poly} {N : ℕ}
    (hp : p.all (fun x => decide (x.1 < N)) = true)
    (hq : q.all (fun x => decide (x.1 < N)) = true)
    (hpack : packPoly p = packPoly q)
    (hp1 : polyEval1 p < kroneckerLim)
    (hq1 : polyEval1 q < kroneckerLim) :
    polyEval t p = polyEval t q := by
  rw [polyEval_eq_sum_polyCoeff t hp, polyEval_eq_sum_polyCoeff t hq]
  rw [packPoly_eq_sum_polyCoeff hp, packPoly_eq_sum_polyCoeff hq] at hpack
  rw [polyEval1_eq_sum_polyCoeff hp] at hp1
  rw [polyEval1_eq_sum_polyCoeff hq] at hq1
  have hcoeff := base_repr_unique kroneckerLim kroneckerLim_pos N (polyCoeff p) (polyCoeff q) hp1 hq1 hpack
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hcoeff d (Finset.mem_range.mp hd)]

private lemma statePackT_get (s : ℕ) (hs : s < numStates) :
    b8Get4 (0, 0) statePackT s = (packPoly (statePoly s), polyEval1 (statePoly s)) := by
  unfold statePackT
  have hget := b8Get4_b8OfList4 (0, 0) ((List.range numStates).map fun s =>
    let p := statePolyAt s; (packPoly p, polyEval1 p))
    (by simp [numStates]) s (by simp; exact hs)
  rw [hget]
  simp [List.getElem!_eq_getElem?_getD,
    List.getElem?_eq_getElem (show s < ((List.range numStates).map _).length by simp; exact hs),
    statePoly]

private lemma foldl_add_eq_sum {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) :
    l.foldl (fun acc x => Nat.add acc (f x)) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    change xs.foldl (fun acc y => Nat.add acc (f y)) (init + f x) = _
    rw [ih (init + f x)]; omega

private lemma nodup_of_mem_flatMap {α β : Type*} {xs : List α} {f : α → List β}
    (hnd : (xs.flatMap f).Nodup) {a : α} (ha : a ∈ xs) : (f a).Nodup := by
  induction xs with
  | nil => cases ha
  | cons y ys ih =>
    simp only [List.flatMap_cons, List.nodup_append] at hnd
    cases ha with
    | head => exact hnd.1
    | tail _ hmem => exact ih hnd.2.1 hmem

private lemma leftRowPoly_deg_lt_135 (b : Fin 5) (r : C9aLeftRow b) :
    (leftRowPoly (leftRowEntryOf b r)).all (fun x => decide (x.1 < 135)) = true := by
  have hv := leftRowValidSpec_of b r
  have h0 := List.all_eq_true.mp statePoly_deg_lt_45 (leftRowEntryOf b r).s0 (List.mem_range.mpr hv.hs0)
  have h1 := List.all_eq_true.mp statePoly_deg_lt_45 (leftRowEntryOf b r).s1 (List.mem_range.mpr hv.hs1)
  have h2 := List.all_eq_true.mp statePoly_deg_lt_45 (leftRowEntryOf b r).s2 (List.mem_range.mpr hv.hs2)
  exact polyMul_all_lt (polyMul_all_lt h0 h1) h2

private lemma rightRowPoly_deg_lt_135 (b : Fin 5) (r : C9aRightRow b) :
    (rightRowPoly (rightRowEntryOf b r)).all (fun x => decide (x.1 < 135)) = true := by
  have hv := rightRowValidSpec_of b r
  have h0 := List.all_eq_true.mp statePoly_deg_lt_45 (rightRowEntryOf b r).s0 (List.mem_range.mpr hv.hs0)
  have h1 := List.all_eq_true.mp statePoly_deg_lt_45 (rightRowEntryOf b r).s1 (List.mem_range.mpr hv.hs1)
  have h2 := List.all_eq_true.mp statePoly_deg_lt_45 (rightRowEntryOf b r).s2 (List.mem_range.mpr hv.hs2)
  exact polyMul_all_lt (polyMul_all_lt h0 h1) h2

private lemma row_leftMode_bound (b : Fin 5) (r : C9aLeftRow b) :
    (leftRowEntryOf b r).modeKind ≤ 2 * numModeClasses := by
  have h := (leftRowValidSpec_of b r).hmode_shape
  unfold checkModeShape at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private lemma row_leftSup_bounds (b : Fin 5) (r : C9aLeftRow b) :
    ∀ p ∈ (leftRowEntryOf b r).leftSup.map Prod.snd,
      (p.1 < 192 ∨ (192 ≤ p.1 ∧ p.1 < 192 + numModeClasses)) ∧ p.2 < 2 := by
  have hv := leftRowValidSpec_of b r
  intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨⟨s, h, a⟩, ht, rfl⟩
  have hc := hv.hsup_all (s, h, a) ht; unfold checkSupTag at hc; dsimp only at hc
  by_cases hs : s < 3
  · rw [dite_eq_left_of_eq_true (eq_true hs)] at hc
    by_cases ha : a < 2
    · rw [dite_eq_left_of_eq_true (eq_true ha)] at hc
      by_cases hh : h < numPolicies
      · dsimp only; exact ⟨Or.inl (by unfold numPolicies at hh; omega), ha⟩
      · rw [dite_eq_right_of_eq_false (eq_false hh)] at hc
        by_cases hmc : 192 ≤ h ∧ h < 192 + numModeClasses
        · exact ⟨Or.inr hmc, ha⟩
        · rw [dite_eq_right_of_eq_false (eq_false hmc)] at hc; cases hc
    · rw [dite_eq_right_of_eq_false (eq_false ha)] at hc; cases hc
  · rw [dite_eq_right_of_eq_false (eq_false hs)] at hc; cases hc

private lemma row_leftReq_bounds (b : Fin 5) (r : C9aLeftRow b) :
    ∀ p ∈ (leftRowEntryOf b r).leftReq.map Prod.snd, p.1 < 192 ∧ p.2 < 3 := by
  have hv := leftRowValidSpec_of b r
  intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨⟨s, h, c⟩, ht, rfl⟩
  have hc := hv.hlreq_all (s, h, c) ht; unfold checkOrdReqTag at hc; dsimp only at hc
  by_cases hs : s < 3
  · rw [dite_eq_left_of_eq_true (eq_true hs)] at hc
    by_cases hh : h < numPolicies
    · rw [dite_eq_left_of_eq_true (eq_true hh)] at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      dsimp only; unfold numPolicies at hh; exact ⟨by omega, by omega⟩
    · rw [dite_eq_right_of_eq_false (eq_false hh)] at hc; cases hc
  · rw [dite_eq_right_of_eq_false (eq_false hs)] at hc; cases hc

private lemma row_rightReq_bounds (b : Fin 5) (r : C9aRightRow b) :
    ∀ p ∈ (rightRowEntryOf b r).rightReq.map Prod.snd, p.1 < 192 ∧ p.2 < 3 := by
  have hr_ok := (rightRowValidSpec_of b r).hrreq_ok
  intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨⟨s, h, c⟩, ht, rfl⟩
  cases hrr : (rightRowEntryOf b r).rightReq with
  | nil => rw [hrr] at ht; cases ht
  | cons t1 rest =>
    cases rest with
    | nil =>
      rw [hrr] at ht hr_ok; simp only [List.mem_singleton] at ht; subst ht
      by_cases hge : h ≥ numPolicies
      · simp only [hge, ↓reduceIte] at hr_ok
        unfold checkCplReqTag at hr_ok; dsimp only at hr_ok
        by_cases hh : numPolicies ≤ h ∧ h < numActivePols
        · rw [dite_eq_left_of_eq_true (eq_true hh)] at hr_ok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hr_ok
          dsimp only; unfold numActivePols at hh; exact ⟨by omega, hr_ok.1.1.1.1.1.1.1.2⟩
        · rw [dite_eq_right_of_eq_false (eq_false hh)] at hr_ok; cases hr_ok
      · simp only [hge, ↓reduceIte] at hr_ok
        unfold checkOrdReqTag at hr_ok; dsimp only at hr_ok
        by_cases hs : s < 3
        · rw [dite_eq_left_of_eq_true (eq_true hs)] at hr_ok
          by_cases hh : h < numPolicies
          · rw [dite_eq_left_of_eq_true (eq_true hh)] at hr_ok
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hr_ok
            dsimp only; unfold numPolicies at hh; exact ⟨by omega, by omega⟩
          · rw [dite_eq_right_of_eq_false (eq_false hh)] at hr_ok; cases hr_ok
        · rw [dite_eq_right_of_eq_false (eq_false hs)] at hr_ok; cases hr_ok
    | cons t2 rest2 =>
      rw [hrr] at ht hr_ok
      have hc := List.all_eq_true.mp hr_ok (s, h, c) ht
      unfold checkOrdReqTag at hc; dsimp only at hc
      by_cases hs : s < 3
      · rw [dite_eq_left_of_eq_true (eq_true hs)] at hc
        by_cases hh : h < numPolicies
        · rw [dite_eq_left_of_eq_true (eq_true hh)] at hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          dsimp only; unfold numPolicies at hh; exact ⟨by omega, by omega⟩
        · rw [dite_eq_right_of_eq_false (eq_false hh)] at hc; cases hc
      · rw [dite_eq_right_of_eq_false (eq_false hs)] at hc; cases hc

lemma leftBin_valid (b : Fin 5) {lb : LeftBin} (hlb : lb ∈ allLeftBins[b.val]!) :
    supScaleExp lb + lb.reqKey.length ≤ 2 ∧
    checkLeftBinModeShape lb = true ∧
    (∀ p ∈ lb.reqKey, p.1 < numActivePols ∧ c9aIsSupPol ⟨p.1 % 192, Nat.mod_lt _ (by omega)⟩ = false ∧ p.2 < 3) ∧
    lb.poly.all (fun x => decide (x.1 < 70)) = true := by
  have hb := blockBins_ok b; unfold checkBlockBins checkLeftBin at hb
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hb
  have h1 := hb.1.1.2 lb hlb
  refine ⟨h1.1.1.1.1.1, h1.1.1.1.1.2, fun p hp => ?_,
          List.all_eq_true.mpr fun x hx => decide_eq_true (h1.1.1.2 x hx)⟩
  have hpi := h1.1.1.1.2 p hp
  have h192 : p.1 < 192 := by have := hpi.1.1; unfold numActivePols at this; omega
  have hmod : p.1 % 192 = p.1 := Nat.mod_eq_of_lt h192
  exact ⟨hpi.1.1, by rw [← isSupPolB_eq]; simpa [hmod] using hpi.1.2, hpi.2⟩

lemma rightBin_valid (b : Fin 5) {rb : RightBin} (hrb : rb ∈ allRightBins[b.val]!) :
    rb.reqKey.length ≤ 2 ∧
    (∀ p ∈ rb.reqKey, p.1 < numActivePols ∧ c9aIsSupPol ⟨p.1 % 192, Nat.mod_lt _ (by omega)⟩ = false ∧ p.2 < 3) ∧
    rb.poly.all (fun x => decide (x.1 < 70)) = true := by
  have hb := blockBins_ok b; unfold checkBlockBins checkRightBin at hb
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hb
  have h1 := hb.2 rb hrb
  refine ⟨h1.1.1.1.1, fun p hp => ?_,
          List.all_eq_true.mpr fun x hx => decide_eq_true (h1.1.1.2 x hx)⟩
  have hpi := h1.1.1.1.2 p hp
  have h192 : p.1 < 192 := by have := hpi.1.1; unfold numActivePols at this; omega
  have hmod : p.1 % 192 = p.1 := Nat.mod_eq_of_lt h192
  exact ⟨hpi.1.1, by rw [← isSupPolB_eq]; simpa [hmod] using hpi.1.2, hpi.2⟩

private lemma nat_blt_irrefl (n : Nat) : n.blt n = false := by
  cases h : n.blt n with
  | false => rfl
  | true => exact absurd (Nat.blt_eq.mp h) (Nat.lt_irrefl n)

private lemma listNatLT_irrefl : ∀ xs : List Nat, listNatLT xs xs = false
  | [] => rfl
  | a :: xs => by
    unfold listNatLT
    rw [nat_blt_irrefl a, listNatLT_irrefl xs]
    simp

private lemma listNatLT_trans : ∀ {xs ys zs : List Nat},
    listNatLT xs ys = true → listNatLT ys zs = true → listNatLT xs zs = true
  | [], _ :: _, _ :: _, _, _ => rfl
  | [], _ :: _, [], _, h2 => by cases h2
  | [], [], _, h1, _ => by cases h1
  | _ :: _, [], _, h1, _ => by cases h1
  | _ :: _, _ :: _, [], _, h2 => by cases h2
  | a :: xs, b :: ys, c :: zs, h1, h2 => by
    unfold listNatLT at h1 h2 ⊢
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h1 h2 ⊢
    rcases h1 with h1 | ⟨h1e, h1t⟩
    · rcases h2 with h2 | ⟨h2e, _⟩
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
    · subst h1e
      rcases h2 with h2 | ⟨h2e, h2t⟩
      · exact Or.inl h2
      · exact Or.inr ⟨h2e, listNatLT_trans h1t h2t⟩

private lemma pairLT_irrefl (a : Nat × Nat) : pairLT a a = false := by
  unfold pairLT
  rw [nat_blt_irrefl a.1, nat_blt_irrefl a.2]
  simp

private lemma pairLT_trans {a b c : Nat × Nat} (h1 : pairLT a b = true) (h2 : pairLT b c = true) :
    pairLT a c = true := by
  unfold pairLT at h1 h2 ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h1 h2 ⊢
  omega

private lemma listPairLT_irrefl : ∀ xs : List (Nat × Nat), listPairLT xs xs = false
  | [] => rfl
  | a :: xs => by
    unfold listPairLT
    rw [pairLT_irrefl, listPairLT_irrefl xs]; simp

private lemma listPairLT_trans : ∀ {xs ys zs : List (Nat × Nat)},
    listPairLT xs ys = true → listPairLT ys zs = true → listPairLT xs zs = true
  | [], _ :: _, _ :: _, _, _ => rfl
  | [], _ :: _, [], _, h2 => by cases h2
  | [], [], _, h1, _ => by cases h1
  | _ :: _, [], _, h1, _ => by cases h1
  | _ :: _, _ :: _, [], _, h2 => by cases h2
  | a :: xs, b :: ys, c :: zs, h1, h2 => by
    unfold listPairLT at h1 h2 ⊢
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h1 h2 ⊢
    rcases h1 with h1 | ⟨⟨h1a, h1b⟩, h1t⟩
    · rcases h2 with h2 | ⟨⟨h2a, h2b⟩, _⟩
      · exact Or.inl (pairLT_trans h1 h2)
      · have hbc : b = c := Prod.ext h2a h2b; rw [← hbc]; exact Or.inl h1
    · have hab : a = b := Prod.ext h1a h1b; subst hab
      rcases h2 with h2 | ⟨⟨h2a, h2b⟩, h2t⟩
      · exact Or.inl h2
      · exact Or.inr ⟨⟨h2a, h2b⟩, listPairLT_trans h1t h2t⟩

private lemma leftKeyLT_irrefl (a : Nat × List (Nat × Nat) × List (Nat × Nat)) :
    leftKeyLT a a = false := by
  unfold leftKeyLT
  rw [nat_blt_irrefl a.1, listPairLT_irrefl a.2.1, listPairLT_irrefl a.2.2]
  simp

private lemma leftKeyLT_trans {a b c : Nat × List (Nat × Nat) × List (Nat × Nat)}
    (h1 : leftKeyLT a b = true) (h2 : leftKeyLT b c = true) : leftKeyLT a c = true := by
  unfold leftKeyLT at h1 h2 ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, beq_iff_eq] at h1 h2 ⊢
  rcases h1 with h1 | ⟨h1k, h1r⟩
  · rcases h2 with h2 | ⟨h2k, _⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
  · rcases h2 with h2 | ⟨h2k, h2r⟩
    · exact Or.inl (by omega)
    · refine Or.inr ⟨by omega, ?_⟩
      rcases h1r with h1s | ⟨h1se, h1q⟩
      · rcases h2r with h2s | ⟨h2se, _⟩
        · exact Or.inl (listPairLT_trans h1s h2s)
        · rw [← h2se]; exact Or.inl h1s
      · rw [h1se]
        rcases h2r with h2s | ⟨h2se, h2q⟩
        · exact Or.inl h2s
        · exact Or.inr ⟨h2se, listPairLT_trans h1q h2q⟩

private lemma isStrictlySorted_head_lt {α : Type} (lt : α → α → Bool)
    (htrans : ∀ x y z, lt x y = true → lt y z = true → lt x z = true) :
    ∀ {a : α} {xs : List α}, isStrictlySorted lt (a :: xs) = true → ∀ y ∈ xs, lt a y = true
  | _, [], _, _, hy => by cases hy
  | a, b :: rest, h, y, hy => by
    simp only [isStrictlySorted, Bool.and_eq_true] at h
    cases hy with
    | head => exact h.1
    | tail _ hy' => exact htrans a b y h.1 (isStrictlySorted_head_lt lt htrans h.2 y hy')

private lemma isStrictlySorted_nodup {α : Type} {lt : α → α → Bool}
    (hirr : ∀ x, lt x x = false)
    (htrans : ∀ {x y z}, lt x y = true → lt y z = true → lt x z = true) :
    ∀ {xs : List α}, isStrictlySorted lt xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | a :: b :: rest, h => by
    have htail : isStrictlySorted lt (b :: rest) = true := (Bool.and_eq_true _ _).mp h |>.2
    refine List.nodup_cons.mpr ⟨?_, isStrictlySorted_nodup hirr htrans htail⟩
    intro hmem
    have hlt := isStrictlySorted_head_lt lt (fun _ _ _ h1 h2 => htrans h1 h2) h a hmem
    rw [hirr a] at hlt; cases hlt

lemma leftBins_keys_nodup (b : Fin 5) :
    ((allLeftBins[b.val]!).map fun lb => (lb.modeKind, lb.supKey, lb.reqKey)).Nodup := by
  have hb := blockBins_ok b; unfold checkBlockBins checkLeftBlockMeta at hb
  simp only [Bool.and_eq_true] at hb
  exact isStrictlySorted_nodup leftKeyLT_irrefl leftKeyLT_trans hb.1.1.1.1.1.2

lemma rightBins_keys_nodup (b : Fin 5) :
    ((allRightBins[b.val]!).map RightBin.reqKey).Nodup := by
  have hb := blockBins_ok b; unfold checkBlockBins checkRightBlockMeta at hb
  simp only [Bool.and_eq_true] at hb
  exact isStrictlySorted_nodup listPairLT_irrefl listPairLT_trans hb.1.2.1.1

/-- Exact `leftTable` sum for every left bin `lb ∈ allLeftBins[b]`! -/
theorem leftTable_sum_eq (b : Fin 5) {lb : LeftBin} (hlb : lb ∈ allLeftBins[b.val]!) :
    (∑ r ∈ Finset.univ.filter (fun r : C9aLeftRow b =>
        c9aLeftModeCond r = binMC lb ∧
        ((c9aLeftSupMarks r).map Prod.snd) = binS lb ∧
        ((c9aLeftReqCalls r).map Prod.snd) = binT lb),
      pwWeight recordBound (leftRowRemCode b r)) =
    polyEval recordBound lb.poly := by
  have hb := blockBins_ok b; unfold checkBlockBins checkLeftBlockMeta checkLeftBin at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, Nat.beq_eq, Nat.blt_eq] at hb
  set rows := allLeftBlockRows[b.val]!
  set n := rows.size
  set rowT := leftRowRawT b.val
  have hn4096 : n ≤ 4096 := hb.1.1.1.1.1.1.1
  have hpart := bitmask_partition_sound hb.1.1.1.1.2 hb.1.1.1.2
  have hlb_ok := hb.1.1.2 lb hlb
  have hrowT_get : ∀ (idx : ℕ) (hidx : idx < n),
      b8Get4 default rowT idx = rows[idx] := by
    intro idx hidx
    have hget := b8Get4_b8OfList4 default rows.toList (by simp; exact hn4096) idx (by simp; exact hidx)
    rw [show rowT = b8OfList4 default rows.toList from rfl, hget]
    simp only [List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem (show idx < rows.toList.length by simp; exact hidx),
      Option.getD_some, Array.getElem_toList]
  have hrow_pack : ∀ (idx : ℕ) (hidx : idx < n),
      leftRowPackVal rowT statePackT idx = packPoly (leftRowPoly rows[idx]) := by
    intro idx hidx
    unfold leftRowPackVal
    rw [hrowT_get idx hidx]
    have hv := leftRowValidSpec_of b ⟨idx, hidx⟩
    have hre : rows[idx] = leftRowEntryOf b ⟨idx, hidx⟩ := rfl
    simp only [hre]
    rw [statePackT_get _ hv.hs0, statePackT_get _ hv.hs1, statePackT_get _ hv.hs2]
    simp only [leftRowPoly, packPoly_mul]; rfl
  have hrow_eval1 : ∀ (idx : ℕ) (hidx : idx < n),
      leftRowEval1Val rowT statePackT idx = polyEval1 (leftRowPoly rows[idx]) := by
    intro idx hidx
    unfold leftRowEval1Val
    rw [hrowT_get idx hidx]
    have hv := leftRowValidSpec_of b ⟨idx, hidx⟩
    have hre : rows[idx] = leftRowEntryOf b ⟨idx, hidx⟩ := rfl
    simp only [hre]
    rw [statePackT_get _ hv.hs0, statePackT_get _ hv.hs1, statePackT_get _ hv.hs2]
    simp only [leftRowPoly, polyEval1_mul]; rfl
  have hnd_lb : lb.rowIdxs.Nodup := nodup_of_mem_flatMap hpart.1 hlb
  have hvalid := leftBin_valid b hlb
  have hmbounds := leftBinModeShape_bounds hvalid.2.1
  let finIdxs : List (C9aLeftRow b) :=
    lb.rowIdxs.pmap (fun idx h => ⟨idx, h⟩) (fun idx hidx => (hlb_ok.1.2 idx hidx).1)
  have hfin_nd : finIdxs.Nodup := by
    apply List.Nodup.of_map Fin.val
    have hmap : finIdxs.map Fin.val = lb.rowIdxs := by
      apply List.ext_getElem <;> simp [finIdxs]
    rwa [hmap]
  have hset_eq : (Finset.univ.filter fun r : C9aLeftRow b =>
      c9aLeftModeCond r = binMC lb ∧
      ((c9aLeftSupMarks r).map Prod.snd) = binS lb ∧
      ((c9aLeftReqCalls r).map Prod.snd) = binT lb) = finIdxs.toFinset := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, finIdxs,
      List.mem_pmap]
    have hmc_iff : c9aLeftModeCond r = binMC lb ↔ (leftRowEntryOf b r).modeKind = lb.modeKind := by
      unfold c9aLeftModeCond binMC
      exact ⟨fun h => toModeCond_inj (row_leftMode_bound b r) hmbounds.1 h, fun h => by rw [h]⟩
    have hsup_iff : ((c9aLeftSupMarks r).map Prod.snd) = binS lb ↔
        (leftRowEntryOf b r).leftSup.map Prod.snd = lb.supKey := by
      unfold c9aLeftSupMarks binS
      rw [List.map_map]
      have heq : (leftRowEntryOf b r).leftSup.map (Prod.snd ∘ toSupTag) =
          ((leftRowEntryOf b r).leftSup.map Prod.snd).map toSupSrcRole := by
        rw [List.map_map]; rfl
      rw [heq]
      exact ⟨fun h => map_toSupSrcRole_inj (row_leftSup_bounds b r) hmbounds.2 h, fun h => by rw [h]⟩
    have hreq_iff : ((c9aLeftReqCalls r).map Prod.snd) = binT lb ↔
        (leftRowEntryOf b r).leftReq.map Prod.snd = lb.reqKey := by
      unfold c9aLeftReqCalls binT
      rw [List.map_map]
      have heq : (leftRowEntryOf b r).leftReq.map (Prod.snd ∘ toReqCall) =
          ((leftRowEntryOf b r).leftReq.map Prod.snd).map toPolKind := by
        rw [List.map_map]; rfl
      rw [heq]
      exact ⟨fun h => map_toPolKind_inj (row_leftReq_bounds b r)
          (fun p hp => ⟨by have := (hvalid.2.2.1 p hp).1; unfold numActivePols at this; omega,
                        (hvalid.2.2.1 p hp).2.2⟩) h,
        fun h => by rw [h]⟩
    rw [hmc_iff, hsup_iff, hreq_iff]
    constructor
    · rintro ⟨hmc, hs, hr⟩
      have hin := List.mem_flatMap.mp (hpart.2 r.val r.isLt)
      rcases hin with ⟨lb', hlb', hr_in⟩
      have hlb'_ok := hb.1.1.2 lb' hlb'
      have hkey' := hlb'_ok.1.2 r.val hr_in
      rw [hrowT_get r.val r.isLt] at hkey'
      have hkeys_eq : (lb'.modeKind, lb'.supKey, lb'.reqKey) = (lb.modeKind, lb.supKey, lb.reqKey) :=
        Prod.ext (hkey'.2.1.1.symm.trans hmc) (Prod.ext (hkey'.2.1.2.symm.trans hs) (hkey'.2.2.symm.trans hr))
      have hlb_eq : lb' = lb := by
        have hndK := leftBins_keys_nodup b
        have aux : ∀ (l : List LeftBin), (l.map fun x => (x.modeKind, x.supKey, x.reqKey)).Nodup →
            ∀ x ∈ l, ∀ y ∈ l, (x.modeKind, x.supKey, x.reqKey) = (y.modeKind, y.supKey, y.reqKey) → x = y := by
          intro l; induction l with
          | nil => intro _ _ h; cases h
          | cons a as ihl =>
            intro hnd x hx y hy hk
            simp only [List.map_cons, List.nodup_cons] at hnd
            cases hx with
            | head =>
              cases hy with
              | head => rfl
              | tail _ hy' => exact absurd (hk ▸ List.mem_map.mpr ⟨y, hy', rfl⟩) hnd.1
            | tail _ hx' =>
              cases hy with
              | head => exact absurd (hk.symm ▸ List.mem_map.mpr ⟨x, hx', rfl⟩) hnd.1
              | tail _ hy' => exact ihl hnd.2 x hx' y hy' hk
        exact aux _ hndK lb' hlb' lb hlb hkeys_eq
      subst hlb_eq
      exact ⟨r.val, hr_in, rfl⟩
    · rintro ⟨idx, hidx, rfl⟩
      have hkey := hlb_ok.1.2 idx hidx
      rw [hrowT_get idx hkey.1] at hkey
      exact ⟨hkey.2.1.1, hkey.2.1.2, hkey.2.2⟩
  rw [hset_eq, List.sum_toFinset _ hfin_nd]
  let rowPolys : List Poly := finIdxs.map fun r => leftRowPoly (leftRowEntryOf b r)
  have hmap_wt : finIdxs.map (fun r => pwWeight recordBound (leftRowRemCode b r)) =
      rowPolys.map (polyEval recordBound) := by
    dsimp only [rowPolys]; rw [List.map_map]
    apply List.map_congr_left
    intro r _; exact (leftRowRemCode_props b r).2.2.2 recordBound recordBound_pos
  rw [hmap_wt, ← polyEval_sum]
  have hsum_deg : (polySum rowPolys).all (fun x => decide (x.1 < 135)) = true := by
    apply polySum_all_lt
    intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨r, _, rfl⟩
    exact leftRowPoly_deg_lt_135 b r
  have hlb_deg : lb.poly.all (fun x => decide (x.1 < 135)) = true := by
    rw [List.all_eq_true]; intro x hx
    have := decide_eq_true_eq.mp (List.all_eq_true.mp hvalid.2.2.2 x hx)
    exact decide_eq_true (by omega)
  have hpack_eq : packPoly (polySum rowPolys) = packPoly lb.poly := by
    rw [packPoly_sum]
    have hmap : rowPolys.map packPoly =
        lb.rowIdxs.map fun idx => leftRowPackVal rowT statePackT idx := by
      dsimp only [rowPolys, finIdxs]
      apply List.ext_getElem
      · simp
      · intro k h1 h2
        simp only [List.getElem_map, List.getElem_pmap]
        have hmem : lb.rowIdxs[k]'(by simp at h2; exact h2) ∈ lb.rowIdxs := List.getElem_mem _
        have hlt : lb.rowIdxs[k]'(by simp at h2; exact h2) < n := (hlb_ok.1.2 _ hmem).1
        exact (hrow_pack _ hlt).symm
    rw [hmap]
    have hfold := foldl_add_eq_sum (fun idx => leftRowPackVal rowT statePackT idx) lb.rowIdxs 0
    rw [Nat.zero_add] at hfold; rw [← hfold]
    exact hlb_ok.2.1.1
  have hp1_lt : polyEval1 (polySum rowPolys) < kroneckerLim := by
    rw [polyEval1_sum]
    have hmap : rowPolys.map polyEval1 =
        lb.rowIdxs.map fun idx => leftRowEval1Val rowT statePackT idx := by
      dsimp only [rowPolys, finIdxs]
      apply List.ext_getElem
      · simp
      · intro k h1 h2
        simp only [List.getElem_map, List.getElem_pmap]
        have hmem : lb.rowIdxs[k]'(by simp at h2; exact h2) ∈ lb.rowIdxs := List.getElem_mem _
        have hlt : lb.rowIdxs[k]'(by simp at h2; exact h2) < n := (hlb_ok.1.2 _ hmem).1
        exact (hrow_eval1 _ hlt).symm
    rw [hmap]
    have hfold := foldl_add_eq_sum (fun idx => leftRowEval1Val rowT statePackT idx) lb.rowIdxs 0
    rw [Nat.zero_add] at hfold; rw [← hfold]
    exact hlb_ok.2.1.2
  exact polyEval_eq_of_kronecker recordBound hsum_deg hlb_deg hpack_eq hp1_lt hlb_ok.2.2

/-- Exact `rightTable` sum for every right bin `rb ∈ allRightBins[b]`! -/
theorem rightTable_sum_eq (b : Fin 5) {rb : RightBin} (hrb : rb ∈ allRightBins[b.val]!) :
    (∑ r ∈ Finset.univ.filter (fun r : C9aRightRow b =>
        ((c9aRightReqCalls r).map Prod.snd) = binT' rb),
      pwWeight recordBound (rightRowRemCode b r)) =
    polyEval recordBound rb.poly := by
  have hb := blockBins_ok b; unfold checkBlockBins checkLeftBlockMeta checkRightBlockMeta checkRightBin at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, Nat.beq_eq, Nat.blt_eq] at hb
  set rows := allRightBlockRows[b.val]!
  set n := rows.size
  set rowT := rightRowRawT b.val
  have hn4096 : n ≤ 4096 := hb.1.1.1.1.1.1.2
  have hpart := bitmask_partition_sound hb.1.2.1.2 hb.1.2.2
  have hrb_ok := hb.2 rb hrb
  have hrowT_get : ∀ (idx : ℕ) (hidx : idx < n),
      b8Get4 default rowT idx = rows[idx] := by
    intro idx hidx
    have hget := b8Get4_b8OfList4 default rows.toList (by simp; exact hn4096) idx (by simp; exact hidx)
    rw [show rowT = b8OfList4 default rows.toList from rfl, hget]
    simp only [List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem (show idx < rows.toList.length by simp; exact hidx),
      Option.getD_some, Array.getElem_toList]
  have hrow_pack : ∀ (idx : ℕ) (hidx : idx < n),
      rightRowPackVal rowT statePackT idx = packPoly (rightRowPoly rows[idx]) := by
    intro idx hidx
    unfold rightRowPackVal
    rw [hrowT_get idx hidx]
    have hv := rightRowValidSpec_of b ⟨idx, hidx⟩
    have hre : rows[idx] = rightRowEntryOf b ⟨idx, hidx⟩ := rfl
    simp only [hre]
    rw [statePackT_get _ hv.hs0, statePackT_get _ hv.hs1, statePackT_get _ hv.hs2]
    simp only [rightRowPoly, packPoly_mul]; rfl
  have hrow_eval1 : ∀ (idx : ℕ) (hidx : idx < n),
      rightRowEval1Val rowT statePackT idx = polyEval1 (rightRowPoly rows[idx]) := by
    intro idx hidx
    unfold rightRowEval1Val
    rw [hrowT_get idx hidx]
    have hv := rightRowValidSpec_of b ⟨idx, hidx⟩
    have hre : rows[idx] = rightRowEntryOf b ⟨idx, hidx⟩ := rfl
    simp only [hre]
    rw [statePackT_get _ hv.hs0, statePackT_get _ hv.hs1, statePackT_get _ hv.hs2]
    simp only [rightRowPoly, polyEval1_mul]; rfl
  have hnd_rb : rb.rowIdxs.Nodup := nodup_of_mem_flatMap hpart.1 hrb
  have hvalid := rightBin_valid b hrb
  let finIdxs : List (C9aRightRow b) :=
    rb.rowIdxs.pmap (fun idx h => ⟨idx, h⟩) (fun idx hidx => (hrb_ok.1.2 idx hidx).1)
  have hfin_nd : finIdxs.Nodup := by
    apply List.Nodup.of_map Fin.val
    have hmap : finIdxs.map Fin.val = rb.rowIdxs := by
      apply List.ext_getElem <;> simp [finIdxs]
    rwa [hmap]
  have hset_eq : (Finset.univ.filter fun r : C9aRightRow b =>
      ((c9aRightReqCalls r).map Prod.snd) = binT' rb) = finIdxs.toFinset := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, finIdxs,
      List.mem_pmap]
    have hreq_iff : ((c9aRightReqCalls r).map Prod.snd) = binT' rb ↔
        (rightRowEntryOf b r).rightReq.map Prod.snd = rb.reqKey := by
      unfold c9aRightReqCalls binT'
      rw [List.map_map]
      have heq : (rightRowEntryOf b r).rightReq.map (Prod.snd ∘ toReqCall) =
          ((rightRowEntryOf b r).rightReq.map Prod.snd).map toPolKind := by
        rw [List.map_map]; rfl
      rw [heq]
      exact ⟨fun h => map_toPolKind_inj (row_rightReq_bounds b r)
          (fun p hp => ⟨by have := (hvalid.2.1 p hp).1; unfold numActivePols at this; omega,
                        (hvalid.2.1 p hp).2.2⟩) h,
        fun h => by rw [h]⟩
    rw [hreq_iff]
    constructor
    · intro hr
      have hin := List.mem_flatMap.mp (hpart.2 r.val r.isLt)
      rcases hin with ⟨rb', hrb', hr_in⟩
      have hrb'_ok := hb.2 rb' hrb'
      have hkey' := hrb'_ok.1.2 r.val hr_in
      rw [hrowT_get r.val r.isLt] at hkey'
      have hkeys_eq : rb'.reqKey = rb.reqKey := hkey'.2.symm.trans hr
      have hrb_eq : rb' = rb := by
        have hndK := rightBins_keys_nodup b
        have aux : ∀ (l : List RightBin), (l.map RightBin.reqKey).Nodup →
            ∀ x ∈ l, ∀ y ∈ l, x.reqKey = y.reqKey → x = y := by
          intro l; induction l with
          | nil => intro _ _ h; cases h
          | cons a as ihl =>
            intro hnd x hx y hy hk
            simp only [List.map_cons, List.nodup_cons] at hnd
            cases hx with
            | head =>
              cases hy with
              | head => rfl
              | tail _ hy' => exact absurd (hk ▸ List.mem_map.mpr ⟨y, hy', rfl⟩) hnd.1
            | tail _ hx' =>
              cases hy with
              | head => exact absurd (hk.symm ▸ List.mem_map.mpr ⟨x, hx', rfl⟩) hnd.1
              | tail _ hy' => exact ihl hnd.2 x hx' y hy' hk
        exact aux _ hndK rb' hrb' rb hrb hkeys_eq
      subst hrb_eq
      exact ⟨r.val, hr_in, rfl⟩
    · rintro ⟨idx, hidx, rfl⟩
      have hkey := hrb_ok.1.2 idx hidx
      rw [hrowT_get idx hkey.1] at hkey
      exact hkey.2
  rw [hset_eq, List.sum_toFinset _ hfin_nd]
  let rowPolys : List Poly := finIdxs.map fun r => rightRowPoly (rightRowEntryOf b r)
  have hmap_wt : finIdxs.map (fun r => pwWeight recordBound (rightRowRemCode b r)) =
      rowPolys.map (polyEval recordBound) := by
    dsimp only [rowPolys]; rw [List.map_map]
    apply List.map_congr_left
    intro r _; exact (rightRowRemCode_props b r).2.2.2 recordBound recordBound_pos
  rw [hmap_wt, ← polyEval_sum]
  have hsum_deg : (polySum rowPolys).all (fun x => decide (x.1 < 135)) = true := by
    apply polySum_all_lt
    intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨r, _, rfl⟩
    exact rightRowPoly_deg_lt_135 b r
  have hrb_deg : rb.poly.all (fun x => decide (x.1 < 135)) = true := by
    rw [List.all_eq_true]; intro x hx
    have := decide_eq_true_eq.mp (List.all_eq_true.mp hvalid.2.2 x hx)
    exact decide_eq_true (by omega)
  have hpack_eq : packPoly (polySum rowPolys) = packPoly rb.poly := by
    rw [packPoly_sum]
    have hmap : rowPolys.map packPoly =
        rb.rowIdxs.map fun idx => rightRowPackVal rowT statePackT idx := by
      dsimp only [rowPolys, finIdxs]
      apply List.ext_getElem
      · simp
      · intro k h1 h2
        simp only [List.getElem_map, List.getElem_pmap]
        have hmem : rb.rowIdxs[k]'(by simp at h2; exact h2) ∈ rb.rowIdxs := List.getElem_mem _
        have hlt : rb.rowIdxs[k]'(by simp at h2; exact h2) < n := (hrb_ok.1.2 _ hmem).1
        exact (hrow_pack _ hlt).symm
    rw [hmap]
    have hfold := foldl_add_eq_sum (fun idx => rightRowPackVal rowT statePackT idx) rb.rowIdxs 0
    rw [Nat.zero_add] at hfold; rw [← hfold]
    exact hrb_ok.2.1.1
  have hp1_lt : polyEval1 (polySum rowPolys) < kroneckerLim := by
    rw [polyEval1_sum]
    have hmap : rowPolys.map polyEval1 =
        rb.rowIdxs.map fun idx => rightRowEval1Val rowT statePackT idx := by
      dsimp only [rowPolys, finIdxs]
      apply List.ext_getElem
      · simp
      · intro k h1 h2
        simp only [List.getElem_map, List.getElem_pmap]
        have hmem : rb.rowIdxs[k]'(by simp at h2; exact h2) ∈ rb.rowIdxs := List.getElem_mem _
        have hlt : rb.rowIdxs[k]'(by simp at h2; exact h2) < n := (hrb_ok.1.2 _ hmem).1
        exact (hrow_eval1 _ hlt).symm
    rw [hmap]
    have hfold := foldl_add_eq_sum (fun idx => rightRowEval1Val rowT statePackT idx) rb.rowIdxs 0
    rw [Nat.zero_add] at hfold; rw [← hfold]
    exact hrb_ok.2.1.2
  exact polyEval_eq_of_kronecker recordBound hsum_deg hrb_deg hpack_eq hp1_lt hrb_ok.2.2

/-! ## 4. Exact Integer Request Costs (`reqCostInt`, `Option Role`) & `reqSumVecAt` Verification -/

/-- Rational price `x_s = xVec[idxOfTyp s]! / D > 0` across all 72 types. -/
noncomputable def c9aX (s : Typ) : ℝ :=
  (C9a.Bilateral.xVec[idxOfTyp s]! : ℝ) / (c9aD : ℝ)

lemma c9aX_pos (s : Typ) : 0 < c9aX s := by
  have hx := xVec_pos_ok
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hx
  have hpos : 0 < C9a.Bilateral.xVec[idxOfTyp s]! := hx.2 (idxOfTyp s) (List.mem_range.mpr (idxOfTyp_lt s))
  unfold c9aX
  exact div_pos (Nat.cast_pos.mpr hpos) (Nat.cast_pos.mpr (by unfold c9aD; decide))

/-- Exact integer cost of a single `(g, inst, c, parRoles)` request alternative (`Option Role`). -/
def reqCostInt (g : Pol) (inst : C9aReqInstr g) (c : Fin 3)
    (parRoles : Fin (c9aReqParPools g inst).length → Option Role) : ℕ :=
  match hd : reqDescOf g inst with
  | none => 0
  | some d =>
    have hpool_eq : descParPools d = c9aReqParPools g inst := by
      unfold c9aReqParPools; rw [hd]
    let probNum :=
      if h1 : g.val < numPolicies ∧ c9aIsSupPol g = false then
        ((policies[g.val]!).get (reqInstrEquiv h1 inst)).probNum
      else 1
    (allShapeTables[d.shapeId.val]!).foldr (fun (rs, p) acc =>
      if descKindOfRoles d rs == c &&
         (List.finRange _).all (fun idx =>
           descParRolesOfRoles d rs idx == parRoles (idx.cast (congrArg List.length hpool_eq))) then
        descTermCostWithB vPowData probNum d.entries d.isCoupled d.posJ d.posK rs p + acc
      else acc) 0

/-- **Request Cost Soundness (`Option Role`)**:
    `(reqCostInt / G) ≤ c9aReqProb * c9aJointClassWt * ∏ Option.elim (parRoles p) 1 (c9aX ...)`. -/
theorem reqCostInt_div_G_le (g : Pol) (inst : C9aReqInstr g) (c : Fin 3)
    (parRoles : Fin (c9aReqParPools g inst).length → Option Role) :
    (reqCostInt g inst c parRoles : ℝ) / (c9aG : ℝ) ≤
      c9aReqProb g inst * c9aJointClassWt recordBound g inst c parRoles *
        ∏ p : Fin (c9aReqParPools g inst).length,
          Option.elim (parRoles p) (1 : ℝ) (fun a => c9aX ((c9aReqParPools g inst).get p, a)) := by
  rcases hd : reqDescOf g inst with _ | d
  · have h1 : reqCostInt g inst c parRoles = 0 := by
      unfold reqCostInt; split
      · rfl
      · rename_i d' hd'; rw [hd] at hd'; cases hd'
    have h2 : c9aJointClassPoly g inst c parRoles = [] := by
      unfold c9aJointClassPoly; split
      · rfl
      · rename_i d' hd'; rw [hd] at hd'; cases hd'
    unfold c9aJointClassWt; rw [h1, h2]; simp [polyEval]
  · have hpool_eq : descParPools d = c9aReqParPools g inst := by
      unfold c9aReqParPools; rw [hd]
    have hrc_eq : reqCostInt g inst c parRoles =
        let probNum :=
          if h1 : g.val < numPolicies ∧ c9aIsSupPol g = false then
            ((policies[g.val]!).get (reqInstrEquiv h1 inst)).probNum
          else 1
        (allShapeTables[d.shapeId.val]!).foldr (fun (rs, p) acc =>
          if descKindOfRoles d rs == c &&
             (List.finRange _).all (fun idx =>
               descParRolesOfRoles d rs idx == parRoles (idx.cast (congrArg List.length hpool_eq))) then
            descTermCostWithB vPowData probNum d.entries d.isCoupled d.posJ d.posK rs p + acc
          else acc) 0 := by
      unfold reqCostInt; split
      · rename_i hn; rw [hd] at hn; cases hn
      · rename_i d' hd'
        have heq : d' = d := Option.some.inj (hd'.symm.trans hd); subst heq; rfl
    have hjcp_eq : c9aJointClassPoly g inst c parRoles =
        descClassPoly d c (fun idx => parRoles (idx.cast (congrArg List.length hpool_eq))) := by
      unfold c9aJointClassPoly; split
      · rename_i hn; rw [hd] at hn; cases hn
      · rename_i d' hd'
        have heq : d' = d := Option.some.inj (hd'.symm.trans hd); subst heq; rfl
    unfold c9aJointClassWt; rw [hrc_eq, hjcp_eq]
    dsimp only
    unfold descClassPoly
    let probNum :=
      if h1 : g.val < numPolicies ∧ c9aIsSupPol g = false then
        ((policies[g.val]!).get (reqInstrEquiv h1 inst)).probNum
      else 1
    have hprob_eq : c9aReqProb g inst =
        (probNum : ℝ) / ((if d.isCoupled then 1 else c9aPROB : ℕ) : ℝ) := by
      unfold reqDescOf at hd
      by_cases h1 : g.val < numPolicies ∧ c9aIsSupPol g = false
      · rw [dite_eq_left_of_eq_true (eq_true h1)] at hd; dsimp only at hd
        by_cases hsid1 : ((policies[g.val]!).get (reqInstrEquiv h1 inst)).shapeId < numJointShapes
        · rw [dite_eq_left_of_eq_true (eq_true hsid1)] at hd
          injection hd with hd_eq; subst hd_eq
          dsimp only [probNum]; rw [dite_eq_left_of_eq_true (eq_true h1)]
          unfold c9aReqProb; rw [dite_eq_left_of_eq_true (eq_true h1)]; rfl
        · rw [dite_eq_right_of_eq_false (eq_false hsid1)] at hd; cases hd
      · rw [dite_eq_right_of_eq_false (eq_false h1)] at hd
        by_cases h2 : numPolicies ≤ g.val ∧ g.val < numActivePols
        · rw [dite_eq_left_of_eq_true (eq_true h2)] at hd; dsimp only at hd
          by_cases hsid2 : (couplings[g.val - numPolicies]!).shapeId < numJointShapes
          · rw [dite_eq_left_of_eq_true (eq_true hsid2)] at hd
            injection hd with hd_eq; subst hd_eq
            dsimp only [probNum]; rw [dite_eq_right_of_eq_false (eq_false h1)]
            unfold c9aReqProb; rw [dite_eq_right_of_eq_false (eq_false h1)]; simp
          · rw [dite_eq_right_of_eq_false (eq_false hsid2)] at hd; cases hd
        · rw [dite_eq_right_of_eq_false (eq_false h2)] at hd; cases hd
    have hxprod_eq : ∀ rs : List (Option Bool),
        (∀ idx : Fin (descParPools d).length,
          descParRolesOfRoles d rs idx = parRoles (idx.cast (congrArg List.length hpool_eq))) →
        let usedIdxs := (descParIndices d).filter fun i => (rs[i]!).isSome
        ((usedIdxs.foldl (fun acc i =>
            let pool0 := poolOfEntryNat (d.entries[i]!)
            let roleBit := if rs[i]! == some true then 1 else 0
            acc * C9a.Bilateral.xVec[2 * pool0 + roleBit]!) 1 : ℕ) : ℝ) /
          ((c9aD ^ usedIdxs.length : ℕ) : ℝ) =
        ∏ p : Fin (c9aReqParPools g inst).length,
          Option.elim (parRoles p) (1 : ℝ) (fun a => c9aX ((c9aReqParPools g inst).get p, a)) := by
      intro rs hrs usedIdxs
      have hfold_prod : ∀ (l : List ℕ) (f : ℕ → ℕ) (init : ℕ),
          l.foldl (fun acc i => acc * f i) init = init * (l.map f).prod := by
        intro l f; induction l with
        | nil => intro init; simp
        | cons x xs ih => intro init; simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih]; ring
      rw [hfold_prod, Nat.one_mul]
      have hlist_ind : ∀ (l : List ℕ), (∀ i ∈ l, isPubPoolEntry (d.entries[i]!) = true) →
          (((l.filter fun i => (rs[i]!).isSome).map fun i =>
              C9a.Bilateral.xVec[2 * poolOfEntryNat (d.entries[i]!) + (if rs[i]! == some true then 1 else 0)]!).prod : ℝ) /
            ((c9aD ^ (l.filter fun i => (rs[i]!).isSome).length : ℕ) : ℝ) =
          (l.map fun i => Option.elim (rs[i]!) (1 : ℝ) (fun a => c9aX (poolOfEntry (d.entries[i]!), a))).prod := by
        intro l; induction l with
        | nil => intro _; simp
        | cons i is ih =>
          intro hall
          have hi := hall i List.mem_cons_self
          have his := ih fun j hj => hall j (List.mem_cons_of_mem _ hj)
          cases hri : rs[i]! with
          | none =>
            simp only [List.filter_cons, hri, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
              List.map_cons, Option.elim_none, List.prod_cons, one_mul]
            exact his
          | some a =>
            simp only [List.filter_cons, hri, Option.isSome_some, ↓reduceIte, List.map_cons,
              List.length_cons, List.prod_cons, Option.elim_some, Nat.cast_mul, Nat.cast_pow,
              pow_succ']
            rw [Nat.cast_pow] at his
            rw [mul_div_mul_comm, his]
            congr 1
            unfold c9aX idxOfTyp
            rw [poolOfEntry_val hi]
            cases a <;> simp
      have hall_par : ∀ i ∈ descParIndices d, isPubPoolEntry (d.entries[i]!) = true := by
        intro i hi
        have hf := (List.mem_filter.mp hi).2
        simp only [Bool.and_eq_true] at hf; exact hf.2
      rw [hlist_ind (descParIndices d) hall_par]
      let e : Fin (descParIndices d).length ≃ Fin (c9aReqParPools g inst).length :=
        finCongr (by rw [← hpool_eq]; unfold descParPools; rw [List.length_map])
      rw [← Equiv.prod_comp e, Fin.prod_univ_def]
      congr 1
      apply List.ext_getElem
      · simp
      · intro k h1 h2
        simp only [List.getElem_map, List.getElem_finRange]
        have hk_lt : k < (descParIndices d).length := by simp at h1; exact h1
        let kf : Fin (descParIndices d).length := ⟨k, hk_lt⟩
        have hpool_k : (c9aReqParPools g inst).get (e kf) = poolOfEntry (d.entries[(descParIndices d)[k]'hk_lt]!) := by
          have hstep : ∀ (P : List Pool) (heq : descParPools d = P),
              P.get (kf.cast (by rw [← heq]; unfold descParPools; rw [List.length_map])) =
              poolOfEntry (d.entries[(descParIndices d)[k]'hk_lt]!) := by
            intro P heq; subst heq; simp [descParPools, kf]; rfl
          exact hstep (c9aReqParPools g inst) hpool_eq
        have hrole_k : parRoles (e kf) = rs[(descParIndices d)[k]'hk_lt]! := by
          let kf' : Fin (descParPools d).length := kf.cast (by unfold descParPools; rw [List.length_map])
          have hr := hrs kf'
          unfold descParRolesOfRoles at hr
          have hc1 : kf'.cast (congrArg List.length hpool_eq) = e kf := Fin.ext rfl
          have hc2 : kf'.cast (by simp [descParPools]) = kf := Fin.ext rfl
          rw [hc1, hc2] at hr
          exact hr.symm
        change Option.elim (rs[(descParIndices d)[k]'hk_lt]!) (1 : ℝ) _ =
               Option.elim (parRoles (e kf)) (1 : ℝ) (fun a => c9aX ((c9aReqParPools g inst).get (e kf), a))
        rw [hpool_k, hrole_k]
    have hdeg_all := List.all_eq_true.mp (List.all_eq_true.mp allShapeTables_deg_lt_70
      d.shapeId.val (List.mem_range.mpr d.shapeId.isLt))
    have hG_pos : (0 : ℝ) < (c9aG : ℝ) := Nat.cast_pos.mpr (by unfold c9aG; decide)
    have hind : ∀ l : List (List (Option Bool) × Poly),
        (∀ q ∈ l, q.2.all (fun x => decide (x.1 < 70)) = true) →
        ((l.foldr (fun (rs, p) acc =>
            if descKindOfRoles d rs == c &&
               (List.finRange _).all (fun idx =>
                 descParRolesOfRoles d rs idx == parRoles (idx.cast (congrArg List.length hpool_eq))) then
              descTermCostWithB vPowData probNum d.entries d.isCoupled d.posJ d.posK rs p + acc
            else acc) 0 : ℕ) : ℝ) / (c9aG : ℝ) ≤
        c9aReqProb g inst *
          polyEval recordBound (l.foldr (fun (rs, p) acc =>
            if descKindOfRoles d rs == c &&
               (List.finRange _).all (fun idx =>
                 descParRolesOfRoles d rs idx == parRoles (idx.cast (congrArg List.length hpool_eq))) then
              polyAdd p acc
            else acc) []) *
          ∏ p : Fin (c9aReqParPools g inst).length,
            Option.elim (parRoles p) (1 : ℝ) (fun a => c9aX ((c9aReqParPools g inst).get p, a)) := by
      intro l
      induction l with
      | nil => intro _; simp [polyEval]
      | cons hd_q tl ih =>
        rcases hd_q with ⟨rs, p⟩
        intro hall
        have hp70 := hall (rs, p) List.mem_cons_self
        have htl := ih (fun q hq => hall q (List.mem_cons_of_mem _ hq))
        simp only [List.foldr_cons]
        split_ifs with hcond
        · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange,
            forall_true_left] at hcond
          rw [Nat.cast_add, add_div, polyEval_add]
          have hterm_le : (descTermCostWithB vPowData probNum d.entries d.isCoupled d.posJ d.posK rs p : ℝ) / (c9aG : ℝ) ≤
              c9aReqProb g inst * polyEval recordBound p *
                ∏ q : Fin (c9aReqParPools g inst).length,
                  Option.elim (parRoles q) (1 : ℝ) (fun a => c9aX ((c9aReqParPools g inst).get q, a)) := by
            unfold descTermCostWithB
            rw [wtPolyFast_eq hp70]
            set usedIdxs := (descParIndicesB d.entries d.isCoupled d.posJ d.posK).filter fun i => (rs[i]!).isSome
            set den := (if d.isCoupled then 1 else c9aPROB) * c9aD ^ usedIdxs.length
            set xProd := usedIdxs.foldl (fun acc i =>
              let pool0 := poolOfEntryNat (d.entries[i]!)
              let roleBit := if rs[i]! == some true then 1 else 0
              acc * C9a.Bilateral.xVec[2 * pool0 + roleBit]!) 1
            have hdiv_le : (((probNum * wtPoly p * xProd) / den : ℕ) : ℝ) ≤
                ((probNum * wtPoly p * xProd : ℕ) : ℝ) / (den : ℝ) := Nat.cast_div_le
            have hwt := wtPoly_div_G_le p
            have hstep1 : (((probNum * wtPoly p * xProd) / den : ℕ) : ℝ) / (c9aG : ℝ) ≤
                ((probNum : ℝ) / ((if d.isCoupled then 1 else c9aPROB : ℕ) : ℝ)) *
                ((wtPoly p : ℝ) / (c9aG : ℝ)) *
                ((xProd : ℝ) / ((c9aD ^ usedIdxs.length : ℕ) : ℝ)) := by
              calc (((probNum * wtPoly p * xProd) / den : ℕ) : ℝ) / (c9aG : ℝ)
                  ≤ (((probNum * wtPoly p * xProd : ℕ) : ℝ) / (den : ℝ)) / (c9aG : ℝ) :=
                    div_le_div_of_nonneg_right hdiv_le hG_pos.le
                _ = ((probNum : ℝ) / ((if d.isCoupled then 1 else c9aPROB : ℕ) : ℝ)) *
                    ((wtPoly p : ℝ) / (c9aG : ℝ)) *
                    ((xProd : ℝ) / ((c9aD ^ usedIdxs.length : ℕ) : ℝ)) := by
                    dsimp only [den]; push_cast; ring
            refine le_trans hstep1 ?_
            rw [← hprob_eq]
            have hxpe := hxprod_eq rs hcond.2
            dsimp only [usedIdxs, xProd] at hxpe ⊢
            rw [descParIndicesB_eq d, hxpe]
            have hxp_nn : 0 ≤ ∏ q : Fin (c9aReqParPools g inst).length,
                Option.elim (parRoles q) (1 : ℝ) (fun a => c9aX ((c9aReqParPools g inst).get q, a)) :=
              Finset.prod_nonneg fun q _ => by cases parRoles q <;> [exact zero_le_one; exact (c9aX_pos _).le]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwt (c9aReqProb_nonneg g inst)) hxp_nn
          linarith
        · exact htl
    exact hind (allShapeTables[d.shapeId.val]!) hdeg_all

/-! ## 5. Exact 73-Vector Arithmetic (`vAdd73`, `vScale73`, `vCross73`) & `reqSumVecAt` Exactness -/

private lemma reqSumVecFast_eq (g : ℕ) (hg : g < numActivePols) (c : ℕ) (hc : c < 3) :
    computeReqSumVecFast g c = reqSumVecAt g c := by
  unfold numActivePols at hg
  by_cases h0 : g < 30
  · exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp reqSumVec_ok_0 g (List.mem_range.mpr h0))
      c (List.mem_range.mpr hc))
  · by_cases h1 : g < 60
    · have h := List.all_eq_true.mp (List.all_eq_true.mp reqSumVec_ok_1 (g - 30) (List.mem_range.mpr (by omega)))
        c (List.mem_range.mpr hc)
      rw [show g - 30 + 30 = g by omega] at h; exact beq_iff_eq.mp h
    · by_cases h2 : g < 90
      · have h := List.all_eq_true.mp (List.all_eq_true.mp reqSumVec_ok_2 (g - 60) (List.mem_range.mpr (by omega)))
          c (List.mem_range.mpr hc)
        rw [show g - 60 + 60 = g by omega] at h; exact beq_iff_eq.mp h
      · by_cases h3 : g < 120
        · have h := List.all_eq_true.mp (List.all_eq_true.mp reqSumVec_ok_3 (g - 90) (List.mem_range.mpr (by omega)))
            c (List.mem_range.mpr hc)
          rw [show g - 90 + 90 = g by omega] at h; exact beq_iff_eq.mp h
        · have h := List.all_eq_true.mp (List.all_eq_true.mp reqSumVec_ok_4 (g - 120) (List.mem_range.mpr (by omega)))
            c (List.mem_range.mpr hc)
          rw [show g - 120 + 120 = g by omega] at h; exact beq_iff_eq.mp h

private lemma replicate_zero72_getElem! (t : ℕ) (ht : t < 72) :
    (List.replicate 72 (0 : ℕ))[t]! = 0 := by
  rw [getElem!_pos (List.replicate 72 (0 : ℕ)) t (by simp [ht]), List.getElem_replicate]

private lemma vAdd73_len {x y : ℕ × List ℕ} (hx : x.2.length = 72) (hy : y.2.length = 72) :
    (vAdd73 x y).2.length = 72 := by
  unfold vAdd73
  have aux : ∀ a b : List ℕ, a.length = b.length → (C9a.Bilateral.vecAdd a b).length = a.length := by
    intro a; induction a with
    | nil => intro b h; cases b <;> simp [C9a.Bilateral.vecAdd]
    | cons u us ih => intro b h; cases b with | nil => simp at h | cons v vs => simp [C9a.Bilateral.vecAdd, ih vs (by simpa using h)]
  rw [aux x.2 y.2 (by omega), hx]

private lemma vAdd73_get {x y : ℕ × List ℕ} (hx : x.2.length = 72) (hy : y.2.length = 72)
    {t : ℕ} (ht : t < 72) :
    (vAdd73 x y).2[t]! = x.2[t]! + y.2[t]! := by
  unfold vAdd73
  have aux : ∀ (a b : List ℕ) (k : ℕ), a.length = b.length → k < a.length →
      (C9a.Bilateral.vecAdd a b)[k]! = a[k]! + b[k]! := by
    intro a; induction a with
    | nil => intro b k _ hk; simp at hk
    | cons u us ih =>
      intro b k hlen hk
      cases b with
      | nil => simp at hlen
      | cons v vs =>
        cases k with
        | zero => simp [C9a.Bilateral.vecAdd]
        | succ k' =>
          simp only [C9a.Bilateral.vecAdd, List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ]
          simp only [← List.getElem!_eq_getElem?_getD]
          exact ih vs k' (by simpa using hlen) (by simp at hk; omega)
  exact aux x.2 y.2 t (by omega) (by omega)

private lemma vScale73_len (c : ℕ) {x : ℕ × List ℕ} (hx : x.2.length = 72) :
    (vScale73 c x).2.length = 72 := by
  simp [vScale73, hx]

private lemma vScale73_get (c : ℕ) {x : ℕ × List ℕ} (hx : x.2.length = 72) {t : ℕ} (ht : t < 72) :
    (vScale73 c x).2[t]! = c * x.2[t]! := by
  unfold vScale73
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (show t < x.2.length by omega), Option.map_some, Option.getD_some]

private lemma vCross73_len {x y : ℕ × List ℕ} (hx : x.2.length = 72) (hy : y.2.length = 72) :
    (vCross73 x y).2.length = 72 := by
  simp [vCross73, hx, hy]

private lemma vCross73_get {x y : ℕ × List ℕ} (hx : x.2.length = 72) (hy : y.2.length = 72)
    {t : ℕ} (ht : t < 72) :
    (vCross73 x y).2[t]! = x.1 * y.2[t]! + x.2[t]! * y.1 := by
  unfold vCross73
  have hlt : t < (List.zipWith (fun a b => x.1 * b + a * y.1) x.2 y.2).length := by simp [hx, hy]; omega
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
    List.getElem?_eq_getElem (show t < x.2.length by omega),
    List.getElem?_eq_getElem (show t < y.2.length by omega), Option.getD_some, List.getElem_zipWith]

private lemma addAtIdx_len' (i v : ℕ) (xs : List ℕ) :
    (C9a.Bilateral.addAtIdx i v xs).length = xs.length := by
  induction xs generalizing i with
  | nil => simp [C9a.Bilateral.addAtIdx]
  | cons x xs ih => cases i <;> simp [C9a.Bilateral.addAtIdx, ih]

private lemma addAtIdx_get' (i v : ℕ) (xs : List ℕ) (t : ℕ) (ht : t < xs.length) :
    (C9a.Bilateral.addAtIdx i v xs)[t]! = xs[t]! + if t = i then v else 0 := by
  induction xs generalizing i t with
  | nil => simp at ht
  | cons x xs ih =>
    cases i with
    | zero => cases t <;> simp [C9a.Bilateral.addAtIdx]
    | succ i' =>
      cases t with
      | zero => simp [C9a.Bilateral.addAtIdx]
      | succ k =>
        simp only [C9a.Bilateral.addAtIdx, List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ]
        have h := ih i' k (by simp at ht; omega)
        simp only [List.getElem!_eq_getElem?_getD] at h
        rw [h]; split_ifs <;> omega

/-- Parent demand count of a single `(g, inst, parRoles)` for type `s` (`Option Role`). -/
def singleReqDemand (g : Pol) (inst : C9aReqInstr g)
    (parRoles : Fin (c9aReqParPools g inst).length → Option Role) (s : Typ) : ℕ :=
  (Finset.univ.filter fun p : Fin (c9aReqParPools g inst).length =>
    (parRoles p).map (fun a => ((c9aReqParPools g inst).get p, a)) = some s).card

private lemma addTermDemandB_props {g : Pol} {inst : C9aReqInstr g} {d : ReqDesc}
    (hd : reqDescOf g inst = some d) (cost : ℕ) (rs : List (Option Bool))
    {acc : ℕ × List ℕ} (hacc : acc.2.length = 72) :
    have hpool_eq : descParPools d = c9aReqParPools g inst := by unfold c9aReqParPools; rw [hd]
    (addTermDemandB cost d.entries d.isCoupled d.posJ d.posK rs acc).2.length = 72 ∧
    (addTermDemandB cost d.entries d.isCoupled d.posJ d.posK rs acc).1 = acc.1 + cost ∧
    ∀ s : Typ, (addTermDemandB cost d.entries d.isCoupled d.posJ d.posK rs acc).2[idxOfTyp s]! =
      acc.2[idxOfTyp s]! + cost * singleReqDemand g inst
        (fun idx => descParRolesOfRoles d rs (idx.cast (congrArg List.length hpool_eq.symm))) s := by
  intro hpool_eq
  have hfold_len : ∀ (l : List ℕ) (v : List ℕ), v.length = 72 →
      (l.foldl (fun a i =>
        C9a.Bilateral.addAtIdx (2 * poolOfEntryNat (d.entries[i]!) + (if rs[i]! == some true then 1 else 0)) cost a) v).length = 72 := by
    intro l; induction l with
    | nil => intro v h; exact h
    | cons x xs ih => intro v h; exact ih _ (by rw [addAtIdx_len']; exact h)
  have hfold_get : ∀ (l : List ℕ) (v : List ℕ), v.length = 72 → ∀ t < 72,
      (l.foldl (fun a i =>
        C9a.Bilateral.addAtIdx (2 * poolOfEntryNat (d.entries[i]!) + (if rs[i]! == some true then 1 else 0)) cost a) v)[t]! =
      v[t]! + cost * l.countP (fun i => decide (t = 2 * poolOfEntryNat (d.entries[i]!) + (if rs[i]! == some true then 1 else 0))) := by
    intro l; induction l with
    | nil => intro v _ t _; simp
    | cons x xs ih =>
      intro v hlen t ht
      simp only [List.foldl_cons, List.countP_cons]
      rw [ih _ (by rw [addAtIdx_len']; exact hlen) t ht, addAtIdx_get' _ cost v t (by omega)]
      by_cases h : t = 2 * poolOfEntryNat (d.entries[x]!) + (if rs[x]! == some true then 1 else 0)
      · simp [h, Nat.mul_add]; ring
      · simp only [h, ↓reduceIte, decide_false, Bool.false_eq_true, Nat.add_zero]
  refine ⟨hfold_len _ _ hacc, rfl, fun s => ?_⟩
  unfold addTermDemandB
  rw [descParIndicesB_eq d, hfold_get _ _ hacc (idxOfTyp s) (idxOfTyp_lt s)]
  congr 2
  have hcnt_filt : ∀ (l : List ℕ), (∀ i ∈ l, isPubPoolEntry (d.entries[i]!) = true) →
      (l.filter fun i => (rs[i]!).isSome).countP
        (fun i => decide (idxOfTyp s = 2 * poolOfEntryNat (d.entries[i]!) + (if rs[i]! == some true then 1 else 0))) =
      (l.map fun i => if (rs[i]!).map (fun a => (poolOfEntry (d.entries[i]!), a)) = some s then 1 else 0).sum := by
    intro l; induction l with
    | nil => intro _; simp
    | cons i is ih =>
      intro hall
      have hi := hall i List.mem_cons_self
      have his := ih fun j hj => hall j (List.mem_cons_of_mem _ hj)
      cases hri : rs[i]! with
      | none =>
        simp only [List.filter_cons, hri, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, Option.map_none, reduceCtorEq, List.sum_cons, Nat.zero_add]
        exact his
      | some a =>
        simp only [List.filter_cons, hri, Option.isSome_some, ↓reduceIte, List.countP_cons,
          List.map_cons, Option.map_some, List.sum_cons, his]
        have heq_iff : idxOfTyp s = 2 * poolOfEntryNat (d.entries[i]!) + (if some a == some true then 1 else 0) ↔
            some (poolOfEntry (d.entries[i]!), a) = some s := by
          have hv := poolOfEntry_val hi
          have hbit : (if some a == some true then 1 else 0) = if a then 1 else 0 := by cases a <;> rfl
          rw [hbit, ← hv]
          change idxOfTyp s = idxOfTyp (poolOfEntry (d.entries[i]!), a) ↔ _
          exact ⟨fun h => congrArg some (idxOfTyp_inj h).symm, fun h => by injection h with h'; rw [h']⟩
        by_cases hp : some (poolOfEntry (d.entries[i]!), a) = some s
        · simp only [hp, heq_iff.mpr hp, decide_true, ↓reduceIte]; omega
        · have hf : ¬ (idxOfTyp s = 2 * poolOfEntryNat (d.entries[i]!) + (if some a == some true then 1 else 0)) :=
            fun h => hp (heq_iff.mp h)
          simp only [hp, hf, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add]
  have hall_par : ∀ i ∈ descParIndices d, isPubPoolEntry (d.entries[i]!) = true := by
    intro i hi; have hf := (List.mem_filter.mp hi).2; simp only [Bool.and_eq_true] at hf; exact hf.2
  rw [hcnt_filt (descParIndices d) hall_par]
  unfold singleReqDemand
  rw [Finset.card_filter]
  let e : Fin (descParIndices d).length ≃ Fin (c9aReqParPools g inst).length :=
    finCongr (by rw [← hpool_eq]; unfold descParPools; rw [List.length_map])
  rw [← Equiv.sum_comp e, Fin.sum_univ_def]
  congr 1
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_map, List.getElem_finRange]
    have hk_lt : k < (descParIndices d).length := by simp at h1; exact h1
    let kf : Fin (descParIndices d).length := ⟨k, hk_lt⟩
    have hpool_k : (c9aReqParPools g inst).get (e kf) = poolOfEntry (d.entries[(descParIndices d)[k]'hk_lt]!) := by
      have hstep : ∀ (P : List Pool) (heq : descParPools d = P),
          P.get (kf.cast (by rw [← heq]; unfold descParPools; rw [List.length_map])) =
          poolOfEntry (d.entries[(descParIndices d)[k]'hk_lt]!) := by
        intro P heq; subst heq; simp [descParPools, kf]; rfl
      exact hstep (c9aReqParPools g inst) hpool_eq
    have hrole_k : descParRolesOfRoles d rs ((e kf).cast (congrArg List.length hpool_eq.symm)) =
        rs[(descParIndices d)[k]'hk_lt]! := by
      unfold descParRolesOfRoles; dsimp only [e, finCongr]
      rw [List.get_eq_getElem]; simp [kf]
    change (if (rs[(descParIndices d)[k]'hk_lt]!).map (fun a => (poolOfEntry (d.entries[(descParIndices d)[k]'hk_lt]!), a)) = some s then 1 else 0) =
           (if (descParRolesOfRoles d rs ((e kf).cast (congrArg List.length hpool_eq.symm))).map
                (fun a => ((c9aReqParPools g inst).get (e kf), a)) = some s then 1 else 0)
    rw [hpool_k, hrole_k]

/-- **Master `reqSumVecAt` Exactness Theorem (`150` active policies, `72` types, `Option Role`)**. -/
theorem reqSumVecAt_exact (g : Pol) (hg : g.val < numActivePols) (hreq : c9aIsSupPol g = false) (c : Fin 3) :
    (reqSumVecAt g.val c.val).2.length = 72 ∧
    (reqSumVecAt g.val c.val).1 =
      (∑ inst : C9aReqInstr g, ∑ parRoles : Fin (c9aReqParPools g inst).length → Option Role,
        reqCostInt g inst c parRoles) ∧
    (∀ s : Typ, (reqSumVecAt g.val c.val).2[idxOfTyp s]! =
      ∑ inst : C9aReqInstr g, ∑ parRoles : Fin (c9aReqParPools g inst).length → Option Role,
        reqCostInt g inst c parRoles * singleReqDemand g inst parRoles s) := by
  rw [← reqSumVecFast_eq g.val hg c.val c.isLt]
  have hsingle_inst : ∀ (inst : C9aReqInstr g) (d : ReqDesc) (hd : reqDescOf g inst = some d)
      (probNum : ℕ)
      (hpn : probNum = if h1 : g.val < numPolicies ∧ c9aIsSupPol g = false then
        ((policies[g.val]!).get (reqInstrEquiv h1 inst)).probNum else 1)
      (init : ℕ × List ℕ) (hinit : init.2.length = 72),
      let sub := (getShapeTableFast d.shapeId.val).foldr (fun (rs, p) subAcc =>
        if descKindOfRolesB d.isCoupled d.posJ d.posK rs == c.val % 3 then
          addTermDemandB (descTermCostWithB vPowData probNum d.entries d.isCoupled d.posJ d.posK rs p)
            d.entries d.isCoupled d.posJ d.posK rs subAcc
        else subAcc) init
      sub.2.length = 72 ∧
      sub.1 = init.1 + (∑ parRoles : Fin (c9aReqParPools g inst).length → Option Role, reqCostInt g inst c parRoles) ∧
      (∀ s : Typ, sub.2[idxOfTyp s]! = init.2[idxOfTyp s]! +
        ∑ parRoles : Fin (c9aReqParPools g inst).length → Option Role,
          reqCostInt g inst c parRoles * singleReqDemand g inst parRoles s) := by
    intro inst d hd probNum hpn init hinit
    have hcmod : c.val % 3 = c.val := Nat.mod_eq_of_lt c.isLt
    have hpool_eq : descParPools d = c9aReqParPools g inst := by unfold c9aReqParPools; rw [hd]
    have hsh_eq : allShapeTables[d.shapeId.val]! = getShapeTableFast d.shapeId.val :=
      shapeTablesData_eq d.shapeId.val d.shapeId.isLt
    have hkind_iff : ∀ rs, (descKindOfRolesB d.isCoupled d.posJ d.posK rs == c.val % 3) =
        (descKindOfRoles d rs == c) := by
      intro rs; rw [descKindOfRolesB_eq, hcmod]
      by_cases h : descKindOfRoles d rs = c
      · subst h; simp
      · have hv : (descKindOfRoles d rs).val ≠ c.val := fun e => h (Fin.ext e)
        simp [beq_false_of_ne h, beq_false_of_ne hv]
    have hrc_eq : ∀ parRoles : Fin (c9aReqParPools g inst).length → Option Role,
        reqCostInt g inst c parRoles =
          (getShapeTableFast d.shapeId.val).foldr (fun (rs, p) acc =>
            if descKindOfRoles d rs == c &&
               (List.finRange _).all (fun idx =>
                 descParRolesOfRoles d rs idx == parRoles (idx.cast (congrArg List.length hpool_eq))) then
              descTermCostWithB vPowData probNum d.entries d.isCoupled d.posJ d.posK rs p + acc
            else acc) 0 := by
      intro parRoles; unfold reqCostInt
      split
      · rename_i hn; rw [hd] at hn; cases hn
      · rename_i d' hd'
        have heq : d' = d := Option.some.inj (hd'.symm.trans hd)
        subst heq; simp only [← hpn, hsh_eq]
    simp_rw [hrc_eq, hkind_iff]
    have hind : ∀ l : List (List (Option Bool) × Poly),
        let sub := l.foldr (fun (rs, p) subAcc =>
          if descKindOfRoles d rs == c then
            addTermDemandB (descTermCostWithB vPowData probNum d.entries d.isCoupled d.posJ d.posK rs p)
              d.entries d.isCoupled d.posJ d.posK rs subAcc
          else subAcc) init
        sub.2.length = 72 ∧
        sub.1 = init.1 + (∑ parRoles : Fin (c9aReqParPools g inst).length → Option Role,
          l.foldr (fun (rs, p) acc =>
            if descKindOfRoles d rs == c &&
               (List.finRange _).all (fun idx =>
                 descParRolesOfRoles d rs idx == parRoles (idx.cast (congrArg List.length hpool_eq))) then
              descTermCostWithB vPowData probNum d.entries d.isCoupled d.posJ d.posK rs p + acc
            else acc) 0) ∧
        (∀ s : Typ, sub.2[idxOfTyp s]! = init.2[idxOfTyp s]! +
          ∑ parRoles : Fin (c9aReqParPools g inst).length → Option Role,
            (l.foldr (fun (rs, p) acc =>
              if descKindOfRoles d rs == c &&
                 (List.finRange _).all (fun idx =>
                   descParRolesOfRoles d rs idx == parRoles (idx.cast (congrArg List.length hpool_eq))) then
                descTermCostWithB vPowData probNum d.entries d.isCoupled d.posJ d.posK rs p + acc
              else acc) 0) * singleReqDemand g inst parRoles s) := by
      intro l
      induction l with
      | nil => exact ⟨hinit, by simp, fun _ => by simp⟩
      | cons hd_q tl ih =>
        rcases hd_q with ⟨rs, p⟩
        dsimp only at ih ⊢
        simp only [List.foldr_cons]
        let pr0 : Fin (c9aReqParPools g inst).length → Option Role :=
          fun idx => descParRolesOfRoles d rs (idx.cast (congrArg List.length hpool_eq.symm))
        have hmatch_iff : ∀ parRoles : Fin (c9aReqParPools g inst).length → Option Role,
            ((List.finRange _).all fun idx =>
              descParRolesOfRoles d rs idx == parRoles (idx.cast (congrArg List.length hpool_eq))) = true ↔
            parRoles = pr0 := by
          intro parRoles
          simp only [List.all_eq_true, List.mem_finRange, forall_true_left, beq_iff_eq]
          constructor
          · intro hall; funext idx
            have h1 := hall (idx.cast (congrArg List.length hpool_eq.symm))
            simpa [pr0] using h1.symm
          · rintro rfl idx; simp [pr0]
        by_cases hkc : (descKindOfRoles d rs == c) = true
        · simp only [hkc, Bool.true_and, ↓reduceIte]
          have hatd := addTermDemandB_props hd (descTermCostWithB vPowData probNum d.entries d.isCoupled d.posJ d.posK rs p) rs ih.1
          refine ⟨hatd.1, ?_, fun s => ?_⟩
          · rw [hatd.2.1, ih.2.1]
            have hsum_step :
                (∑ parRoles : Fin (c9aReqParPools g inst).length → Option Role,
                  if (List.finRange _).all (fun idx =>
                      descParRolesOfRoles d rs idx == parRoles (idx.cast (congrArg List.length hpool_eq))) then
                    descTermCostWithB vPowData probNum d.entries d.isCoupled d.posJ d.posK rs p +
                      tl.foldr (fun (rs', p') acc =>
                        if descKindOfRoles d rs' == c &&
                           (List.finRange _).all (fun idx =>
                             descParRolesOfRoles d rs' idx == parRoles (idx.cast (congrArg List.length hpool_eq))) then
                          descTermCostWithB vPowData probNum d.entries d.isCoupled d.posJ d.posK rs' p' + acc
                        else acc) 0
                  else
                    tl.foldr (fun (rs', p') acc =>
                      if descKindOfRoles d rs' == c &&
                         (List.finRange _).all (fun idx =>
                           descParRolesOfRoles d rs' idx == parRoles (idx.cast (congrArg List.length hpool_eq))) then
                        descTermCostWithB vPowData probNum d.entries d.isCoupled d.posJ d.posK rs' p' + acc
                      else acc) 0) =
                (∑ parRoles : Fin (c9aReqParPools g inst).length → Option Role,
                  if parRoles = pr0 then descTermCostWithB vPowData probNum d.entries d.isCoupled d.posJ d.posK rs p else 0) +
                (∑ parRoles : Fin (c9aReqParPools g inst).length → Option Role,
                  tl.foldr (fun (rs', p') acc =>
                    if descKindOfRoles d rs' == c &&
                       (List.finRange _).all (fun idx =>
                         descParRolesOfRoles d rs' idx == parRoles (idx.cast (congrArg List.length hpool_eq))) then
                      descTermCostWithB vPowData probNum d.entries d.isCoupled d.posJ d.posK rs' p' + acc
                    else acc) 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun parRoles _ => ?_
              by_cases hp : parRoles = pr0
              · rw [(hmatch_iff parRoles).mpr hp]; simp only [hp, ↓reduceIte]
              · have hf : ((List.finRange _).all fun idx =>
                    descParRolesOfRoles d rs idx == parRoles (idx.cast (congrArg List.length hpool_eq))) = false :=
                  Bool.eq_false_iff.mpr fun h => hp ((hmatch_iff parRoles).mp h)
                rw [hf]; simp [hp]
            rw [hsum_step, Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]; ring
          · rw [hatd.2.2 s, ih.2.2 s]
            have hsum_step :
                (∑ parRoles : Fin (c9aReqParPools g inst).length → Option Role,
                  (if (List.finRange _).all (fun idx =>
                      descParRolesOfRoles d rs idx == parRoles (idx.cast (congrArg List.length hpool_eq))) then
                    descTermCostWithB vPowData probNum d.entries d.isCoupled d.posJ d.posK rs p +
                      tl.foldr (fun (rs', p') acc =>
                        if descKindOfRoles d rs' == c &&
                           (List.finRange _).all (fun idx =>
                             descParRolesOfRoles d rs' idx == parRoles (idx.cast (congrArg List.length hpool_eq))) then
                          descTermCostWithB vPowData probNum d.entries d.isCoupled d.posJ d.posK rs' p' + acc
                        else acc) 0
                  else
                    tl.foldr (fun (rs', p') acc =>
                      if descKindOfRoles d rs' == c &&
                         (List.finRange _).all (fun idx =>
                           descParRolesOfRoles d rs' idx == parRoles (idx.cast (congrArg List.length hpool_eq))) then
                        descTermCostWithB vPowData probNum d.entries d.isCoupled d.posJ d.posK rs' p' + acc
                      else acc) 0) * singleReqDemand g inst parRoles s) =
                (∑ parRoles : Fin (c9aReqParPools g inst).length → Option Role,
                  if parRoles = pr0 then descTermCostWithB vPowData probNum d.entries d.isCoupled d.posJ d.posK rs p *
                    singleReqDemand g inst parRoles s else 0) +
                (∑ parRoles : Fin (c9aReqParPools g inst).length → Option Role,
                  (tl.foldr (fun (rs', p') acc =>
                    if descKindOfRoles d rs' == c &&
                       (List.finRange _).all (fun idx =>
                         descParRolesOfRoles d rs' idx == parRoles (idx.cast (congrArg List.length hpool_eq))) then
                      descTermCostWithB vPowData probNum d.entries d.isCoupled d.posJ d.posK rs' p' + acc
                    else acc) 0) * singleReqDemand g inst parRoles s) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun parRoles _ => ?_
              by_cases hp : parRoles = pr0
              · rw [(hmatch_iff parRoles).mpr hp]; simp only [hp, ↓reduceIte, Nat.add_mul]
              · have hf : ((List.finRange _).all fun idx =>
                    descParRolesOfRoles d rs idx == parRoles (idx.cast (congrArg List.length hpool_eq))) = false :=
                  Bool.eq_false_iff.mpr fun h => hp ((hmatch_iff parRoles).mp h)
                rw [hf]; simp [hp]
            rw [hsum_step, Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte, pr0]; ring
        · have hkf : (descKindOfRoles d rs == c) = false := Bool.eq_false_iff.mpr hkc
          simp only [hkf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact ih
    exact hind (getShapeTableFast d.shapeId.val)
  have hpol := policies_and_couplings_ok; unfold checkPoliciesAndCouplings at hpol
  simp only [Bool.and_eq_true, beq_iff_eq] at hpol
  have hszP : policies.size = numPolicies := hpol.1.1.1
  have hszC : couplings.size = numCouplings := hpol.1.1.2
  unfold computeReqSumVecFast
  by_cases hgP : g.val < numPolicies
  · have hgP' : g.val < policies.size := by omega
    have hcond : g.val < numPolicies ∧ c9aIsSupPol g = false := ⟨hgP, hreq⟩
    have hisF : isSupPolB g.val = false := by rw [isSupPolB_eq]; exact hreq
    simp only [hgP', ↓reduceDIte, hisF, Bool.false_eq_true, ↓reduceIte]
    let e : Fin (policies[g.val]!).length ≃ C9aReqInstr g := (reqInstrEquiv hcond).symm
    have hp := List.all_eq_true.mp hpol.1.2 g.val (List.mem_range.mpr hgP)
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    have hnotSup : ((policies[g.val]!)[0]!).distPos ≠ -1 := by
      have hsf := hreq; unfold c9aIsSupPol at hsf; rw [dite_eq_left_of_eq_true (eq_true hgP')] at hsf
      have hpos : policies[g.val]! = policies[g.val]'hgP' := getElem!_pos policies g.val hgP'
      rw [hpos]
      generalize hpl : policies[g.val]'hgP' = pl at hsf ⊢
      cases pl with
      | nil =>
        have hne : (policies[g.val]!).isEmpty = false := by simpa using hp.1
        rw [hpos, hpl] at hne; cases hne
      | cons x xs =>
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
        intro heq; simp [heq] at hsf
    have hsid_all : ∀ i : Fin (policies[g.val]!).length, ((policies[g.val]!).get i).shapeId < numJointShapes := by
      intro i
      have hpi := List.all_eq_true.mp hp.2.2 ((policies[g.val]!).get i) (List.get_mem _ _)
      simp only [hnotSup, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hpi
      exact hpi.2.1.1.1.1.1.1.1
    let stepFn (pi : PolInstr) (acc : ℕ × List ℕ) : ℕ × List ℕ :=
      if pi.shapeId < numJointShapes then
        (getShapeTableFast pi.shapeId).foldr (fun (rs, p) subAcc =>
          if descKindOfRolesB false pi.distPos.toNat 0 rs == c.val % 3 then
            addTermDemandB (descTermCostWithB vPowData pi.probNum pi.entries false pi.distPos.toNat 0 rs p)
              pi.entries false pi.distPos.toNat 0 rs subAcc
          else subAcc) acc
      else acc
    have hstep_eq : ∀ (i : Fin (policies[g.val]!).length) (acc : ℕ × List ℕ), acc.2.length = 72 →
        let res := stepFn ((policies[g.val]!).get i) acc
        res.2.length = 72 ∧
        res.1 = acc.1 + (∑ parRoles : Fin (c9aReqParPools g (e i)).length → Option Role, reqCostInt g (e i) c parRoles) ∧
        (∀ s : Typ, res.2[idxOfTyp s]! = acc.2[idxOfTyp s]! +
          ∑ parRoles : Fin (c9aReqParPools g (e i)).length → Option Role,
            reqCostInt g (e i) c parRoles * singleReqDemand g (e i) parRoles s) := by
      intro i acc hacc
      have hsid := hsid_all i
      let pi := (policies[g.val]!).get i
      let d : ReqDesc := ⟨⟨pi.shapeId, hsid⟩, pi.entries, false, pi.distPos.toNat, 0, ⟨0, by omega⟩, ⟨1, by omega⟩⟩
      have he_eq : reqInstrEquiv hcond (e i) = i := (reqInstrEquiv hcond).apply_symm_apply i
      have hd : reqDescOf g (e i) = some d := by
        unfold reqDescOf; rw [dite_eq_left_of_eq_true (eq_true hcond)]; simp only [he_eq, hsid, ↓reduceDIte]; rfl
      have hpn : pi.probNum = if h1 : g.val < numPolicies ∧ c9aIsSupPol g = false then
          ((policies[g.val]!).get (reqInstrEquiv h1 (e i))).probNum else 1 := by
        rw [dite_eq_left_of_eq_true (eq_true hcond), he_eq]
      dsimp only [stepFn]
      simp only [hsid, ↓reduceIte]
      exact hsingle_inst (e i) d hd pi.probNum hpn acc hacc
    have hfold_list : ∀ (l : List (Fin (policies[g.val]!).length)),
        let res := (l.map fun i => (policies[g.val]!).get i).foldr stepFn zero73
        res.2.length = 72 ∧
        res.1 = (l.map fun i => ∑ parRoles : Fin (c9aReqParPools g (e i)).length → Option Role,
          reqCostInt g (e i) c parRoles).sum ∧
        (∀ s : Typ, res.2[idxOfTyp s]! = (l.map fun i =>
          ∑ parRoles : Fin (c9aReqParPools g (e i)).length → Option Role,
            reqCostInt g (e i) c parRoles * singleReqDemand g (e i) parRoles s).sum) := by
      intro l
      induction l with
      | nil =>
        refine ⟨List.length_replicate, rfl, fun s => replicate_zero72_getElem! (idxOfTyp s) (idxOfTyp_lt s)⟩
      | cons i is ih =>
        simp only [List.map_cons, List.foldr_cons, List.sum_cons]
        have hs := hstep_eq i _ ih.1
        refine ⟨hs.1, ?_, fun s => ?_⟩
        · rw [hs.2.1, ih.2.1]; omega
        · rw [hs.2.2 s, ih.2.2 s]; omega
    have hfr_map : (List.finRange (policies[g.val]!).length).map (fun i => (policies[g.val]!).get i) =
        policies[g.val]! := by apply List.ext_getElem <;> simp
    have hres := hfold_list (List.finRange (policies[g.val]!).length)
    rw [hfr_map] at hres
    rw [← getElem!_pos policies g.val hgP']
    refine ⟨hres.1, ?_, fun s => ?_⟩
    · rw [hres.2.1, ← Equiv.sum_comp e, Fin.sum_univ_def]
    · rw [hres.2.2 s, ← Equiv.sum_comp e, Fin.sum_univ_def]
  · have hnp : numPolicies = 107 := rfl
    have hnc : numCouplings = 43 := rfl
    have hna : numActivePols = 150 := rfl
    have hgP' : ¬ g.val < policies.size := by omega
    have hcpl : numPolicies ≤ g.val ∧ g.val < numPolicies + couplings.size := by omega
    have hcond : ¬ (g.val < numPolicies ∧ c9aIsSupPol g = false) := fun h => hgP h.1
    have hc := List.all_eq_true.mp hpol.2 (g.val - numPolicies) (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hsid : (couplings[g.val - numPolicies]!).shapeId < numJointShapes := hc.1.1.1.1.1.1.1.1.1.1.1.1
    have hgetC : couplings[g.val - numPolicies]'(by omega) = couplings[g.val - numPolicies]! :=
      (getElem!_pos couplings (g.val - numPolicies) (by omega)).symm
    rw [dite_eq_right_of_eq_false (eq_false hgP'), dite_eq_left_of_eq_true (eq_true hcpl)]
    dsimp only
    simp only [hgetC, hsid, ↓reduceIte]
    let e : Fin 1 ≃ C9aReqInstr g := by
      unfold C9aReqInstr; simp only [hcond, ↓reduceIte]; exact Equiv.refl _
    let cp := couplings[g.val - numPolicies]!
    let sA : Slot := if cp.slotA == 1 then ⟨1, by omega⟩ else ⟨2, by omega⟩
    let sB : Slot := if cp.slotB == 1 then ⟨1, by omega⟩ else ⟨2, by omega⟩
    let d : ReqDesc := ⟨⟨cp.shapeId, hsid⟩, cp.entries, true, cp.posJ, cp.posK, sA, sB⟩
    have hd : reqDescOf g (e ⟨0, by omega⟩) = some d := by
      unfold reqDescOf
      rw [dite_eq_right_of_eq_false (eq_false hcond), dite_eq_left_of_eq_true (eq_true ⟨by omega, hg⟩)]
      simp only [hsid, ↓reduceDIte]; rfl
    have hpn : (1 : ℕ) = if h1 : g.val < numPolicies ∧ c9aIsSupPol g = false then
        ((policies[g.val]!).get (reqInstrEquiv h1 (e ⟨0, by omega⟩))).probNum else 1 := by
      rw [dite_eq_right_of_eq_false (eq_false hcond)]
    have hsi := hsingle_inst (e ⟨0, by omega⟩) d hd 1 hpn zero73 List.length_replicate
    dsimp only [d, cp] at hsi
    refine ⟨hsi.1, ?_, fun s => ?_⟩
    · rw [hsi.2.1, ← Equiv.sum_comp e]; simp [zero73]
    · have hz0 : zero73.2[idxOfTyp s]! = 0 := replicate_zero72_getElem! (idxOfTyp s) (idxOfTyp_lt s)
      rw [hsi.2.2 s, hz0, Nat.zero_add, ← Equiv.sum_comp e]; simp

/-! ## 6. Exact Supply+Mode Marginal Identity (`supScaleNum_div_G_eq`) -/

/-- Exact supply+mode marginal probability matching `BilateralSystem.altSupProb`. -/
noncomputable def c9aAltSupProb (σ : Sig18) (mc : ModeCond C9aModeClass)
    (S : List (SupSrc C9aModeClass × Role)) : ℝ :=
  match mc with
  | .always =>
    ((sigToList σ).zip S).foldl (fun acc p =>
      acc * match p.2.1 with
            | .inl g => c9aSupProb g p.1.1
            | .inr _ => 0) 1
  | .off c =>
    match sigToList σ, S with
    | [], [] => 1 - ∑ k : Pool, ∑ l : Pool, c9aModeProb c k l
    | [(k0, _)], [(.inl _, _)] =>
      c9aSupProb (c9aModePartner c) k0 - ∑ l : Pool, c9aModeProb c k0 l
    | _, _ => 0
  | .on c =>
    match sigToList σ, S with
    | [(k0, _)], [(.inl _, _)] => ∑ l : Pool, c9aModeProb c k0 l
    | [(k0, _), (k1, _)], [(.inl _, _), (.inr _, _)] => c9aModeProb c k0 k1
    | _, _ => 0

private lemma c9aG_eq_1000_mul_PROB : c9aG = c9aPROB * 1000 := by decide

private lemma nat_mul_1000_div_G (n : ℕ) :
    ((n * 1000 : ℕ) : ℝ) / (c9aG : ℝ) = (n : ℝ) / (c9aPROB : ℝ) := by
  rw [c9aG_eq_1000_mul_PROB]
  push_cast
  have h1000 : (1000 : ℝ) ≠ 0 := by norm_num
  rw [mul_div_mul_right _ _ h1000]

private lemma modeRowSumNumB_le_supProbNum (c : C9aModeClass) (k : Pool) :
    modeRowSumNumB c.val k.val ≤ supProbNum (c9aModePartner c) k := by
  have hle := c9aModeProb_le c k
  unfold c9aModeProb c9aSupProb at hle
  rw [← Finset.sum_div, ← Nat.cast_sum, ← modeRowSumNumB_eq c k] at hle
  have hr : (modeRowSumNumB c.val k.val : ℝ) ≤ (supProbNum (c9aModePartner c) k : ℝ) :=
    (div_le_div_iff_of_pos_right c9aPROB_pos).mp hle
  exact_mod_cast hr

private lemma modeTotalNumB_le_PROB (c : C9aModeClass) :
    modeTotalNumB c.val ≤ c9aPROB := by
  have hsum : (∑ k : Pool, ∑ l : Pool, c9aModeProb c k l) ≤ 1 := by
    calc (∑ k : Pool, ∑ l : Pool, c9aModeProb c k l)
        ≤ ∑ k : Pool, c9aSupProb (c9aModePartner c) k :=
          Finset.sum_le_sum fun k _ => c9aModeProb_le c k
      _ = 1 := c9aSupProb_sum _ (c9aModePartner_isSup c)
  have hlhs : (∑ k : Pool, ∑ l : Pool, c9aModeProb c k l) = (modeTotalNumB c.val : ℝ) / (c9aPROB : ℝ) := by
    unfold c9aModeProb
    simp_rw [← Finset.sum_div, ← Nat.cast_sum]
    rw [← modeTotalNumB_eq c]
  rw [hlhs, div_le_one c9aPROB_pos] at hsum
  exact_mod_cast hsum

private lemma idxOfTyp_div2 (s : Typ) : idxOfTyp s / 2 = s.1.val := by
  unfold idxOfTyp
  cases s.2
  · simp
  · simp; omega

private lemma idxOfTyp_mod2 (s : Typ) : idxOfTyp s % 2 = if s.2 then 1 else 0 := by
  unfold idxOfTyp; cases s.2 <;> simp

/-- **Exact Supply+Mode Probability Identity**:
    `supScaleNum (sigToNatList σ) lb / G^(supScaleExp lb) = c9aAltSupProb σ (binMC lb) (binS lb)`. -/
lemma supScaleNum_div_G_eq (σ : Sig18) (lb : LeftBin)
    (hshape : checkLeftBinModeShape lb = true)
    (hcompat : binCompatWithSig (sigToNatList σ) lb = true) :
    (supScaleNum (sigToNatList σ) lb : ℝ) / (c9aG : ℝ) ^ (supScaleExp lb) =
      c9aAltSupProb σ (binMC lb) (binS lb) := by
  unfold checkLeftBinModeShape at hshape
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
  rcases hshape with ⟨hmle, hbody⟩
  unfold binCompatWithSig at hcompat
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hcompat
  rcases hcompat with ⟨hlen_sig, hzip_ok⟩
  unfold supScaleNum supScaleExp binMC toModeCond c9aAltSupProb binS
  dsimp +zetaHave
  by_cases hm0 : lb.modeKind = 0
  · simp only [hm0, beq_self_eq_true, ↓reduceIte] at hbody ⊢
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hbody
    rcases hσ : sigToList σ with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, xs⟩⟩⟩
    · have hsk : lb.supKey = [] := List.eq_nil_of_length_eq_zero (by simpa [sigToNatList, hσ] using hlen_sig.symm)
      simp [sigToNatList, hσ, hsk]
    · have hsk1 : lb.supKey.length = 1 := by simpa [sigToNatList, hσ] using hlen_sig.symm
      rcases List.length_eq_one_iff.mp hsk1 with ⟨⟨h0, a0⟩, hsk⟩
      have hzm := hzip_ok (idxOfTyp s0, (h0, a0)) (by simp [sigToNatList, hσ, hsk])
      have hh0 : h0 < 192 := by
        have := (hbody (h0, a0) (by rw [hsk]; exact List.mem_cons_self)).1.1
        unfold numPolicies at this; omega
      simp only [sigToNatList, hσ, hsk, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
        List.foldl_cons, List.foldl_nil, List.length_cons, List.length_nil, Nat.zero_add, hzm.2, beq_self_eq_true,
        ↓reduceIte, pow_one, one_mul, toSupSrcRole, toSupSrc, hh0, ↓reduceDIte, idxOfTyp_div2]
      rw [nat_mul_1000_div_G]
      unfold c9aSupProb
      rw [← supProbNumB_eq ⟨h0, hh0⟩ s0.1]
    · have hsk2 : lb.supKey.length = 2 := by simpa [sigToNatList, hσ] using hlen_sig.symm
      rcases List.length_eq_two.mp hsk2 with ⟨⟨h0, a0⟩, ⟨h1, a1⟩, hsk⟩
      have hzm0 := hzip_ok (idxOfTyp s0, (h0, a0)) (by simp [sigToNatList, hσ, hsk])
      have hzm1 := hzip_ok (idxOfTyp s1, (h1, a1)) (by simp [sigToNatList, hσ, hsk])
      have hh0 : h0 < 192 := by
        have := (hbody (h0, a0) (by rw [hsk]; exact List.mem_cons_self)).1.1
        unfold numPolicies at this; omega
      have hh1 : h1 < 192 := by
        have := (hbody (h1, a1) (by rw [hsk]; exact List.mem_cons_of_mem _ List.mem_cons_self)).1.1
        unfold numPolicies at this; omega
      simp only [sigToNatList, hσ, hsk, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
        List.foldl_cons, List.foldl_nil, List.length_cons, List.length_nil, hzm0.2, hzm1.2,
        beq_self_eq_true, Bool.and_self, ↓reduceIte, one_mul, toSupSrcRole, toSupSrc, hh0, hh1,
        ↓reduceDIte, idxOfTyp_div2]
      rw [Nat.cast_mul, pow_two, mul_div_mul_comm, nat_mul_1000_div_G, nat_mul_1000_div_G]
      unfold c9aSupProb
      rw [← supProbNumB_eq ⟨h0, hh0⟩ s0.1, ← supProbNumB_eq ⟨h1, hh1⟩ s1.1]
    · exfalso; rcases σ with _ | ⟨_, _ | _⟩ <;> simp [sigToList] at hσ
  · have hmf : (lb.modeKind == 0) = false := beq_false_of_ne hm0
    simp only [hmf, Bool.false_eq_true, ↓reduceIte, pow_one] at hbody ⊢
    let cid := (lb.modeKind - 1) / 2
    have hcid_lt : cid < numModeClasses := by unfold numModeClasses at hmle ⊢; omega
    let c : C9aModeClass := ⟨cid % numModeClasses, Nat.mod_lt _ (by unfold numModeClasses; omega)⟩
    have hc_val : c.val = cid := Nat.mod_eq_of_lt hcid_lt
    have hppol_eq : modePartnerPolB cid = (c9aModePartner c).val := by rw [← hc_val]; exact modePartnerPolB_eq c
    have hppol_lt : modePartnerPolB cid < 192 := by rw [hppol_eq]; exact (c9aModePartner c).isLt
    by_cases hev : ((lb.modeKind - 1) % 2 == 0) = true
    · simp only [hev, ↓reduceIte] at hbody ⊢
      cases hsk : lb.supKey with
      | nil =>
        have hσ0 : sigToList σ = [] := List.eq_nil_of_length_eq_zero (by simpa [sigToNatList, hsk] using hlen_sig)
        simp only [sigToNatList, hσ0, List.map_nil]
        rw [nat_mul_1000_div_G]
        have hle := modeTotalNumB_le_PROB c
        rw [hc_val] at hle
        rw [Nat.cast_sub hle, sub_div, div_self c9aPROB_pos.ne']
        congr 1
        rw [← hc_val, modeTotalNumB_eq c]
        unfold c9aModeProb
        simp_rw [← Finset.sum_div, ← Nat.cast_sum]
        rfl
      | cons a rest =>
        cases rest with
        | cons _ _ => rw [hsk] at hbody; cases hbody
        | nil =>
          rcases a with ⟨h0, a0⟩
          rw [hsk] at hbody; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbody
          have hσ1 : (sigToList σ).length = 1 := by simpa [sigToNatList, hsk] using hlen_sig
          rcases List.length_eq_one_iff.mp hσ1 with ⟨s0, hσ⟩
          have hzm := hzip_ok (idxOfTyp s0, (h0, a0)) (by simp [sigToNatList, hσ, hsk])
          have hh0_192 : h0 < 192 := by rw [hbody.1]; exact hppol_lt
          simp only [sigToNatList, hσ, List.map_cons, List.map_nil, hzm.2, beq_self_eq_true, ↓reduceIte,
            idxOfTyp_div2, toSupSrcRole, toSupSrc, hh0_192, ↓reduceDIte]
          rw [nat_mul_1000_div_G]
          have hle := modeRowSumNumB_le_supProbNum c s0.1
          rw [hc_val] at hle
          have hsup_eq : supProbNumB (modePartnerPolB cid) s0.1.val = supProbNum (c9aModePartner c) s0.1 := by
            rw [hppol_eq]; exact supProbNumB_eq (c9aModePartner c) s0.1
          rw [hsup_eq, Nat.cast_sub hle, sub_div]
          congr 1
          rw [← hc_val, modeRowSumNumB_eq c s0.1]
          unfold c9aModeProb; rw [← Finset.sum_div, ← Nat.cast_sum]
    · have hevf : ((lb.modeKind - 1) % 2 == 0) = false := Bool.eq_false_iff.mpr hev
      simp only [hevf, Bool.false_eq_true, ↓reduceIte] at hbody ⊢
      cases hsk : lb.supKey with
      | nil => rw [hsk] at hbody; cases hbody
      | cons a rest =>
        cases rest with
        | nil =>
          rcases a with ⟨h0, a0⟩
          rw [hsk] at hbody; simp only [Bool.and_eq_true, beq_iff_eq] at hbody
          have hσ1 : (sigToList σ).length = 1 := by simpa [sigToNatList, hsk] using hlen_sig
          rcases List.length_eq_one_iff.mp hσ1 with ⟨s0, hσ⟩
          have hzm := hzip_ok (idxOfTyp s0, (h0, a0)) (by simp [sigToNatList, hσ, hsk])
          have hh0_192 : h0 < 192 := by rw [hbody.1]; exact hppol_lt
          simp only [sigToNatList, hσ, List.map_cons, List.map_nil, hzm.2, beq_self_eq_true, ↓reduceIte,
            idxOfTyp_div2, toSupSrcRole, toSupSrc, hh0_192, ↓reduceDIte]
          rw [nat_mul_1000_div_G]
          change (modeRowSumNumB cid s0.1.val : ℝ) / (c9aPROB : ℝ) = ∑ l : Pool, c9aModeProb c s0.1 l
          rw [← hc_val, modeRowSumNumB_eq c s0.1]
          unfold c9aModeProb; rw [← Finset.sum_div, ← Nat.cast_sum]
        | cons b rest2 =>
          cases rest2 with
          | cons _ _ => rw [hsk] at hbody; cases hbody
          | nil =>
            rcases a with ⟨h0, a0⟩; rcases b with ⟨h1, a1⟩
            rw [hsk] at hbody; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbody
            have hσ2 : (sigToList σ).length = 2 := by simpa [sigToNatList, hsk] using hlen_sig
            rcases List.length_eq_two.mp hσ2 with ⟨s0, s1, hσ⟩
            have hzm0 := hzip_ok (idxOfTyp s0, (h0, a0)) (by simp [sigToNatList, hσ, hsk])
            have hzm1 := hzip_ok (idxOfTyp s1, (h1, a1)) (by simp [sigToNatList, hσ, hsk])
            have hh0_192 : h0 < 192 := by rw [hbody.1.1.1]; exact hppol_lt
            have hh1_ge : ¬ h1 < 192 := by rw [hbody.1.2]; omega
            simp only [sigToNatList, hσ, List.map_cons, List.map_nil, hzm0.2, hzm1.2, beq_self_eq_true,
              Bool.and_self, ↓reduceIte, idxOfTyp_div2, toSupSrcRole, toSupSrc, hh0_192, hh1_ge, ↓reduceDIte]
            rw [nat_mul_1000_div_G]
            change (modeProbNumB cid s0.1.val s1.1.val : ℝ) / (c9aPROB : ℝ) = c9aModeProb c s0.1 s1.1
            rw [← hc_val, modeProbNumB_eq c s0.1 s1.1]
            rfl

/-! ## 7. Bucket-Indexed `C9aAlt σ`, `c9aN_alt`, `c9a_hN_le`, & All-1,045 Bilinear Aggregation -/

/-- Exact verified bucket `(bp, lIdx)` list for signature `σ`. -/
def bucketBinsOf (σ : Sig18) : List (ℕ × ℕ) :=
  match aggBuckets.find? (fun b => b.sig == sigToNatList σ) with
  | some b => b.bins
  | none => []

def entryBp (p : ℕ × ℕ) : Fin 5 := ⟨p.1 % 5, Nat.mod_lt _ (by omega)⟩

def entryLB (p : ℕ × ℕ) : LeftBin := (allLeftBins[(entryBp p).val]!)[p.2]!

/-- Exact expanded alternative `C9aAlt σ` indexed over `bucketBinsOf σ`. -/
structure C9aAlt (σ : Sig18) where
  bIdx : Fin (bucketBinsOf σ).length
  rIdx : Fin (allRightBins[(rightBlock (entryBp ((bucketBinsOf σ).get bIdx))).val]!).length
  reqL : ∀ idx : Fin (binT (entryLB ((bucketBinsOf σ).get bIdx))).length,
    Σ inst : C9aReqInstr ((binT (entryLB ((bucketBinsOf σ).get bIdx))).get idx).1,
      Fin (c9aReqParPools _ inst).length → Option Role
  reqR : ∀ idx : Fin (binT' ((allRightBins[(rightBlock (entryBp ((bucketBinsOf σ).get bIdx))).val]!).get rIdx)).length,
    Σ inst : C9aReqInstr ((binT' ((allRightBins[(rightBlock (entryBp ((bucketBinsOf σ).get bIdx))).val]!).get rIdx)).get idx).1,
      Fin (c9aReqParPools _ inst).length → Option Role

def c9aAltEquiv (σ : Sig18) :
    C9aAlt σ ≃
      Σ bIdx : Fin (bucketBinsOf σ).length,
      Σ rIdx : Fin (allRightBins[(rightBlock (entryBp ((bucketBinsOf σ).get bIdx))).val]!).length,
        (∀ idx : Fin (binT (entryLB ((bucketBinsOf σ).get bIdx))).length,
          Σ inst : C9aReqInstr ((binT (entryLB ((bucketBinsOf σ).get bIdx))).get idx).1,
            Fin (c9aReqParPools _ inst).length → Option Role) ×
        (∀ idx : Fin (binT' ((allRightBins[(rightBlock (entryBp ((bucketBinsOf σ).get bIdx))).val]!).get rIdx)).length,
          Σ inst : C9aReqInstr ((binT' ((allRightBins[(rightBlock (entryBp ((bucketBinsOf σ).get bIdx))).val]!).get rIdx)).get idx).1,
            Fin (c9aReqParPools _ inst).length → Option Role) where
  toFun z := ⟨z.bIdx, z.rIdx, z.reqL, z.reqR⟩
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv z := by cases z; rfl
  right_inv x := by rcases x with ⟨b, r, rL, rR⟩; rfl

instance (σ : Sig18) : Fintype (C9aAlt σ) := Fintype.ofEquiv _ (c9aAltEquiv σ).symm
noncomputable instance (σ : Sig18) : DecidableEq (C9aAlt σ) := Classical.decEq _

def c9aAltBp {σ : Sig18} (z : C9aAlt σ) : Fin 5 :=
  entryBp ((bucketBinsOf σ).get z.bIdx)

def c9aAltMC {σ : Sig18} (z : C9aAlt σ) : ModeCond C9aModeClass :=
  binMC (entryLB ((bucketBinsOf σ).get z.bIdx))

def c9aAltS {σ : Sig18} (z : C9aAlt σ) : List (SupSrc C9aModeClass × Role) :=
  binS (entryLB ((bucketBinsOf σ).get z.bIdx))

def c9aAltT {σ : Sig18} (z : C9aAlt σ) : List (Pol × Fin 3) :=
  binT (entryLB ((bucketBinsOf σ).get z.bIdx))

def c9aAltT' {σ : Sig18} (z : C9aAlt σ) : List (Pol × Fin 3) :=
  binT' ((allRightBins[(rightBlock (c9aAltBp z)).val]!).get z.rIdx)

private lemma getLeftBinFast_eq (bp : Fin 5) (lIdx : ℕ) (hl : lIdx < (allLeftBins[bp.val]!).length) :
    getLeftBinFast bp.val lIdx = (allLeftBins[bp.val]!)[lIdx]! := by
  have hle : (allLeftBins[bp.val]!).length ≤ 4096 :=
    of_decide_eq_true (List.all_eq_true.mp leftBins_len_le_4096 bp.val (List.mem_range.mpr bp.isLt))
  fin_cases bp
  · exact b8Get4_b8OfList4 default leftBins0 hle lIdx hl
  · exact b8Get4_b8OfList4 default leftBins1 hle lIdx hl
  · exact b8Get4_b8OfList4 default leftBins2 hle lIdx hl
  · exact b8Get4_b8OfList4 default leftBins3 hle lIdx hl
  · exact b8Get4_b8OfList4 default leftBins4 hle lIdx hl

private lemma mem_zip_of_mem_left {α β : Type*} {xs : List α} {ys : List β}
    (hlen : xs.length = ys.length) {a : α} (ha : a ∈ xs) :
    ∃ b, (a, b) ∈ xs.zip ys := by
  rw [List.mem_iff_get] at ha; rcases ha with ⟨i, rfl⟩
  refine ⟨ys.get (i.cast hlen), ?_⟩
  rw [List.mem_iff_get]
  exact ⟨i.cast (by simp [hlen]), by simp [List.get_eq_getElem]⟩

private lemma mem_zip_of_mem_right {α β : Type*} {xs : List α} {ys : List β}
    (hlen : xs.length = ys.length) {b : β} (hb : b ∈ ys) :
    ∃ a, (a, b) ∈ xs.zip ys := by
  rw [List.mem_iff_get] at hb; rcases hb with ⟨i, rfl⟩
  refine ⟨xs.get (i.cast hlen.symm), ?_⟩
  rw [List.mem_iff_get]
  exact ⟨i.cast (by simp [hlen]), by simp [List.get_eq_getElem]⟩

private lemma map_eq_of_zip_all {α β γ : Type*} {f : α → γ} {g : β → γ} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length →
      (∀ p ∈ xs.zip ys, f p.1 = g p.2) → xs.map f = ys.map g
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, hall => by
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨hall (x, y) List.mem_cons_self,
      map_eq_of_zip_all (by simpa using hlen) (fun p hp => hall p (List.mem_cons_of_mem _ hp))⟩

private lemma bucketBinsOf_props {σ : Sig18} (bIdx : Fin (bucketBinsOf σ).length) :
    let p := (bucketBinsOf σ).get bIdx
    (bucketBinsOf σ).Nodup ∧
    p.1 < 5 ∧ p.2 < (allLeftBins[p.1]!).length ∧
    entryLB p ∈ allLeftBins[(entryBp p).val]! ∧
    binCompatWithSig (sigToNatList σ) (entryLB p) = true := by
  have hbs := bucket_sigs_ok; unfold checkBucketSigs at hbs
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hbs
  cases hf : aggBuckets.find? (fun b => b.sig == sigToNatList σ) with
  | none =>
    have h0 : (bucketBinsOf σ).length = 0 := by unfold bucketBinsOf; rw [hf]; rfl
    exact absurd bIdx.isLt (by omega)
  | some b =>
    have hb_mem : b ∈ aggBuckets := List.mem_of_find?_eq_some hf
    have hb_sig : b.sig = sigToNatList σ := by
      have h := List.find?_some hf; exact beq_iff_eq.mp h
    rcases mem_zip_of_mem_left hbs.1.1 hb_mem with ⟨r, hbr⟩
    have hbr_ok := hbs.2 (b, r) hbr
    have hbins_eq : bucketBinsOf σ = b.bins := by unfold bucketBinsOf; rw [hf]
    have hp_mem : (bucketBinsOf σ).get bIdx ∈ b.bins := by
      rw [← hbins_eq]; exact List.get_mem _ _
    have hpok := hbr_ok.2 _ hp_mem
    have hbp5 : ((bucketBinsOf σ).get bIdx).1 < 5 := hpok.1.1
    have hl_lt : ((bucketBinsOf σ).get bIdx).2 < (allLeftBins[((bucketBinsOf σ).get bIdx).1]!).length :=
      hpok.1.2
    have hmod5 : ((bucketBinsOf σ).get bIdx).1 % 5 = ((bucketBinsOf σ).get bIdx).1 := Nat.mod_eq_of_lt hbp5
    have hlb_eq : entryLB ((bucketBinsOf σ).get bIdx) =
        getLeftBinFast ((bucketBinsOf σ).get bIdx).1 ((bucketBinsOf σ).get bIdx).2 := by
      have htree := getLeftBinFast_eq ⟨((bucketBinsOf σ).get bIdx).1, hbp5⟩ ((bucketBinsOf σ).get bIdx).2 hl_lt
      unfold entryLB entryBp; simp only [hmod5]; exact htree.symm
    refine ⟨by rw [hbins_eq]; exact isStrictlySorted_nodup pairLT_irrefl pairLT_trans hbr_ok.1.2, hbp5, hl_lt, ?_, ?_⟩
    · unfold entryLB entryBp; simp only [hmod5]
      rw [getElem!_pos (allLeftBins[((bucketBinsOf σ).get bIdx).1]!) ((bucketBinsOf σ).get bIdx).2 hl_lt]
      exact List.getElem_mem hl_lt
    · rw [hlb_eq, ← hb_sig]; exact hpok.2.1

lemma c9aAltCompat {σ : Sig18} (z : C9aAlt σ) : sigCompat σ (c9aAltS z) := by
  have hp := bucketBinsOf_props z.bIdx
  have hcomp := hp.2.2.2.2
  unfold binCompatWithSig at hcomp
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hcomp
  rcases hcomp with ⟨hlen, hall⟩
  unfold sigCompat c9aAltS binS
  unfold sigToNatList at hlen hall
  simp only [List.length_map] at hlen
  apply List.ext_getElem
  · simp [hlen]
  · intro k h1 h2
    simp only [List.getElem_map]
    have hk1 : k < (sigToList σ).length := by simpa using h1
    have hk2 : k < (entryLB ((bucketBinsOf σ).get z.bIdx)).supKey.length := by omega
    have hmem : (idxOfTyp ((sigToList σ)[k]'hk1), (entryLB ((bucketBinsOf σ).get z.bIdx)).supKey[k]'hk2) ∈
        ((sigToList σ).map idxOfTyp).zip (entryLB ((bucketBinsOf σ).get z.bIdx)).supKey := by
      rw [List.mem_iff_getElem]
      exact ⟨k, by rw [List.length_zip, List.length_map]; omega, by simp⟩
    have hzm := hall _ hmem
    unfold toSupSrcRole
    dsimp only
    have hzm2 : (if ((sigToList σ)[k]'hk1).2 then 1 else 0) =
        ((entryLB ((bucketBinsOf σ).get z.bIdx)).supKey[k]'hk2).2 := by
      rw [← idxOfTyp_mod2]; exact hzm.2
    cases hb : ((sigToList σ)[k]'hk1).2
    · rw [hb] at hzm2; simp only [Bool.false_eq_true, ↓reduceIte] at hzm2; rw [← hzm2]; rfl
    · rw [hb] at hzm2; simp only [↓reduceIte] at hzm2; rw [← hzm2]; rfl

lemma c9aAlt_ext {σ : Sig18} (z₁ z₂ : C9aAlt σ)
    (hbp : c9aAltBp z₁ = c9aAltBp z₂)
    (hMC : c9aAltMC z₁ = c9aAltMC z₂)
    (hS : c9aAltS z₁ = c9aAltS z₂)
    (hT : c9aAltT z₁ = c9aAltT z₂)
    (hT' : c9aAltT' z₁ = c9aAltT' z₂)
    (hL : HEq z₁.reqL z₂.reqL)
    (hR : HEq z₁.reqR z₂.reqR) : z₁ = z₂ := by
  have hp1 := bucketBinsOf_props z₁.bIdx
  have hp2 := bucketBinsOf_props z₂.bIdx
  set p1 := (bucketBinsOf σ).get z₁.bIdx
  set p2 := (bucketBinsOf σ).get z₂.bIdx
  have hbp_val : p1.1 = p2.1 := by
    have hv := congrArg Fin.val hbp
    unfold c9aAltBp entryBp at hv; dsimp only at hv
    rwa [Nat.mod_eq_of_lt hp1.2.1, Nat.mod_eq_of_lt hp2.2.1] at hv
  let bp : Fin 5 := entryBp p1
  have hbp2_eq : entryBp p2 = bp := hbp.symm
  have hlv1 := leftBin_valid bp hp1.2.2.2.1
  have hlv2 := leftBin_valid bp (hbp2_eq ▸ hp2.2.2.2.1)
  have hm1 := leftBinModeShape_bounds hlv1.2.1
  have hm2 := leftBinModeShape_bounds hlv2.2.1
  have hmk_eq : (entryLB p1).modeKind = (entryLB p2).modeKind :=
    toModeCond_inj hm1.1 hm2.1 hMC
  have hsk_eq : (entryLB p1).supKey = (entryLB p2).supKey :=
    map_toSupSrcRole_inj hm1.2 hm2.2 hS
  have hrk_eq : (entryLB p1).reqKey = (entryLB p2).reqKey :=
    map_toPolKind_inj
      (fun q hq => ⟨by have := (hlv1.2.2.1 q hq).1; unfold numActivePols at this; omega, (hlv1.2.2.1 q hq).2.2⟩)
      (fun q hq => ⟨by have := (hlv2.2.2.1 q hq).1; unfold numActivePols at this; omega, (hlv2.2.2.1 q hq).2.2⟩) hT
  have hl_eq : p1.2 = p2.2 := by
    have hnd := leftBins_keys_nodup bp
    have hl1 : p1.2 < (allLeftBins[bp.val]!).length := by
      have hm : bp.val = p1.1 := Nat.mod_eq_of_lt hp1.2.1; rw [hm]; exact hp1.2.2.1
    have hl2 : p2.2 < (allLeftBins[bp.val]!).length := by
      have hm : bp.val = p2.1 := by rw [← hbp_val]; exact Nat.mod_eq_of_lt hp1.2.1
      rw [hm]; exact hp2.2.2.1
    have hget : ((allLeftBins[bp.val]!).map fun lb => (lb.modeKind, lb.supKey, lb.reqKey)).get ⟨p1.2, by simpa using hl1⟩ =
        ((allLeftBins[bp.val]!).map fun lb => (lb.modeKind, lb.supKey, lb.reqKey)).get ⟨p2.2, by simpa using hl2⟩ := by
      simp only [List.get_eq_getElem, List.getElem_map]
      have he1 : (allLeftBins[bp.val]!)[p1.2]'hl1 = entryLB p1 := by
        unfold entryLB; exact (getElem!_pos _ p1.2 hl1).symm
      have he2 : (allLeftBins[bp.val]!)[p2.2]'hl2 = entryLB p2 := by
        unfold entryLB; rw [hbp2_eq]; exact (getElem!_pos _ p2.2 hl2).symm
      rw [he1, he2, hmk_eq, hsk_eq, hrk_eq]
    have hc := (List.Nodup.get_inj_iff hnd).mp hget
    exact congrArg Fin.val hc
  have hp_eq : p1 = p2 := Prod.ext hbp_val hl_eq
  have hbIdx_eq : z₁.bIdx = z₂.bIdx := (List.Nodup.get_inj_iff hp1.1).mp hp_eq
  rcases z₁ with ⟨b1, r1, reqL1, reqR1⟩
  rcases z₂ with ⟨b2, r2, reqL2, reqR2⟩
  dsimp only at hbIdx_eq hT' hL hR
  subst hbIdx_eq
  have hrv1 := rightBin_valid (rightBlock (entryBp ((bucketBinsOf σ).get b1))) (List.get_mem _ r1)
  have hrv2 := rightBin_valid (rightBlock (entryBp ((bucketBinsOf σ).get b1))) (List.get_mem _ r2)
  have hRReqEq : ((allRightBins[(rightBlock (entryBp ((bucketBinsOf σ).get b1))).val]!).get r1).reqKey =
      ((allRightBins[(rightBlock (entryBp ((bucketBinsOf σ).get b1))).val]!).get r2).reqKey :=
    map_toPolKind_inj
      (fun q hq => ⟨by have := (hrv1.2.1 q hq).1; unfold numActivePols at this; omega, (hrv1.2.1 q hq).2.2⟩)
      (fun q hq => ⟨by have := (hrv2.2.1 q hq).1; unfold numActivePols at this; omega, (hrv2.2.1 q hq).2.2⟩) hT'
  have hr_eq : r1 = r2 := by
    have hnd := rightBins_keys_nodup (rightBlock (entryBp ((bucketBinsOf σ).get b1)))
    have hget : ((allRightBins[(rightBlock (entryBp ((bucketBinsOf σ).get b1))).val]!).map RightBin.reqKey).get (r1.cast (by simp)) =
        ((allRightBins[(rightBlock (entryBp ((bucketBinsOf σ).get b1))).val]!).map RightBin.reqKey).get (r2.cast (by simp)) := by
      simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]
      simpa [List.get_eq_getElem] using hRReqEq
    have hc := (List.Nodup.get_inj_iff hnd).mp hget
    exact Fin.ext (by simpa using congrArg Fin.val hc)
  subst hr_eq
  rw [heq_iff_eq] at hL hR
  subst hL; subst hR
  rfl

/-- Exact integer alternative weight `c9aN_alt σ z` (scaled by `G^6 = C9a.Bilateral.G6`). -/
def c9aN_alt (σ : Sig18) (z : C9aAlt σ) : ℕ :=
  let p := (bucketBinsOf σ).get z.bIdx
  let bp := entryBp p
  let lb := entryLB p
  let rb := (allRightBins[(rightBlock bp).val]!).get z.rIdx
  let wL := wtPolyFast vPowData lb.poly * c9aG ^ (2 - supScaleExp lb - lb.reqKey.length)
  let wR := wtPolyFast vPowData rb.poly * c9aG ^ (2 - rb.reqKey.length)
  let prodL := ∏ idx : Fin (binT lb).length,
    reqCostInt ((binT lb).get idx).1 (z.reqL idx).1 ((binT lb).get idx).2 (z.reqL idx).2
  let prodR := ∏ idx : Fin (binT' rb).length,
    reqCostInt ((binT' rb).get idx).1 (z.reqR idx).1 ((binT' rb).get idx).2 (z.reqR idx).2
  (supScaleNum (sigToNatList σ) lb * (wL * prodL)) * (wR * prodR)

/-- **Soundness of `c9aN_alt` (`CertifiedBilateralSystem.hN_le`)**:
    `(c9aN_alt σ z : ℝ) / G6 ≤ altExactWt z`! -/
theorem c9a_hN_le (σ : Sig18) (z : C9aAlt σ) :
    (c9aN_alt σ z : ℝ) / (C9a.Bilateral.G6 : ℝ) ≤
      (∑ r ∈ Finset.univ.filter (fun r : C9aLeftRow (leftBlock (c9aAltBp z)) =>
          c9aLeftModeCond r = c9aAltMC z ∧
          ((c9aLeftSupMarks r).map Prod.snd) = c9aAltS z ∧
          ((c9aLeftReqCalls r).map Prod.snd) = c9aAltT z),
        pwWeight recordBound (leftRowRemCode (leftBlock (c9aAltBp z)) r)) *
      (∑ r' ∈ Finset.univ.filter (fun r' : C9aRightRow (rightBlock (c9aAltBp z)) =>
          ((c9aRightReqCalls r').map Prod.snd) = c9aAltT' z),
        pwWeight recordBound (rightRowRemCode (rightBlock (c9aAltBp z)) r')) *
      c9aAltSupProb σ (c9aAltMC z) (c9aAltS z) *
      (∏ idx : Fin (c9aAltT z).length,
          let g := ((c9aAltT z).get idx).1
          let c := ((c9aAltT z).get idx).2
          let req := z.reqL idx
          let pools := c9aReqParPools g req.1
          c9aReqProb g req.1 * c9aJointClassWt recordBound g req.1 c req.2 *
            ∏ p : Fin pools.length,
              Option.elim (req.2 p) (1 : ℝ) (fun a => c9aX (pools.get p, a))) *
      (∏ idx : Fin (c9aAltT' z).length,
          let g := ((c9aAltT' z).get idx).1
          let c := ((c9aAltT' z).get idx).2
          let req := z.reqR idx
          let pools := c9aReqParPools g req.1
          c9aReqProb g req.1 * c9aJointClassWt recordBound g req.1 c req.2 *
            ∏ p : Fin pools.length,
              Option.elim (req.2 p) (1 : ℝ) (fun a => c9aX (pools.get p, a))) := by
  have hp := bucketBinsOf_props z.bIdx
  rw [G6_eq_G_pow_6]
  unfold c9aAltT' c9aAltBp c9aAltMC c9aAltS c9aAltT leftBlock
  dsimp only
  set p := (bucketBinsOf σ).get z.bIdx
  set bp := entryBp p
  set lb := entryLB p
  set rb := (allRightBins[(rightBlock bp).val]!).get z.rIdx
  have hlv := leftBin_valid bp hp.2.2.2.1
  have hrv := rightBin_valid (rightBlock bp) (List.get_mem _ z.rIdx)
  rw [leftTable_sum_eq bp hp.2.2.2.1,
      rightTable_sum_eq (rightBlock bp) (List.get_mem _ z.rIdx),
      ← supScaleNum_div_G_eq σ lb hlv.2.1 hp.2.2.2.2]
  unfold c9aN_alt
  dsimp only
  rw [wtPolyFast_eq hlv.2.2.2, wtPolyFast_eq hrv.2.2]
  have hG_pos : (0 : ℝ) < (c9aG : ℝ) := Nat.cast_pos.mpr (by unfold c9aG; decide)
  have hG_ne : (c9aG : ℝ) ≠ 0 := hG_pos.ne'
  have hexpL : supScaleExp lb + (2 - supScaleExp lb - lb.reqKey.length) + (binT lb).length + 1 = 3 := by
    have h1 : supScaleExp lb + lb.reqKey.length ≤ 2 := hlv.1; unfold binT; simp; omega
  have hexpR : (2 - rb.reqKey.length) + (binT' rb).length + 1 = 3 := by
    have h1 : rb.reqKey.length ≤ 2 := hrv.1; unfold binT'; simp; omega
  have hG6_split : (c9aG : ℝ) ^ 6 =
      ((c9aG : ℝ) ^ (2 - supScaleExp lb - lb.reqKey.length) * (c9aG : ℝ) ^ (2 - rb.reqKey.length)) *
      ((c9aG : ℝ) * (c9aG : ℝ) * (c9aG : ℝ) ^ (supScaleExp lb) *
       (c9aG : ℝ) ^ (binT lb).length * (c9aG : ℝ) ^ (binT' rb).length) := by
    rw [show (c9aG : ℝ) * (c9aG : ℝ) = (c9aG : ℝ) ^ 2 by ring]
    repeat rw [← pow_add]
    congr 1; omega
  have hcast_eq :
      (((supScaleNum (sigToNatList σ) lb *
         (wtPoly lb.poly * c9aG ^ (2 - supScaleExp lb - lb.reqKey.length) *
          ∏ idx : Fin (binT lb).length, reqCostInt ((binT lb).get idx).1 (z.reqL idx).1 ((binT lb).get idx).2 (z.reqL idx).2)) *
        (wtPoly rb.poly * c9aG ^ (2 - rb.reqKey.length) *
         ∏ idx : Fin (binT' rb).length, reqCostInt ((binT' rb).get idx).1 (z.reqR idx).1 ((binT' rb).get idx).2 (z.reqR idx).2) : ℕ) : ℝ) /
        ((c9aG ^ 6 : ℕ) : ℝ) =
      ((wtPoly lb.poly : ℝ) / (c9aG : ℝ)) *
      ((wtPoly rb.poly : ℝ) / (c9aG : ℝ)) *
      ((supScaleNum (sigToNatList σ) lb : ℝ) / (c9aG : ℝ) ^ (supScaleExp lb)) *
      (∏ idx : Fin (binT lb).length,
        (reqCostInt ((binT lb).get idx).1 (z.reqL idx).1 ((binT lb).get idx).2 (z.reqL idx).2 : ℝ) / (c9aG : ℝ)) *
      (∏ idx : Fin (binT' rb).length,
        (reqCostInt ((binT' rb).get idx).1 (z.reqR idx).1 ((binT' rb).get idx).2 (z.reqR idx).2 : ℝ) / (c9aG : ℝ)) := by
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib,
        Finset.prod_const, Finset.prod_const, Finset.card_univ, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin]
    push_cast
    rw [hG6_split]
    field_simp [hG_ne]
  rw [hcast_eq]
  have hprod_le_real : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ),
      (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) → ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
    intro ι _ s f g
    induction s using Finset.induction_on with
    | empty => intros; simp
    | @insert a s ha ih =>
      intro h0 hle
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have h0a := h0 a (Finset.mem_insert_self a s)
      have hlea := hle a (Finset.mem_insert_self a s)
      have h0s : ∀ i ∈ s, 0 ≤ f i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
      have hles : ∀ i ∈ s, f i ≤ g i := fun i hi => hle i (Finset.mem_insert_of_mem hi)
      exact mul_le_mul hlea (ih h0s hles) (Finset.prod_nonneg h0s) (le_trans h0a hlea)
  have h1 := wtPoly_div_G_le lb.poly
  have h2 := wtPoly_div_G_le rb.poly
  have h3 : (∏ idx : Fin (binT lb).length,
        (reqCostInt ((binT lb).get idx).1 (z.reqL idx).1 ((binT lb).get idx).2 (z.reqL idx).2 : ℝ) / (c9aG : ℝ)) ≤
      ∏ idx : Fin (binT lb).length,
        c9aReqProb ((binT lb).get idx).1 (z.reqL idx).1 *
        c9aJointClassWt recordBound ((binT lb).get idx).1 (z.reqL idx).1 ((binT lb).get idx).2 (z.reqL idx).2 *
        ∏ q : Fin (c9aReqParPools _ (z.reqL idx).1).length,
          Option.elim ((z.reqL idx).2 q) (1 : ℝ) (fun a => c9aX ((c9aReqParPools _ (z.reqL idx).1).get q, a)) :=
    hprod_le_real Finset.univ _ _ (fun idx _ => by positivity) fun idx _ =>
      reqCostInt_div_G_le ((binT lb).get idx).1 (z.reqL idx).1 ((binT lb).get idx).2 (z.reqL idx).2
  have h4 : (∏ idx : Fin (binT' rb).length,
        (reqCostInt ((binT' rb).get idx).1 (z.reqR idx).1 ((binT' rb).get idx).2 (z.reqR idx).2 : ℝ) / (c9aG : ℝ)) ≤
      ∏ idx : Fin (binT' rb).length,
        c9aReqProb ((binT' rb).get idx).1 (z.reqR idx).1 *
        c9aJointClassWt recordBound ((binT' rb).get idx).1 (z.reqR idx).1 ((binT' rb).get idx).2 (z.reqR idx).2 *
        ∏ q : Fin (c9aReqParPools _ (z.reqR idx).1).length,
          Option.elim ((z.reqR idx).2 q) (1 : ℝ) (fun a => c9aX ((c9aReqParPools _ (z.reqR idx).1).get q, a)) :=
    hprod_le_real Finset.univ _ _ (fun idx _ => by positivity) fun idx _ =>
      reqCostInt_div_G_le ((binT' rb).get idx).1 (z.reqR idx).1 ((binT' rb).get idx).2 (z.reqR idx).2
  have hnn2 : 0 ≤ (wtPoly rb.poly : ℝ) / (c9aG : ℝ) := by positivity
  have hnnS : 0 ≤ (supScaleNum (sigToNatList σ) lb : ℝ) / (c9aG : ℝ) ^ (supScaleExp lb) := by positivity
  have hnn3 : 0 ≤ ∏ idx : Fin (binT lb).length,
      (reqCostInt ((binT lb).get idx).1 (z.reqL idx).1 ((binT lb).get idx).2 (z.reqL idx).2 : ℝ) / (c9aG : ℝ) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hnn4 : 0 ≤ ∏ idx : Fin (binT' rb).length,
      (reqCostInt ((binT' rb).get idx).1 (z.reqR idx).1 ((binT' rb).get idx).2 (z.reqR idx).2 : ℝ) / (c9aG : ℝ) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hp1 : 0 ≤ polyEval recordBound lb.poly := polyEval_nonneg recordBound_pos.le _
  have hp2 : 0 ≤ polyEval recordBound rb.poly := polyEval_nonneg recordBound_pos.le _
  have hp3 : 0 ≤ ∏ idx : Fin (binT lb).length,
      c9aReqProb ((binT lb).get idx).1 (z.reqL idx).1 *
      c9aJointClassWt recordBound ((binT lb).get idx).1 (z.reqL idx).1 ((binT lb).get idx).2 (z.reqL idx).2 *
      ∏ q : Fin (c9aReqParPools _ (z.reqL idx).1).length,
        Option.elim ((z.reqL idx).2 q) (1 : ℝ) (fun a => c9aX ((c9aReqParPools _ (z.reqL idx).1).get q, a)) :=
    le_trans hnn3 h3
  exact mul_le_mul
    (mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 hnn2 hp1) hnnS)
      h3 hnn3 (mul_nonneg (mul_nonneg hp1 hp2) hnnS))
    h4 hnn4 (mul_nonneg (mul_nonneg (mul_nonneg hp1 hp2) hnnS) hp3)

/-! ### Factored 73-Vector Aggregation & Bit-for-Bit Match Against All 1,045 Listing Rows -/

lemma rightBlockNat_eq (bp : Fin 5) : rightBlockNat bp.val = (rightBlock bp).val := by
  fin_cases bp <;> rfl

private lemma rightBlockVecData_eq (b : Fin 5) :
    rightBlockVec vPowData b.val = rightBlockVecData b.val := by
  fin_cases b
  · exact rightBlockVec_ok_0
  · exact rightBlockVec_ok_1
  · exact rightBlockVec_ok_2
  · exact rightBlockVec_ok_3
  · exact rightBlockVec_ok_4

private lemma all_1045_agg_ok :
    (aggBuckets.zip C9a.Bilateral.allListingRows).all (fun (b, r) =>
      sumBucketBilinear b.sig b.bins == (r.valV, r.needs)) = true := by
  have hslice : ∀ (lo cnt : ℕ),
      ((((aggBuckets.drop lo).take cnt).zip ((C9a.Bilateral.allListingRows.drop lo).take cnt)).all
        (fun (b, r) => sumBucketBilinear b.sig b.bins == (r.valV, r.needs))) = true →
      ∀ (k : ℕ) (hk : k < (aggBuckets.zip C9a.Bilateral.allListingRows).length),
        lo ≤ k → k < lo + cnt →
        (fun (b, r) => sumBucketBilinear b.sig b.bins == (r.valV, r.needs))
          ((aggBuckets.zip C9a.Bilateral.allListingRows)[k]'hk) = true := by
    intro lo cnt hall k hk hlo hhi
    have hk1 : k < aggBuckets.length := by simp at hk; omega
    have hk2 : k < C9a.Bilateral.allListingRows.length := by simp at hk; omega
    have hmem : (aggBuckets[k]'hk1, C9a.Bilateral.allListingRows[k]'hk2) ∈
        ((aggBuckets.drop lo).take cnt).zip ((C9a.Bilateral.allListingRows.drop lo).take cnt) := by
      rw [List.mem_iff_getElem]
      exact ⟨k - lo, by simp; omega, by simp [show lo + (k - lo) = k by omega]⟩
    simpa [List.getElem_zip] using List.all_eq_true.mp hall _ hmem
  have hlen : (aggBuckets.zip C9a.Bilateral.allListingRows).length = 1045 := by
    have h1 := bucket_sigs_ok; unfold checkBucketSigs at h1
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    have h2 := C9a.Bilateral.all_1045_rows_indexed.1
    simp [h1.1.1, h2]
  rw [List.all_eq_true]
  intro p hp
  rw [List.mem_iff_getElem] at hp
  rcases hp with ⟨k, hk, rfl⟩
  have hk1045 : k < 1045 := hlen ▸ hk
  by_cases h0 : k < 131
  · exact hslice 0 131 all_1045_agg_ok_0 k hk (by omega) h0
  · by_cases h1 : k < 262
    · exact hslice 131 131 all_1045_agg_ok_1 k hk (by omega) h1
    · by_cases h2 : k < 393
      · exact hslice 262 131 all_1045_agg_ok_2 k hk (by omega) h2
      · by_cases h3 : k < 524
        · exact hslice 393 131 all_1045_agg_ok_3 k hk (by omega) h3
        · by_cases h4 : k < 655
          · exact hslice 524 131 all_1045_agg_ok_4 k hk (by omega) h4
          · by_cases h5 : k < 785
            · exact hslice 655 130 all_1045_agg_ok_5 k hk (by omega) h5
            · by_cases h6 : k < 915
              · exact hslice 785 130 all_1045_agg_ok_6 k hk (by omega) h6
              · exact hslice 915 130 all_1045_agg_ok_7 k hk (by omega) (by omega)

private lemma binMass73_eq_foldl (supExp : ℕ) (reqKey : List (ℕ × ℕ)) (p : Poly)
    (hlen : reqKey.length ≤ 2)
    (hreq : ∀ rc ∈ reqKey, (reqSumVecAt rc.1 rc.2).2.length = 72) :
    binMass73 vPowData supExp reqKey p =
      reqKey.foldl (fun acc rc => vCross73 acc (reqSumVecAt rc.1 rc.2))
        (wtPolyFast vPowData p * c9aG ^ (2 - supExp - reqKey.length), C9a.Bilateral.zeros72) := by
  have hcross_zero : ∀ (w : ℕ) (r : ℕ × List ℕ), r.2.length = 72 →
      vCross73 (w, C9a.Bilateral.zeros72) r = vScale73 w r := by
    intro w r hr; unfold vCross73 vScale73 C9a.Bilateral.zeros72; apply Prod.ext
    · rfl
    · apply List.ext_getElem
      · simp [hr]
      · intro k h1 h2
        simp only [List.getElem_zipWith, List.getElem_replicate, List.getElem_map, Nat.zero_mul, Nat.add_zero]
  have hcross_scale : ∀ (w : ℕ) (r1 r2 : ℕ × List ℕ), r1.2.length = 72 → r2.2.length = 72 →
      vCross73 (vScale73 w r1) r2 = vScale73 w (vCross73 r1 r2) := by
    intro w r1 r2 h1 h2; unfold vCross73 vScale73; apply Prod.ext
    · dsimp only; ring
    · apply List.ext_getElem
      · simp [h1, h2]
      · intro k hk1 hk2
        simp only [List.getElem_zipWith, List.getElem_map]; ring
  match reqKey with
  | [] => rfl
  | [rc1] =>
    unfold binMass73; simp only [List.foldl_cons, List.foldl_nil]
    exact (hcross_zero _ _ (hreq rc1 List.mem_cons_self)).symm
  | [rc1, rc2] =>
    unfold binMass73; simp only [List.foldl_cons, List.foldl_nil]
    rw [hcross_zero _ _ (hreq rc1 List.mem_cons_self),
        hcross_scale _ _ _ (hreq rc1 List.mem_cons_self) (hreq rc2 (List.mem_cons_of_mem _ List.mem_cons_self))]
  | _ :: _ :: _ :: _ => simp at hlen

private lemma binMass73_exact (supExp : ℕ) (reqKey : List (ℕ × ℕ)) (p : Poly)
    (hlen : reqKey.length ≤ 2)
    (hreq : ∀ rc ∈ reqKey, rc.1 < numActivePols ∧ c9aIsSupPol ⟨rc.1 % 192, Nat.mod_lt _ (by omega)⟩ = false ∧ rc.2 < 3) :
    let m := binMass73 vPowData supExp reqKey p
    let T := reqKey.map toPolKind
    let w0 := wtPolyFast vPowData p * c9aG ^ (2 - supExp - reqKey.length)
    m.2.length = 72 ∧
    m.1 = w0 * (∑ req : (idx : Fin T.length) → Σ inst : C9aReqInstr (T.get idx).1,
        Fin (c9aReqParPools _ inst).length → Option Role,
      ∏ idx : Fin T.length, reqCostInt (T.get idx).1 (req idx).1 (T.get idx).2 (req idx).2) ∧
    (∀ s : Typ, m.2[idxOfTyp s]! = w0 * (∑ req : (idx : Fin T.length) → Σ inst : C9aReqInstr (T.get idx).1,
        Fin (c9aReqParPools _ inst).length → Option Role,
      (∏ idx : Fin T.length, reqCostInt (T.get idx).1 (req idx).1 (T.get idx).2 (req idx).2) *
      (∑ idx : Fin T.length, singleReqDemand (T.get idx).1 (req idx).1 (req idx).2 s))) := by
  intro m T w0
  have hlen72 : ∀ rc ∈ reqKey, (reqSumVecAt rc.1 rc.2).2.length = 72 := by
    intro rc hrc
    have h1 := hreq rc hrc
    let g : Pol := ⟨rc.1 % 192, Nat.mod_lt _ (by omega)⟩
    let c : Fin 3 := ⟨rc.2 % 3, Nat.mod_lt _ (by omega)⟩
    have hg_val : g.val = rc.1 := Nat.mod_eq_of_lt (by have := h1.1; unfold numActivePols at this; omega)
    have hc_val : c.val = rc.2 := Nat.mod_eq_of_lt h1.2.2
    have hrs := (reqSumVecAt_exact g (by omega) h1.2.1 c).1
    rwa [hg_val, hc_val] at hrs
  have hm_eq : m = reqKey.foldl (fun acc rc => vCross73 acc (reqSumVecAt rc.1 rc.2)) (w0, C9a.Bilateral.zeros72) :=
    binMass73_eq_foldl supExp reqKey p hlen hlen72
  have hgen : ∀ (l : List (ℕ × ℕ)),
      (∀ rc ∈ l, rc.1 < numActivePols ∧ c9aIsSupPol ⟨rc.1 % 192, Nat.mod_lt _ (by omega)⟩ = false ∧ rc.2 < 3) →
      ∀ (acc : ℕ × List ℕ), acc.2.length = 72 →
      let res := l.foldl (fun a rc => vCross73 a (reqSumVecAt rc.1 rc.2)) acc
      let Tl := l.map toPolKind
      res.2.length = 72 ∧
      res.1 = acc.1 * (∑ req : (idx : Fin Tl.length) → Σ inst : C9aReqInstr (Tl.get idx).1,
          Fin (c9aReqParPools _ inst).length → Option Role,
        ∏ idx : Fin Tl.length, reqCostInt (Tl.get idx).1 (req idx).1 (Tl.get idx).2 (req idx).2) ∧
      (∀ s : Typ, res.2[idxOfTyp s]! =
        acc.1 * (∑ req : (idx : Fin Tl.length) → Σ inst : C9aReqInstr (Tl.get idx).1,
            Fin (c9aReqParPools _ inst).length → Option Role,
          (∏ idx : Fin Tl.length, reqCostInt (Tl.get idx).1 (req idx).1 (Tl.get idx).2 (req idx).2) *
          (∑ idx : Fin Tl.length, singleReqDemand (Tl.get idx).1 (req idx).1 (req idx).2 s)) +
        acc.2[idxOfTyp s]! * (∑ req : (idx : Fin Tl.length) → Σ inst : C9aReqInstr (Tl.get idx).1,
            Fin (c9aReqParPools _ inst).length → Option Role,
          ∏ idx : Fin Tl.length, reqCostInt (Tl.get idx).1 (req idx).1 (Tl.get idx).2 (req idx).2)) := by
    intro l
    induction l with
    | nil => intro _ acc hacc; refine ⟨hacc, by simp, fun s => by simp⟩
    | cons rc rest ih =>
      intro hl acc hacc
      have hrc := hl rc List.mem_cons_self
      have hrest := fun q hq => hl q (List.mem_cons_of_mem _ hq)
      let g : Pol := (toPolKind rc).1
      let c : Fin 3 := (toPolKind rc).2
      have hg_val : g.val = rc.1 := Nat.mod_eq_of_lt (by have := hrc.1; unfold numActivePols at this; omega)
      have hc_val : c.val = rc.2 := Nat.mod_eq_of_lt hrc.2.2
      have hrs := reqSumVecAt_exact g (by omega) hrc.2.1 c
      rw [hg_val, hc_val] at hrs
      have hstep := ih hrest (vCross73 acc (reqSumVecAt rc.1 rc.2)) (vCross73_len hacc hrs.1)
      let Tcons := (rc :: rest).map toPolKind
      let Trest := rest.map toPolKind
      let HeadTy := Σ inst : C9aReqInstr g, Fin (c9aReqParPools g inst).length → Option Role
      let TailTy := (idx : Fin Trest.length) → Σ inst : C9aReqInstr (Trest.get idx).1,
          Fin (c9aReqParPools _ inst).length → Option Role
      let eSplit : ((idx : Fin Tcons.length) → Σ inst : C9aReqInstr (Tcons.get idx).1,
          Fin (c9aReqParPools _ inst).length → Option Role) ≃ (HeadTy × TailTy) :=
        { toFun := fun f => (f ⟨0, by simp [Tcons]⟩, fun idx => f ⟨idx.val + 1, by simp [Tcons]; exact (by simpa [Trest] using idx.isLt)⟩)
          invFun := fun p idx =>
            match idx with
            | ⟨0, _⟩ => p.1
            | ⟨k + 1, hk⟩ => p.2 ⟨k, by simp [Tcons, Trest] at hk ⊢; omega⟩
          left_inv := fun f => by funext ⟨k, hk⟩; cases k <;> rfl
          right_inv := fun ⟨h, t⟩ => by ext <;> rfl }
      have hhead_wt : (reqSumVecAt rc.1 rc.2).1 = ∑ x : HeadTy, reqCostInt g x.1 c x.2 := by
        rw [hrs.2.1, Fintype.sum_sigma]
      have hhead_dem : ∀ s : Typ, (reqSumVecAt rc.1 rc.2).2[idxOfTyp s]! =
          ∑ x : HeadTy, reqCostInt g x.1 c x.2 * singleReqDemand g x.1 x.2 s := by
        intro s; rw [hrs.2.2 s, Fintype.sum_sigma]
      have hprod_split : ∀ (x : HeadTy) (y : TailTy),
          (∏ idx : Fin Tcons.length, reqCostInt (Tcons.get idx).1 ((eSplit.symm (x, y)) idx).1
            (Tcons.get idx).2 ((eSplit.symm (x, y)) idx).2) =
          reqCostInt g x.1 c x.2 *
            (∏ idx : Fin Trest.length, reqCostInt (Trest.get idx).1 (y idx).1 (Trest.get idx).2 (y idx).2) := by
        intro x y
        let ec : Fin (Trest.length + 1) ≃ Fin Tcons.length := finCongr (by simp [Tcons, Trest])
        rw [← Equiv.prod_comp ec, Fin.prod_univ_succ]; rfl
      have hsum_split : ∀ (x : HeadTy) (y : TailTy) (s : Typ),
          (∑ idx : Fin Tcons.length, singleReqDemand (Tcons.get idx).1 ((eSplit.symm (x, y)) idx).1
            ((eSplit.symm (x, y)) idx).2 s) =
          singleReqDemand g x.1 x.2 s +
            (∑ idx : Fin Trest.length, singleReqDemand (Trest.get idx).1 (y idx).1 (y idx).2 s) := by
        intro x y s
        let ec : Fin (Trest.length + 1) ≃ Fin Tcons.length := finCongr (by simp [Tcons, Trest])
        rw [← Equiv.sum_comp ec, Fin.sum_univ_succ]; rfl
      refine ⟨hstep.1, ?_, fun s => ?_⟩
      · simp only [List.foldl_cons]
        rw [hstep.2.1]
        change (acc.1 * (reqSumVecAt rc.1 rc.2).1) * _ = _
        rw [hhead_wt, mul_assoc, Finset.sum_mul_sum]
        congr 1
        rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => (hprod_split x y).symm
      · simp only [List.foldl_cons]
        rw [hstep.2.2 s]
        change (acc.1 * (reqSumVecAt rc.1 rc.2).1) * _ +
            (vCross73 acc (reqSumVecAt rc.1 rc.2)).2[idxOfTyp s]! * _ = _
        rw [vCross73_get hacc hrs.1 (idxOfTyp_lt s), hhead_wt, hhead_dem s]
        have htot_eq :
            (∑ req : (idx : Fin Tcons.length) → Σ inst : C9aReqInstr (Tcons.get idx).1,
                Fin (c9aReqParPools _ inst).length → Option Role,
              ∏ idx : Fin Tcons.length, reqCostInt (Tcons.get idx).1 (req idx).1 (Tcons.get idx).2 (req idx).2) =
            (∑ x : HeadTy, reqCostInt g x.1 c x.2) *
            (∑ y : TailTy, ∏ idx : Fin Trest.length,
              reqCostInt (Trest.get idx).1 (y idx).1 (Trest.get idx).2 (y idx).2) := by
          rw [Finset.sum_mul_sum, ← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hprod_split x y
        have hdem_eq :
            (∑ req : (idx : Fin Tcons.length) → Σ inst : C9aReqInstr (Tcons.get idx).1,
                Fin (c9aReqParPools _ inst).length → Option Role,
              (∏ idx : Fin Tcons.length, reqCostInt (Tcons.get idx).1 (req idx).1 (Tcons.get idx).2 (req idx).2) *
              (∑ idx : Fin Tcons.length, singleReqDemand (Tcons.get idx).1 (req idx).1 (req idx).2 s)) =
            (∑ x : HeadTy, reqCostInt g x.1 c x.2) *
            (∑ y : TailTy, (∏ idx : Fin Trest.length,
              reqCostInt (Trest.get idx).1 (y idx).1 (Trest.get idx).2 (y idx).2) *
              (∑ idx : Fin Trest.length, singleReqDemand (Trest.get idx).1 (y idx).1 (y idx).2 s)) +
            (∑ x : HeadTy, reqCostInt g x.1 c x.2 * singleReqDemand g x.1 x.2 s) *
            (∑ y : TailTy, ∏ idx : Fin Trest.length,
              reqCostInt (Trest.get idx).1 (y idx).1 (Trest.get idx).2 (y idx).2) := by
          rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
          have hpair : ∀ x : HeadTy, ∀ y : TailTy,
              (∏ idx : Fin Tcons.length, reqCostInt (Tcons.get idx).1 ((eSplit.symm (x, y)) idx).1
                (Tcons.get idx).2 ((eSplit.symm (x, y)) idx).2) *
              (∑ idx : Fin Tcons.length, singleReqDemand (Tcons.get idx).1 ((eSplit.symm (x, y)) idx).1
                ((eSplit.symm (x, y)) idx).2 s) =
              reqCostInt g x.1 c x.2 *
                ((∏ idx : Fin Trest.length, reqCostInt (Trest.get idx).1 (y idx).1 (Trest.get idx).2 (y idx).2) *
                 (∑ idx : Fin Trest.length, singleReqDemand (Trest.get idx).1 (y idx).1 (y idx).2 s)) +
              (reqCostInt g x.1 c x.2 * singleReqDemand g x.1 x.2 s) *
                (∏ idx : Fin Trest.length, reqCostInt (Trest.get idx).1 (y idx).1 (Trest.get idx).2 (y idx).2) := by
            intro x y; rw [hprod_split x y, hsum_split x y s]; ring
          simp_rw [hpair, Finset.sum_add_distrib]
          rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
        rw [htot_eq, hdem_eq]; ring
  have hres := hgen reqKey hreq (w0, C9a.Bilateral.zeros72) List.length_replicate
  rw [hm_eq]
  refine ⟨hres.1, hres.2.1, fun s => ?_⟩
  have hz0 : C9a.Bilateral.zeros72[idxOfTyp s]! = 0 := replicate_zero72_getElem! (idxOfTyp s) (idxOfTyp_lt s)
  have h2 := hres.2.2 s
  rw [hz0, Nat.zero_mul, Nat.add_zero] at h2
  exact h2

private lemma binMass73_zero_imp (supExp : ℕ) (reqKey : List (ℕ × ℕ)) (p : Poly)
    (hlen : reqKey.length ≤ 2)
    (hreq : ∀ rc ∈ reqKey, rc.1 < numActivePols ∧ c9aIsSupPol ⟨rc.1 % 192, Nat.mod_lt _ (by omega)⟩ = false ∧ rc.2 < 3)
    (h0 : (binMass73 vPowData supExp reqKey p).1 = 0) :
    ∀ s : Typ, (binMass73 vPowData supExp reqKey p).2[idxOfTyp s]! = 0 := by
  have hbm := binMass73_exact supExp reqKey p hlen hreq
  intro s
  rw [hbm.2.2 s]
  rw [hbm.2.1] at h0
  rcases Nat.mul_eq_zero.mp h0 with hw0 | hsum0
  · rw [hw0, Nat.zero_mul]
  · rw [Finset.sum_eq_zero_iff] at hsum0
    have hz : (∑ req : (idx : Fin (reqKey.map toPolKind).length) →
        Σ inst : C9aReqInstr ((reqKey.map toPolKind).get idx).1,
        Fin (c9aReqParPools _ inst).length → Option Role,
        (∏ idx : Fin (reqKey.map toPolKind).length,
          reqCostInt ((reqKey.map toPolKind).get idx).1 (req idx).1 ((reqKey.map toPolKind).get idx).2 (req idx).2) *
        (∑ idx : Fin (reqKey.map toPolKind).length,
          singleReqDemand ((reqKey.map toPolKind).get idx).1 (req idx).1 (req idx).2 s)) = 0 := by
      apply Finset.sum_eq_zero; intro req hmem
      rw [hsum0 req hmem, Nat.zero_mul]
    rw [hz, Nat.mul_zero]

private lemma rightBlockVec_exact (b : Fin 5) :
    let rv := rightBlockVec vPowData b.val
    rv.2.length = 72 ∧
    rv.1 = (∑ rIdx : Fin (allRightBins[b.val]!).length,
      let rb := (allRightBins[b.val]!).get rIdx
      wtPolyFast vPowData rb.poly * c9aG ^ (2 - rb.reqKey.length) *
        ∑ reqR : (idx : Fin (binT' rb).length) → Σ inst : C9aReqInstr ((binT' rb).get idx).1,
          Fin (c9aReqParPools _ inst).length → Option Role,
        ∏ idx : Fin (binT' rb).length,
          reqCostInt ((binT' rb).get idx).1 (reqR idx).1 ((binT' rb).get idx).2 (reqR idx).2) ∧
    (∀ s : Typ, rv.2[idxOfTyp s]! =
      ∑ rIdx : Fin (allRightBins[b.val]!).length,
        let rb := (allRightBins[b.val]!).get rIdx
        wtPolyFast vPowData rb.poly * c9aG ^ (2 - rb.reqKey.length) *
          ∑ reqR : (idx : Fin (binT' rb).length) → Σ inst : C9aReqInstr ((binT' rb).get idx).1,
            Fin (c9aReqParPools _ inst).length → Option Role,
          (∏ idx : Fin (binT' rb).length,
            reqCostInt ((binT' rb).get idx).1 (reqR idx).1 ((binT' rb).get idx).2 (reqR idx).2) *
          (∑ idx : Fin (binT' rb).length,
            singleReqDemand ((binT' rb).get idx).1 (reqR idx).1 (reqR idx).2 s)) := by
  have hfold : ∀ (l : List (Fin (allRightBins[b.val]!).length)),
      let res := (l.map fun i => (allRightBins[b.val]!).get i).foldr
        (fun rb acc => vAdd73 (binMass73 vPowData 0 rb.reqKey rb.poly) acc) zero73
      res.2.length = 72 ∧
      res.1 = (l.map fun i => (binMass73 vPowData 0 ((allRightBins[b.val]!).get i).reqKey
        ((allRightBins[b.val]!).get i).poly).1).sum ∧
      (∀ s : Typ, res.2[idxOfTyp s]! = (l.map fun i => (binMass73 vPowData 0
        ((allRightBins[b.val]!).get i).reqKey ((allRightBins[b.val]!).get i).poly).2[idxOfTyp s]!).sum) := by
    intro l; induction l with
    | nil =>
      refine ⟨List.length_replicate, rfl, fun s => replicate_zero72_getElem! (idxOfTyp s) (idxOfTyp_lt s)⟩
    | cons i is ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      have hrv := rightBin_valid b (List.get_mem _ i)
      have hbm := binMass73_exact 0 ((allRightBins[b.val]!).get i).reqKey ((allRightBins[b.val]!).get i).poly hrv.1 hrv.2.1
      refine ⟨vAdd73_len hbm.1 ih.1, ?_, fun s => ?_⟩
      · change _ + _ = _; rw [ih.2.1]
      · rw [vAdd73_get hbm.1 ih.1 (idxOfTyp_lt s), ih.2.2 s]
  have hfr : (List.finRange (allRightBins[b.val]!).length).map (fun i => (allRightBins[b.val]!).get i) =
      allRightBins[b.val]! := by apply List.ext_getElem <;> simp
  have hr := hfold (List.finRange (allRightBins[b.val]!).length)
  rw [hfr] at hr
  refine ⟨hr.1, ?_, fun s => ?_⟩
  · unfold rightBlockVec; rw [hr.2.1, Fin.sum_univ_def]
    congr 1; apply List.map_congr_left
    intro i _
    have hrv := rightBin_valid b (List.get_mem _ i)
    exact (binMass73_exact 0 ((allRightBins[b.val]!).get i).reqKey
      ((allRightBins[b.val]!).get i).poly hrv.1 hrv.2.1).2.1
  · unfold rightBlockVec; rw [hr.2.2 s, Fin.sum_univ_def]
    congr 1; apply List.map_congr_left
    intro i _
    have hrv := rightBin_valid b (List.get_mem _ i)
    exact (binMass73_exact 0 ((allRightBins[b.val]!).get i).reqKey
      ((allRightBins[b.val]!).get i).poly hrv.1 hrv.2.1).2.2 s

/-- Exact parent demand of `z : C9aAlt σ` for type `s` (matching `BilateralSystem.altParDemand`). -/
def c9aAltParDemand {σ : Sig18} (z : C9aAlt σ) (s : Typ) : ℕ :=
  (∑ idx : Fin (c9aAltT z).length, singleReqDemand ((c9aAltT z).get idx).1 (z.reqL idx).1 (z.reqL idx).2 s) +
  (∑ idx : Fin (c9aAltT' z).length, singleReqDemand ((c9aAltT' z).get idx).1 (z.reqR idx).1 (z.reqR idx).2 s)

private lemma find?_of_nodup_mem {α : Type*} [BEq α] [LawfulBEq α] {β : Type*} (f : β → α)
    {l : List β} (hnd : (l.map f).Nodup) {x : β} (hx : x ∈ l) :
    l.find? (fun y => f y == f x) = some x := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases hx with
    | head => simp
    | tail _ hmem =>
      have hne : f a ≠ f x := fun e => hnd.1 (e ▸ List.mem_map.mpr ⟨x, hmem, rfl⟩)
      simp [beq_false_of_ne hne, ih hnd.2 hmem]

/-- **Master Bilinear Direct-Bucket Aggregation Theorem**: For EVERY paired
    `(b, r) ∈ aggBuckets.zip allListingRows` with `σ := natListToSig r.sig`,
    `sumBucketBilinear b.sig b.bins` equals the EXACT
    `(∑ z : C9aAlt σ, c9aN_alt σ z, ∑ z : C9aAlt σ, c9aN_alt σ z * c9aAltParDemand z s)`! -/
theorem sumBucketBilinear_exact {b : AggBucket} {r : C9a.Bilateral.ListingRow}
    (hbr : (b, r) ∈ aggBuckets.zip C9a.Bilateral.allListingRows) :
    let σ := natListToSig r.sig
    let agg := sumBucketBilinear b.sig b.bins
    agg.2.length = 72 ∧
    agg.1 = (∑ z : C9aAlt σ, c9aN_alt σ z) ∧
    (∀ s : Typ, agg.2[idxOfTyp s]! = ∑ z : C9aAlt σ, c9aN_alt σ z * c9aAltParDemand z s) := by
  intro σ agg
  have hbs := bucket_sigs_ok; unfold checkBucketSigs at hbs
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hbs
  have hlen_zip : aggBuckets.length = C9a.Bilateral.allListingRows.length := hbs.1.1
  have hnd_rows : (C9a.Bilateral.allListingRows.map C9a.Bilateral.ListingRow.sig).Nodup :=
    isStrictlySorted_nodup listNatLT_irrefl listNatLT_trans hbs.1.2
  have hsig_map : aggBuckets.map AggBucket.sig = C9a.Bilateral.allListingRows.map C9a.Bilateral.ListingRow.sig :=
    map_eq_of_zip_all hlen_zip fun p hp => (hbs.2 p hp).1.1.1.1.1.1
  have hnd_bkt : (aggBuckets.map AggBucket.sig).Nodup := by rw [hsig_map]; exact hnd_rows
  have hbr_ok := hbs.2 (b, r) hbr
  have hb_mem : b ∈ aggBuckets := (List.of_mem_zip hbr).1
  have hsig_eq_r : b.sig = r.sig := hbr_ok.1.1.1.1.1.1
  have hsig_nat : sigToNatList σ = b.sig := by
    rw [hsig_eq_r]
    exact sigToNatList_natListToSig hbr_ok.1.1.1.1.1.2 hbr_ok.1.1.1.1.2
  have hbins_eq : bucketBinsOf σ = b.bins := by
    unfold bucketBinsOf
    rw [hsig_nat, find?_of_nodup_mem AggBucket.sig hnd_bkt hb_mem]
  let pairTerm (p : ℕ × ℕ) : ℕ × List ℕ :=
    let bp := entryBp p
    let lb := entryLB p
    vCross73
      (vScale73 (supScaleNum b.sig lb) (binMass73 vPowData (supScaleExp lb) lb.reqKey lb.poly))
      (rightBlockVec vPowData (rightBlock bp).val)
  have hpair_props : ∀ (bIdx : Fin (bucketBinsOf σ).length),
      let p := (bucketBinsOf σ).get bIdx
      (pairTerm p).2.length = 72 ∧
      (pairTerm p).1 =
        (∑ rIdx : Fin (allRightBins[(rightBlock (entryBp p)).val]!).length,
         ∑ reqL : (idx : Fin (binT (entryLB p)).length) → Σ inst : C9aReqInstr ((binT (entryLB p)).get idx).1,
           Fin (c9aReqParPools _ inst).length → Option Role,
         ∑ reqR : (idx : Fin (binT' ((allRightBins[(rightBlock (entryBp p)).val]!).get rIdx)).length) →
           Σ inst : C9aReqInstr ((binT' ((allRightBins[(rightBlock (entryBp p)).val]!).get rIdx)).get idx).1,
           Fin (c9aReqParPools _ inst).length → Option Role,
         c9aN_alt σ ⟨bIdx, rIdx, reqL, reqR⟩) ∧
      (∀ s : Typ, (pairTerm p).2[idxOfTyp s]! =
        ∑ rIdx : Fin (allRightBins[(rightBlock (entryBp p)).val]!).length,
        ∑ reqL : (idx : Fin (binT (entryLB p)).length) → Σ inst : C9aReqInstr ((binT (entryLB p)).get idx).1,
          Fin (c9aReqParPools _ inst).length → Option Role,
        ∑ reqR : (idx : Fin (binT' ((allRightBins[(rightBlock (entryBp p)).val]!).get rIdx)).length) →
          Σ inst : C9aReqInstr ((binT' ((allRightBins[(rightBlock (entryBp p)).val]!).get rIdx)).get idx).1,
          Fin (c9aReqParPools _ inst).length → Option Role,
        c9aN_alt σ ⟨bIdx, rIdx, reqL, reqR⟩ *
          c9aAltParDemand (⟨bIdx, rIdx, reqL, reqR⟩ : C9aAlt σ) s) := by
    intro bIdx
    have hp := bucketBinsOf_props bIdx
    set p := (bucketBinsOf σ).get bIdx
    set bp := entryBp p
    set lb := entryLB p
    have hlv := leftBin_valid bp hp.2.2.2.1
    have hlen_lb : lb.reqKey.length ≤ 2 := by have h1 := hlv.1; dsimp only [lb]; omega
    have hbmL := binMass73_exact (supScaleExp lb) lb.reqKey lb.poly hlen_lb hlv.2.2.1
    have hrvR := rightBlockVec_exact (rightBlock bp)
    have hscL := vScale73_len (supScaleNum b.sig lb) hbmL.1
    have hfactor_sum : ∀ {α β : Type} [Fintype α] [Fintype β] (c a b' : ℕ) (f : α → ℕ) (g : β → ℕ),
        (c * (a * ∑ x : α, f x)) * (b' * ∑ y : β, g y) =
          ∑ x : α, ∑ y : β, (c * (a * f x)) * (b' * g y) := by
      intro α β _ _ c a b' f g
      rw [Finset.mul_sum (a := a), Finset.mul_sum (a := c), Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum (a := b'), Finset.mul_sum]
    refine ⟨vCross73_len hscL hrvR.1, ?_, fun s => ?_⟩
    · unfold pairTerm vCross73 vScale73; dsimp only
      rw [hbmL.2.1, hrvR.2.1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun rIdx _ => ?_
      dsimp only
      rw [hfactor_sum]
      refine Finset.sum_congr rfl fun reqL _ => Finset.sum_congr rfl fun reqR _ => ?_
      unfold c9aN_alt binT; rw [hsig_nat]
    · unfold pairTerm
      have hmul_rIdx : ∀ (a : ℕ) (f : Fin (allRightBins[(rightBlock bp).val]!).length → ℕ),
          a * ∑ rIdx, f rIdx = ∑ rIdx, a * f rIdx := fun a f => Finset.mul_sum _ _ _
      rw [vCross73_get hscL hrvR.1 (idxOfTyp_lt s),
          vScale73_get _ hbmL.1 (idxOfTyp_lt s),
          show (vScale73 (supScaleNum b.sig lb) (binMass73 vPowData (supScaleExp lb) lb.reqKey lb.poly)).1 =
            supScaleNum b.sig lb * (binMass73 vPowData (supScaleExp lb) lb.reqKey lb.poly).1 from rfl,
          hbmL.2.1, hbmL.2.2 s, hrvR.2.1, hrvR.2.2 s,
          hmul_rIdx, hmul_rIdx, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun rIdx _ => ?_
      dsimp only
      rw [hfactor_sum, hfactor_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun reqL _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun reqR _ => ?_
      unfold c9aN_alt c9aAltParDemand c9aAltT c9aAltT' c9aAltBp binT
      rw [hsig_nat]; dsimp only [p, bp, lb]; ring
  -- Relate `sumBucketForBp b.sig bp.val l` to the `bp`-fiber sum over any sublist `l` of valid pairs!
  have hsum_bp : ∀ (bp : Fin 5) (l : List (ℕ × ℕ)),
      (∀ p ∈ l, p.1 < 5 ∧ p.2 < (allLeftBins[p.1]!).length) →
      let lv := sumBucketForBp b.sig bp.val l
      lv.2.length = 72 ∧
      (lv.1 = 0 → ∀ s : Typ, lv.2[idxOfTyp s]! = 0) ∧
      lv.1 = (l.map fun p => if entryBp p = bp then
        (vScale73 (supScaleNum b.sig (entryLB p))
          (binMass73 vPowData (supScaleExp (entryLB p)) (entryLB p).reqKey (entryLB p).poly)).1 else 0).sum ∧
      (∀ s : Typ, lv.2[idxOfTyp s]! = (l.map fun p => if entryBp p = bp then
        (vScale73 (supScaleNum b.sig (entryLB p))
          (binMass73 vPowData (supScaleExp (entryLB p)) (entryLB p).reqKey (entryLB p).poly)).2[idxOfTyp s]! else 0).sum) := by
    intro bp l
    induction l with
    | nil =>
      intro _
      refine ⟨List.length_replicate, fun _ s => replicate_zero72_getElem! (idxOfTyp s) (idxOfTyp_lt s),
        rfl, fun s => replicate_zero72_getElem! (idxOfTyp s) (idxOfTyp_lt s)⟩
    | cons p rest ih =>
      intro hl
      rcases p with ⟨bp0, lIdx0⟩
      have hp0 := hl (bp0, lIdx0) List.mem_cons_self
      have hrest := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
      dsimp only at hrest ⊢
      simp only [sumBucketForBp, List.map_cons, List.sum_cons]
      have heb_eq : entryBp (bp0, lIdx0) = bp ↔ bp0 = bp.val := by
        unfold entryBp; constructor
        · intro h; have hv := congrArg Fin.val h; dsimp only at hv; rwa [Nat.mod_eq_of_lt hp0.1] at hv
        · intro h; apply Fin.ext; dsimp only; rw [Nat.mod_eq_of_lt hp0.1]; exact h
      by_cases hbe : bp0 = bp.val
      · subst hbe
        have heb : entryBp (bp.val, lIdx0) = bp := heb_eq.mpr rfl
        have htree := getLeftBinFast_eq bp lIdx0 hp0.2
        have hlb_eq : entryLB (bp.val, lIdx0) = getLeftBinFast bp.val lIdx0 := by
          unfold entryLB; rw [heb, htree]
        have hlb_mem : entryLB (bp.val, lIdx0) ∈ allLeftBins[bp.val]! := by
          unfold entryLB; rw [heb, getElem!_pos (allLeftBins[bp.val]!) lIdx0 hp0.2]; exact List.getElem_mem hp0.2
        have hlv := leftBin_valid bp hlb_mem
        have hlen_l : (entryLB (bp.val, lIdx0)).reqKey.length ≤ 2 := by have := hlv.1; omega
        have hbm := binMass73_exact (supScaleExp (entryLB (bp.val, lIdx0)))
          (entryLB (bp.val, lIdx0)).reqKey (entryLB (bp.val, lIdx0)).poly hlen_l hlv.2.2.1
        have hsc_len := vScale73_len (supScaleNum b.sig (entryLB (bp.val, lIdx0))) hbm.1
        simp only [beq_self_eq_true, ↓reduceIte, heb, ← hlb_eq]
        refine ⟨vAdd73_len hsc_len hrest.1, ?_, ?_, fun s => ?_⟩
        · intro h0 s
          unfold vAdd73 vScale73 at h0; dsimp only at h0
          have hz_sc : (vScale73 (supScaleNum b.sig (entryLB (bp.val, lIdx0)))
              (binMass73 vPowData (supScaleExp (entryLB (bp.val, lIdx0)))
                (entryLB (bp.val, lIdx0)).reqKey (entryLB (bp.val, lIdx0)).poly)).2[idxOfTyp s]! = 0 := by
            rw [vScale73_get _ hbm.1 (idxOfTyp_lt s)]
            have hprod0 : supScaleNum b.sig (entryLB (bp.val, lIdx0)) *
                (binMass73 vPowData (supScaleExp (entryLB (bp.val, lIdx0)))
                  (entryLB (bp.val, lIdx0)).reqKey (entryLB (bp.val, lIdx0)).poly).1 = 0 := by omega
            rcases Nat.mul_eq_zero.mp hprod0 with hsc0 | hbm0
            · rw [hsc0, Nat.zero_mul]
            · rw [binMass73_zero_imp _ _ _ hlen_l hlv.2.2.1 hbm0 s, Nat.mul_zero]
          rw [vAdd73_get hsc_len hrest.1 (idxOfTyp_lt s), hz_sc, hrest.2.1 (by omega) s]
        · change _ + _ = _; rw [hrest.2.2.1]
        · rw [vAdd73_get hsc_len hrest.1 (idxOfTyp_lt s), hrest.2.2.2 s]
      · have hbf : (bp0 == bp.val) = false := beq_false_of_ne hbe
        have hebf : entryBp (bp0, lIdx0) ≠ bp := fun h => hbe (heb_eq.mp h)
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, hebf, Nat.zero_add]
        exact hrest
  have hbins_valid : ∀ p ∈ b.bins, p.1 < 5 ∧ p.2 < (allLeftBins[p.1]!).length := by
    intro p hp; exact (hbr_ok.2 p hp).1
  -- Combine the 5 `bp` fibers via bilinearity of `vCross73`!
  have hbp_cross : ∀ bp : Fin 5,
      let lv := sumBucketForBp b.sig bp.val b.bins
      let rv := rightBlockVecData (rightBlockNat bp.val)
      let term := if lv.1 == 0 then zero73 else vCross73 lv rv
      term.2.length = 72 ∧
      term.1 = (b.bins.map fun p => if entryBp p = bp then (pairTerm p).1 else 0).sum ∧
      (∀ s : Typ, term.2[idxOfTyp s]! = (b.bins.map fun p => if entryBp p = bp then (pairTerm p).2[idxOfTyp s]! else 0).sum) := by
    intro bp
    have hsb := hsum_bp bp b.bins hbins_valid
    set lv := sumBucketForBp b.sig bp.val b.bins
    have hrv_eq : rightBlockVecData (rightBlockNat bp.val) = rightBlockVec vPowData (rightBlock bp).val := by
      rw [rightBlockNat_eq bp, ← rightBlockVecData_eq (rightBlock bp)]
    have hrv_len : (rightBlockVecData (rightBlockNat bp.val)).2.length = 72 := by
      rw [hrv_eq]; exact (rightBlockVec_exact (rightBlock bp)).1
    have hsum_mul : ∀ (c : ℕ) (l : List ℕ), l.sum * c = (l.map (· * c)).sum := by
      intro c l; induction l with | nil => simp | cons a as ihl => simp [ihl, Nat.add_mul]
    have hadd_map : ∀ {α : Type} (f g : α → ℕ) (l : List α),
        (l.map f).sum + (l.map g).sum = (l.map fun x => f x + g x).sum := by
      intro _ f g l; induction l with | nil => simp | cons a as ihl => simp only [List.map_cons, List.sum_cons, ← ihl]; omega
    have hvc_1 : (vCross73 lv (rightBlockVecData (rightBlockNat bp.val))).1 =
        (b.bins.map fun p => if entryBp p = bp then (pairTerm p).1 else 0).sum := by
      change lv.1 * (rightBlockVecData (rightBlockNat bp.val)).1 = _
      rw [hsb.2.2.1, hrv_eq, hsum_mul, List.map_map]
      congr 1; apply List.map_congr_left
      intro p _; dsimp only [Function.comp_apply]
      by_cases hpb : entryBp p = bp
      · simp only [hpb, ↓reduceIte, pairTerm, vCross73]
      · simp [hpb]
    have hvc_2 : ∀ s : Typ, (vCross73 lv (rightBlockVecData (rightBlockNat bp.val))).2[idxOfTyp s]! =
        (b.bins.map fun p => if entryBp p = bp then (pairTerm p).2[idxOfTyp s]! else 0).sum := by
      intro s
      rw [vCross73_get hsb.1 hrv_len (idxOfTyp_lt s), hsb.2.2.1, hsb.2.2.2 s, hrv_eq,
          hsum_mul, hsum_mul, List.map_map, List.map_map, hadd_map]
      congr 1; apply List.map_congr_left
      intro p hp; dsimp only [Function.comp_apply]
      by_cases hpb : entryBp p = bp
      · have hpv := hbins_valid p hp
        have hlb_mem : entryLB p ∈ allLeftBins[(entryBp p).val]! := by
          unfold entryLB; rw [show (entryBp p).val = p.1 from Nat.mod_eq_of_lt hpv.1,
            getElem!_pos (allLeftBins[p.1]!) p.2 hpv.2]; exact List.getElem_mem hpv.2
        have hlv := leftBin_valid (entryBp p) hlb_mem
        have hlen_l : (entryLB p).reqKey.length ≤ 2 := by have := hlv.1; omega
        have hbm := binMass73_exact (supScaleExp (entryLB p)) (entryLB p).reqKey (entryLB p).poly hlen_l hlv.2.2.1
        have hsc_len := vScale73_len (supScaleNum b.sig (entryLB p)) hbm.1
        have hrv_p : (rightBlockVec vPowData (rightBlock bp).val).2.length = 72 := by
          rw [← hpb]; exact (rightBlockVec_exact (rightBlock (entryBp p))).1
        simp only [hpb, ↓reduceIte, pairTerm]
        rw [vCross73_get hsc_len hrv_p (idxOfTyp_lt s)]
      · simp [hpb]
    by_cases h0 : (lv.1 == 0) = true
    · have hl0 : lv.1 = 0 := beq_iff_eq.mp h0
      simp only [h0, ↓reduceIte]
      refine ⟨List.length_replicate, ?_, fun s => ?_⟩
      · rw [← hvc_1]; simp [zero73, vCross73, hl0]
      · rw [← hvc_2 s, vCross73_get hsb.1 hrv_len (idxOfTyp_lt s), hl0, hsb.2.1 hl0 s]
        unfold zero73 C9a.Bilateral.zeros72; dsimp only
        rw [replicate_zero72_getElem! (idxOfTyp s) (idxOfTyp_lt s)]; simp
    · have h0f : (lv.1 == 0) = false := Bool.eq_false_iff.mpr h0
      simp only [h0f, Bool.false_eq_true, ↓reduceIte]
      exact ⟨vCross73_len hsb.1 hrv_len, hvc_1, hvc_2⟩
  -- Unfold `sumBucketBilinear` over `[0, 1, 2, 3, 4]` and sum the 5 fibers!
  have hstep_fold : ∀ (acc : ℕ × List ℕ) (bp : Fin 5), acc.2.length = 72 →
      let lv := sumBucketForBp b.sig bp.val b.bins
      let next := if lv.1 == 0 then acc else vAdd73 acc (vCross73 lv (rightBlockVecData (rightBlockNat bp.val)))
      let term := if lv.1 == 0 then zero73 else vCross73 lv (rightBlockVecData (rightBlockNat bp.val))
      next.2.length = 72 ∧
      next.1 = acc.1 + term.1 ∧
      ∀ s : Typ, next.2[idxOfTyp s]! = acc.2[idxOfTyp s]! + term.2[idxOfTyp s]! := by
    intro acc bp hacc
    have hbc := hbp_cross bp
    by_cases h0 : ((sumBucketForBp b.sig bp.val b.bins).1 == 0) = true
    · simp only [h0, ↓reduceIte]
      refine ⟨hacc, by simp [zero73], fun s => ?_⟩
      change acc.2[idxOfTyp s]! = acc.2[idxOfTyp s]! + (List.replicate 72 (0 : ℕ))[idxOfTyp s]!
      rw [replicate_zero72_getElem! (idxOfTyp s) (idxOfTyp_lt s), Nat.add_zero]
    · have h0f : ((sumBucketForBp b.sig bp.val b.bins).1 == 0) = false := Bool.eq_false_iff.mpr h0
      simp only [h0f, Bool.false_eq_true, ↓reduceIte] at hbc ⊢
      exact ⟨vAdd73_len hacc hbc.1, rfl, fun s => vAdd73_get hacc hbc.1 (idxOfTyp_lt s)⟩
  let acc0 := zero73
  have ha0 : acc0.2.length = 72 := List.length_replicate
  have hs0 := hstep_fold acc0 ⟨0, by omega⟩ ha0
  have hs1 := hstep_fold _ ⟨1, by omega⟩ hs0.1
  have hs2 := hstep_fold _ ⟨2, by omega⟩ hs1.1
  have hs3 := hstep_fold _ ⟨3, by omega⟩ hs2.1
  have hs4 := hstep_fold _ ⟨4, by omega⟩ hs3.1
  have hsum_alt : ∀ F : C9aAlt σ → ℕ,
      (∑ z : C9aAlt σ, F z) =
      ∑ bIdx : Fin (bucketBinsOf σ).length,
        ∑ rIdx : Fin (allRightBins[(rightBlock (entryBp ((bucketBinsOf σ).get bIdx))).val]!).length,
          ∑ reqL : (idx : Fin (binT (entryLB ((bucketBinsOf σ).get bIdx))).length) →
            Σ inst : C9aReqInstr ((binT (entryLB ((bucketBinsOf σ).get bIdx))).get idx).1,
            Fin (c9aReqParPools _ inst).length → Option Role,
          ∑ reqR : (idx : Fin (binT' ((allRightBins[(rightBlock (entryBp ((bucketBinsOf σ).get bIdx))).val]!).get rIdx)).length) →
            Σ inst : C9aReqInstr ((binT' ((allRightBins[(rightBlock (entryBp ((bucketBinsOf σ).get bIdx))).val]!).get rIdx)).get idx).1,
            Fin (c9aReqParPools _ inst).length → Option Role,
          F ⟨bIdx, rIdx, reqL, reqR⟩ := by
    intro F
    rw [← Equiv.sum_comp (c9aAltEquiv σ).symm]
    simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
    rfl
  have hsplit5 : ∀ (f : ℕ × ℕ → ℕ),
      (b.bins.map fun p => if entryBp p = ⟨0, by omega⟩ then f p else 0).sum +
      (b.bins.map fun p => if entryBp p = ⟨1, by omega⟩ then f p else 0).sum +
      (b.bins.map fun p => if entryBp p = ⟨2, by omega⟩ then f p else 0).sum +
      (b.bins.map fun p => if entryBp p = ⟨3, by omega⟩ then f p else 0).sum +
      (b.bins.map fun p => if entryBp p = ⟨4, by omega⟩ then f p else 0).sum =
      (b.bins.map f).sum := by
    intro f
    have hadd_map : ∀ (g h : ℕ × ℕ → ℕ) (l : List (ℕ × ℕ)),
        (l.map g).sum + (l.map h).sum = (l.map fun x => g x + h x).sum := by
      intro g h l; induction l with | nil => simp | cons a as ihl => simp only [List.map_cons, List.sum_cons, ← ihl]; omega
    rw [hadd_map, hadd_map, hadd_map, hadd_map]
    congr 1; apply List.map_congr_left
    intro p _
    match h1 : entryBp p with
    | ⟨0, _⟩ => simp
    | ⟨1, _⟩ => simp
    | ⟨2, _⟩ => simp
    | ⟨3, _⟩ => simp
    | ⟨4, _⟩ => simp
  have hlist_to_fin : ∀ (f : ℕ × ℕ → ℕ),
      (b.bins.map f).sum = ∑ bIdx : Fin (bucketBinsOf σ).length, f ((bucketBinsOf σ).get bIdx) := by
    intro f
    rw [Fin.sum_univ_def, ← hbins_eq]
    congr 1; apply List.ext_getElem <;> simp [List.get_eq_getElem]
  have hrange5 : List.range 5 = [0, 1, 2, 3, 4] := rfl
  have hagg_def : agg =
      ([0, 1, 2, 3, 4].foldl (fun a bp =>
        let lv := sumBucketForBp b.sig bp b.bins
        if lv.1 == 0 then a
        else vAdd73 a (vCross73 lv (rightBlockVecData (rightBlockNat bp)))) zero73) := by
    dsimp only [agg]; unfold sumBucketBilinear; rw [hrange5]
  rw [hagg_def]
  simp only [List.foldl_cons, List.foldl_nil]
  refine ⟨hs4.1, ?_, fun s => ?_⟩
  · rw [hs4.2.1, hs3.2.1, hs2.2.1, hs1.2.1, hs0.2.1]
    change 0 + _ + _ + _ + _ + _ = _
    simp only [Nat.zero_add,
      (hbp_cross ⟨0, by omega⟩).2.1, (hbp_cross ⟨1, by omega⟩).2.1,
      (hbp_cross ⟨2, by omega⟩).2.1, (hbp_cross ⟨3, by omega⟩).2.1,
      (hbp_cross ⟨4, by omega⟩).2.1]
    rw [hsplit5, hlist_to_fin, hsum_alt]
    exact Finset.sum_congr rfl fun bIdx _ => (hpair_props bIdx).2.1
  · rw [hs4.2.2 s, hs3.2.2 s, hs2.2.2 s, hs1.2.2 s, hs0.2.2 s]
    have hz0 : acc0.2[idxOfTyp s]! = 0 := replicate_zero72_getElem! (idxOfTyp s) (idxOfTyp_lt s)
    rw [hz0]
    simp only [Nat.zero_add,
      (hbp_cross ⟨0, by omega⟩).2.2 s, (hbp_cross ⟨1, by omega⟩).2.2 s,
      (hbp_cross ⟨2, by omega⟩).2.2 s, (hbp_cross ⟨3, by omega⟩).2.2 s,
      (hbp_cross ⟨4, by omega⟩).2.2 s]
    rw [hsplit5, hlist_to_fin, hsum_alt]
    exact Finset.sum_congr rfl fun bIdx _ => (hpair_props bIdx).2.2 s

/-! ## 8. Active Signatures (1,045), `hV_pos`, `hZ_eq`, `hB_eq`, `hBalance`, and `hGain` -/

def c9aActiveSigs : Finset Sig18 :=
  (C9a.Bilateral.allListingRows.map fun r => natListToSig r.sig).toFinset

def c9aC_sig (σ : Sig18) : ℕ :=
  if σ ∈ c9aActiveSigs then C9a.Bilateral.rowC (sigToNatList σ) else 0

def c9aB (s : Typ) : ℕ := C9a.Bilateral.certDemandArr[idxOfTyp s]!

lemma c9aActiveSigs_nonempty : c9aActiveSigs.Nonempty := by
  have hlen := C9a.Bilateral.all_1045_rows_indexed.1
  cases h : C9a.Bilateral.allListingRows with
  | nil => rw [h] at hlen; simp at hlen
  | cons r rs => exact ⟨natListToSig r.sig, by unfold c9aActiveSigs; rw [h]; simp⟩

lemma listingRow_props {r : C9a.Bilateral.ListingRow} (hr : r ∈ C9a.Bilateral.allListingRows) :
    r.sig.length ≤ 2 ∧ (∀ t ∈ r.sig, t < 72) ∧ 0 < r.valV ∧ 0 < C9a.Bilateral.rowC r.sig ∧
    (∑ z : C9aAlt (natListToSig r.sig), c9aN_alt (natListToSig r.sig) z) = r.valV ∧
    (∀ s : Typ, (∑ z : C9aAlt (natListToSig r.sig),
        c9aN_alt (natListToSig r.sig) z * c9aAltParDemand z s) = r.needs[idxOfTyp s]!) := by
  have hbs := bucket_sigs_ok; unfold checkBucketSigs at hbs
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hbs
  have hok := all_1045_agg_ok
  simp only [List.all_eq_true, beq_iff_eq] at hok
  rcases mem_zip_of_mem_right hbs.1.1 hr with ⟨b, hbr⟩
  have hbr_ok := hbs.2 (b, r) hbr
  have hagg_eq := hok (b, r) hbr
  have hagg := sumBucketBilinear_exact hbr
  rw [hagg_eq] at hagg
  exact ⟨hbr_ok.1.1.1.1.1.2, hbr_ok.1.1.1.1.2, hbr_ok.1.1.1.2, hbr_ok.1.1.2,
    hagg.2.1.symm, fun s => (hagg.2.2 s).symm⟩

lemma activeSigs_mem_iff (σ : Sig18) :
    σ ∈ c9aActiveSigs ↔ ∃ r ∈ C9a.Bilateral.allListingRows, natListToSig r.sig = σ := by
  unfold c9aActiveSigs; simp

lemma c9aC_pos (σ : Sig18) (hσ : σ ∈ c9aActiveSigs) : 0 < c9aC_sig σ := by
  rcases (activeSigs_mem_iff σ).mp hσ with ⟨r, hr, rfl⟩
  have hp := listingRow_props hr
  unfold c9aC_sig; simp only [hσ, ↓reduceIte, sigToNatList_natListToSig hp.1 hp.2.1]
  exact hp.2.2.2.1

lemma c9aC_zero (σ : Sig18) (hσ : σ ∉ c9aActiveSigs) : c9aC_sig σ = 0 := by
  unfold c9aC_sig; simp only [hσ, ↓reduceIte]

lemma c9aV_pos (σ : Sig18) (hσ : σ ∈ c9aActiveSigs) : 0 < ∑ z : C9aAlt σ, c9aN_alt σ z := by
  rcases (activeSigs_mem_iff σ).mp hσ with ⟨r, hr, rfl⟩
  have hp := listingRow_props hr
  rw [hp.2.2.2.2.1]; exact hp.2.2.1

lemma c9aZ_pos : 0 < C9a.Bilateral.certTotal := by
  have hd := C9a.Bilateral.demand_and_pools_consistent
  unfold C9a.Bilateral.checkDemandAndPools at hd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
  have h1 := hd.1.1.2; have h2 := hd.1.2; omega

lemma c9aB_pos (s : Typ) : 0 < c9aB s := by
  have hd := C9a.Bilateral.demand_and_pools_consistent
  unfold C9a.Bilateral.checkDemandAndPools at hd
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
  have hlen : C9a.Bilateral.certDemandArr.size = 72 := certDemandArr_size_eq
  have hmem : c9aB s ∈ C9a.Bilateral.certDemand := by
    rw [← hd.1.1.1.1]
    unfold c9aB
    have hlt : idxOfTyp s < C9a.Bilateral.certDemandArr.size := by have := idxOfTyp_lt s; omega
    rw [getElem!_pos C9a.Bilateral.certDemandArr (idxOfTyp s) hlt]
    exact Array.getElem_mem_toList hlt
  exact hd.1.1.1.2 (c9aB s) hmem

lemma c9aB_pool_eq (k : Pool) :
    c9aB (k, false) + c9aB (k, true) = C9a.Bilateral.perWidthArr[k.val]! := by
  have hd := C9a.Bilateral.demand_and_pools_consistent
  unfold C9a.Bilateral.checkDemandAndPools at hd
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hd
  have hk := hd.2 k.val (List.mem_range.mpr k.isLt)
  unfold c9aB idxOfTyp
  simpa using hk.symm

private lemma evalRowsAcc_to_sums :
    ∀ (rows : List C9a.Bilateral.ListingRow) (ok : Bool) (z : ℕ) (b rq : List ℕ),
      (∀ r ∈ rows, r.needs.length = 72 ∧ r.sig.length ≤ 2 ∧ ∀ t ∈ r.sig, t < 72) →
      b.length = 72 → rq.length = 72 →
      let res := C9a.Bilateral.evalRowsAcc rows ok z b rq
      res.2.1 = z + (rows.map fun r => C9a.Bilateral.rowC r.sig * r.valV).sum ∧
      res.2.2.1.length = 72 ∧ res.2.2.2.length = 72 ∧
      (∀ t < 72, res.2.2.1[t]! = b[t]! + (rows.map fun r => C9a.Bilateral.rowC r.sig * r.valV * r.sig.count t).sum) ∧
      (∀ t < 72, res.2.2.2[t]! = rq[t]! + (rows.map fun r => C9a.Bilateral.rowC r.sig * r.needs[t]!).sum) := by
  intro rows
  induction rows with
  | nil => intro ok z b rq _ hb hrq; refine ⟨by simp [C9a.Bilateral.evalRowsAcc], hb, hrq, fun _ _ => by simp [C9a.Bilateral.evalRowsAcc], fun _ _ => by simp [C9a.Bilateral.evalRowsAcc]⟩
  | cons r rs ih =>
    intro ok z b rq hall hb hrq
    have hr := hall r List.mem_cons_self
    have hrs := fun q hq => hall q (List.mem_cons_of_mem _ hq)
    unfold C9a.Bilateral.evalRowsAcc; dsimp only
    have hb'_len : (C9a.Bilateral.addSupply r.sig (C9a.Bilateral.rowC r.sig * r.valV) b).length = 72 := by
      unfold C9a.Bilateral.addSupply; split <;> simp [addAtIdx_len', hb]
    have hrq'_len : (C9a.Bilateral.vecAddScaled (C9a.Bilateral.rowC r.sig) rq r.needs).length = 72 := by
      have aux : ∀ c (u v : List ℕ), u.length = v.length → (C9a.Bilateral.vecAddScaled c u v).length = u.length := by
        intro c u; induction u with
        | nil => intro v h; cases v <;> simp [C9a.Bilateral.vecAddScaled]
        | cons x xs ihu => intro v h; cases v with | nil => simp at h | cons y ys => simp [C9a.Bilateral.vecAddScaled, ihu ys (by simpa using h)]
      rw [aux _ rq r.needs (by omega), hrq]
    have hnext := ih (ok && C9a.Bilateral.rowPos r.sig) (z + C9a.Bilateral.rowC r.sig * r.valV)
      (C9a.Bilateral.addSupply r.sig (C9a.Bilateral.rowC r.sig * r.valV) b)
      (C9a.Bilateral.vecAddScaled (C9a.Bilateral.rowC r.sig) rq r.needs) hrs hb'_len hrq'_len
    refine ⟨?_, hnext.2.1, hnext.2.2.1, fun t ht => ?_, fun t ht => ?_⟩
    · rw [hnext.1]; simp; omega
    · rw [hnext.2.2.2.1 t ht]
      have hsup_get : (C9a.Bilateral.addSupply r.sig (C9a.Bilateral.rowC r.sig * r.valV) b)[t]! =
          b[t]! + C9a.Bilateral.rowC r.sig * r.valV * r.sig.count t := by
        match hsig : r.sig with
        | [] => simp [C9a.Bilateral.addSupply]
        | [t1] =>
          simp only [C9a.Bilateral.addSupply, addAtIdx_get' t1 _ b t (by omega), List.count_singleton]
          by_cases h : t = t1
          · subst h; simp
          · simp [h, beq_false_of_ne (Ne.symm h)]
        | [t1, t2] =>
          simp only [C9a.Bilateral.addSupply]
          rw [addAtIdx_get' t2 _ _ t (by rw [addAtIdx_len']; omega),
              addAtIdx_get' t1 _ b t (by omega), List.count_cons, List.count_singleton]
          by_cases h1 : t = t1 <;> by_cases h2 : t = t2
          · subst h1; subst h2; simp; ring
          · subst h1; have hne : t2 ≠ t := Ne.symm h2; simp [h2, hne, beq_false_of_ne]
          · subst h2; have hne : t1 ≠ t := Ne.symm h1; simp [h1, hne, beq_false_of_ne]
          · simp [h1, h2, beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2)]
        | _ :: _ :: _ :: _ => rw [hsig] at hr; simp at hr
      rw [hsup_get]; simp; omega
    · rw [hnext.2.2.2.2 t ht]
      have hsc_get : ∀ c (u v : List ℕ) (k : ℕ), u.length = v.length → k < u.length →
          (C9a.Bilateral.vecAddScaled c u v)[k]! = u[k]! + c * v[k]! := by
        intro c u; induction u with
        | nil => intro v k _ hk; simp at hk
        | cons x xs ihu =>
          intro v k hlen hk; cases v with
          | nil => simp at hlen
          | cons y ys =>
            cases k with
            | zero => simp [C9a.Bilateral.vecAddScaled]
            | succ k' =>
              simp only [C9a.Bilateral.vecAddScaled, List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ]
              simp only [← List.getElem!_eq_getElem?_getD]
              exact ihu ys k' (by simpa using hlen) (by simp at hk; omega)
      rw [hsc_get _ rq r.needs t (by omega) (by omega)]; simp; omega

private lemma sum_activeSigs_eq_list_sum (F : Sig18 → ℕ) :
    (∑ σ ∈ c9aActiveSigs, F σ) =
      (C9a.Bilateral.allListingRows.map fun r => F (natListToSig r.sig)).sum := by
  have hnd_sig : (C9a.Bilateral.allListingRows.map C9a.Bilateral.ListingRow.sig).Nodup := by
    have hok := bucket_sigs_ok; unfold checkBucketSigs at hok
    simp only [Bool.and_eq_true] at hok
    exact isStrictlySorted_nodup listNatLT_irrefl listNatLT_trans hok.1.2
  have hnd : (C9a.Bilateral.allListingRows.map fun r => natListToSig r.sig).Nodup := by
    apply List.Nodup.of_map sigToNatList
    rw [List.map_map]
    have heq : (C9a.Bilateral.allListingRows.map (sigToNatList ∘ fun r => natListToSig r.sig)) =
        C9a.Bilateral.allListingRows.map C9a.Bilateral.ListingRow.sig := by
      apply List.map_congr_left
      intro r hr
      have hp := listingRow_props hr
      exact sigToNatList_natListToSig hp.1 hp.2.1
    rwa [heq]
  unfold c9aActiveSigs
  rw [List.sum_toFinset _ hnd, List.map_map]; rfl

private lemma listingRows_needs_len :
    ∀ r ∈ C9a.Bilateral.allListingRows, r.needs.length = 72 ∧ r.sig.length ≤ 2 ∧ ∀ t ∈ r.sig, t < 72 := by
  intro r hr
  have hp := listingRow_props hr
  exact ⟨beq_iff_eq.mp (List.all_eq_true.mp listingRows_needs_len_ok r hr), hp.1, hp.2.1⟩

private lemma evalRows_eq_acc (rows : List C9a.Bilateral.ListingRow) :
    C9a.Bilateral.evalRows rows =
      C9a.Bilateral.evalRowsAcc rows true 0 C9a.Bilateral.zeros72 C9a.Bilateral.zeros72 := rfl

private lemma evalRows_proj {rows : List C9a.Bilateral.ListingRow} {z : ℕ} {b rq : List ℕ}
    (heq : C9a.Bilateral.evalRows rows = (true, z, b, rq))
    (hlen : ∀ r ∈ rows, r.needs.length = 72 ∧ r.sig.length ≤ 2 ∧ ∀ t ∈ r.sig, t < 72) :
    z = (rows.map fun r => C9a.Bilateral.rowC r.sig * r.valV).sum ∧
    (∀ t < 72, b[t]! = (rows.map fun r => C9a.Bilateral.rowC r.sig * r.valV * r.sig.count t).sum) ∧
    (∀ t < 72, rq[t]! = (rows.map fun r => C9a.Bilateral.rowC r.sig * r.needs[t]!).sum) := by
  have hsum := evalRowsAcc_to_sums rows true 0 C9a.Bilateral.zeros72 C9a.Bilateral.zeros72 hlen rfl rfl
  rw [evalRows_eq_acc] at heq
  have h1 : (C9a.Bilateral.evalRowsAcc rows true 0 C9a.Bilateral.zeros72 C9a.Bilateral.zeros72).2.1 = z := by rw [heq]
  have h2 : (C9a.Bilateral.evalRowsAcc rows true 0 C9a.Bilateral.zeros72 C9a.Bilateral.zeros72).2.2.1 = b := by rw [heq]
  have h3 : (C9a.Bilateral.evalRowsAcc rows true 0 C9a.Bilateral.zeros72 C9a.Bilateral.zeros72).2.2.2 = rq := by rw [heq]
  refine ⟨by rw [← h1, hsum.1, Nat.zero_add], fun t ht => ?_, fun t ht => ?_⟩
  · rw [← h2, hsum.2.2.2.1 t ht, show C9a.Bilateral.zeros72[t]! = 0 from replicate_zero72_getElem! t ht, Nat.zero_add]
  · rw [← h3, hsum.2.2.2.2 t ht, show C9a.Bilateral.zeros72[t]! = 0 from replicate_zero72_getElem! t ht, Nat.zero_add]

/-- **Exact Partition Sum `Z` (`BilateralSystem.hZ_eq`)**! -/
theorem c9a_hZ_eq :
    C9a.Bilateral.certTotal =
      ∑ σ ∈ c9aActiveSigs, c9aC_sig σ * ∑ z : C9aAlt σ, c9aN_alt σ z := by
  have hproj := evalRows_proj C9a.Bilateral.exact_1045_bilateral_equilibrium listingRows_needs_len
  rw [hproj.1, sum_activeSigs_eq_list_sum]
  exact congrArg List.sum (List.map_congr_left fun r hr => by
    have hp := listingRow_props hr
    have hmem : natListToSig r.sig ∈ c9aActiveSigs := (activeSigs_mem_iff _).mpr ⟨r, hr, rfl⟩
    unfold c9aC_sig
    simp only [hmem, ↓reduceIte, sigToNatList_natListToSig hp.1 hp.2.1, hp.2.2.2.2.1])

/-- **Exact 72-Type Supply `B s` (`BilateralSystem.hB_eq`)**! -/
theorem c9a_hB_eq (s : Typ) :
    c9aB s = ∑ σ ∈ c9aActiveSigs, c9aC_sig σ * (∑ z : C9aAlt σ, c9aN_alt σ z) * sigMult σ s := by
  have hproj := evalRows_proj C9a.Bilateral.exact_1045_bilateral_equilibrium listingRows_needs_len
  have hd := C9a.Bilateral.demand_and_pools_consistent
  unfold C9a.Bilateral.checkDemandAndPools at hd
  simp only [Bool.and_eq_true, beq_iff_eq] at hd
  have hBs : c9aB s = C9a.Bilateral.certDemand[idxOfTyp s]! := by
    rw [← hd.1.1.1.1]; unfold c9aB
    have hlen : C9a.Bilateral.certDemandArr.size = 72 := certDemandArr_size_eq
    have hlt : idxOfTyp s < C9a.Bilateral.certDemandArr.size := by have := idxOfTyp_lt s; omega
    simp [getElem!_pos C9a.Bilateral.certDemandArr (idxOfTyp s) hlt,
      List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show idxOfTyp s < C9a.Bilateral.certDemandArr.toList.length by simpa using hlt)]
  rw [hBs, hproj.2.1 (idxOfTyp s) (idxOfTyp_lt s), sum_activeSigs_eq_list_sum]
  exact congrArg List.sum (List.map_congr_left fun r hr => by
    have hp := listingRow_props hr
    have hmem : natListToSig r.sig ∈ c9aActiveSigs := (activeSigs_mem_iff _).mpr ⟨r, hr, rfl⟩
    unfold c9aC_sig
    simp only [hmem, ↓reduceIte, sigToNatList_natListToSig hp.1 hp.2.1, hp.2.2.2.2.1,
        sigMult_eq_count])

/-- **Exact 72-Type Bilateral Equilibrium (`CertifiedBilateralSystem.hBalance`)**! -/
theorem c9a_hBalance (s : Typ) :
    c9aB s = ∑ σ ∈ c9aActiveSigs, c9aC_sig σ * ∑ z : C9aAlt σ, c9aN_alt σ z * c9aAltParDemand z s := by
  have hproj := evalRows_proj C9a.Bilateral.exact_1045_bilateral_equilibrium listingRows_needs_len
  have hd := C9a.Bilateral.demand_and_pools_consistent
  unfold C9a.Bilateral.checkDemandAndPools at hd
  simp only [Bool.and_eq_true, beq_iff_eq] at hd
  have hBs : c9aB s = C9a.Bilateral.certDemand[idxOfTyp s]! := by
    rw [← hd.1.1.1.1]; unfold c9aB
    have hlen : C9a.Bilateral.certDemandArr.size = 72 := certDemandArr_size_eq
    have hlt : idxOfTyp s < C9a.Bilateral.certDemandArr.size := by have := idxOfTyp_lt s; omega
    simp [getElem!_pos C9a.Bilateral.certDemandArr (idxOfTyp s) hlt,
      List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show idxOfTyp s < C9a.Bilateral.certDemandArr.toList.length by simpa using hlt)]
  rw [hBs, hproj.2.2 (idxOfTyp s) (idxOfTyp_lt s), sum_activeSigs_eq_list_sum]
  exact congrArg List.sum (List.map_congr_left fun r hr => by
    have hp := listingRow_props hr
    have hmem : natListToSig r.sig ∈ c9aActiveSigs := (activeSigs_mem_iff _).mpr ⟨r, hr, rfl⟩
    unfold c9aC_sig
    simp only [hmem, ↓reduceIte, sigToNatList_natListToSig hp.1 hp.2.1, hp.2.2.2.2.2 s])

/-- **Strict Gain Floor `ρ = 1 + 10⁻¹² > 1` (`CertifiedBilateralSystem.hGain`)**! -/
theorem c9a_hGain (σ : Sig18) (hσ : σ ∈ c9aActiveSigs) :
    (1 : ℝ) + (10 : ℝ)⁻¹ ^ 12 ≤
      ((C9a.Bilateral.certTotal : ℝ) / ((C9a.Bilateral.G6 : ℝ) * (c9aC_sig σ : ℝ))) *
        ((sigToList σ).map fun s =>
          (c9aB s : ℝ) / (((c9aB (s.1, false) + c9aB (s.1, true) : ℕ) : ℝ) * c9aX s)).prod := by
  rcases (activeSigs_mem_iff σ).mp hσ with ⟨r, hr, rfl⟩
  have hp := listingRow_props hr
  have hg := C9a.Bilateral.all_1045_gain_floors_verified
  have hrg := hg.1 r hr
  have hmin : 10 ^ 23 < C9a.Bilateral.minGainFloor := hg.2
  unfold C9a.Bilateral.checkRowGain at hrg
  dsimp only at hrg
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at hrg
  set c := C9a.Bilateral.rowC r.sig
  have hC_eq : c9aC_sig (natListToSig r.sig) = c := by
    unfold c9aC_sig; simp only [hσ, ↓reduceIte, sigToNatList_natListToSig hp.1 hp.2.1]; rfl
  rw [hC_eq]
  have hD_eq : C9a.Bilateral.D = c9aD := rfl
  have hD_pos : (0 : ℝ) < (c9aD : ℝ) := Nat.cast_pos.mpr (by unfold c9aD; decide)
  have hgs_eq : C9a.Bilateral.gainScale = 10 ^ 35 := rfl
  have hratio : ∀ (num den : ℕ), 0 < den → den < num →
      C9a.Bilateral.minGainFloor ≤ ((num - den) * C9a.Bilateral.gainScale) / den →
      (1 : ℝ) + (10 : ℝ)⁻¹ ^ 12 ≤ (num : ℝ) / (den : ℝ) := by
    intro num den hden hlt hfl
    have hmul_nat : (10 ^ 23 : ℕ) * den ≤ (num - den) * 10 ^ 35 := by
      have h1 : C9a.Bilateral.minGainFloor * den ≤ (((num - den) * 10 ^ 35) / den) * den :=
        Nat.mul_le_mul_right den (by simpa [hgs_eq] using hfl)
      have h2 := Nat.div_mul_le_self ((num - den) * 10 ^ 35) den
      have h3 : (10 ^ 23 : ℕ) * den ≤ C9a.Bilateral.minGainFloor * den :=
        Nat.mul_le_mul_right den (le_of_lt hmin)
      omega
    have hmul_real : ((10 : ℝ) ^ 23) * (den : ℝ) ≤ ((num : ℝ) - (den : ℝ)) * (10 : ℝ) ^ 35 := by
      have hsub : ((num - den : ℕ) : ℝ) = (num : ℝ) - (den : ℝ) := Nat.cast_sub (le_of_lt hlt)
      have hr : (((10 ^ 23 * den : ℕ) : ℝ)) ≤ (((num - den) * 10 ^ 35 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hmul_nat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, hsub] at hr
      simpa using hr
    have hden_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
    have hpow_pos : (0 : ℝ) < (10 : ℝ) ^ 35 := by positivity
    have hinv : (10 : ℝ)⁻¹ ^ 12 * (den : ℝ) ≤ (num : ℝ) - (den : ℝ) := by
      have hdiv : (10 : ℝ)⁻¹ ^ 12 = (10 : ℝ) ^ 23 / (10 : ℝ) ^ 35 := by
        rw [inv_pow, eq_div_iff hpow_pos.ne']
        have h35 : (10 : ℝ) ^ 35 = (10 : ℝ) ^ 12 * (10 : ℝ) ^ 23 := by rw [← pow_add]
        rw [h35, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      rw [hdiv, div_mul_eq_mul_div, div_le_iff₀ hpow_pos]
      exact hmul_real
    rw [le_div_iff₀ hden_pos]
    linarith
  have hfactor : ∀ t : ℕ, t < 72 →
      (c9aB (typOfIdx t) : ℝ) /
        (((c9aB ((typOfIdx t).1, false) + c9aB ((typOfIdx t).1, true) : ℕ) : ℝ) * c9aX (typOfIdx t)) =
      ((C9a.Bilateral.D : ℝ) * (C9a.Bilateral.certDemandArr[t]! : ℝ)) /
        ((C9a.Bilateral.perWidthArr[t / 2]! : ℝ) * (C9a.Bilateral.xVec[t]! : ℝ)) := by
    intro t ht
    rw [c9aB_pool_eq]
    have hidx : idxOfTyp (typOfIdx t) = t := idxOfTyp_typOfIdx ht
    have hpool : (typOfIdx t).1.val = t / 2 := by
      unfold typOfIdx; dsimp only; exact Nat.mod_eq_of_lt (by omega)
    unfold c9aB c9aX
    rw [hidx, hpool, hD_eq]
    field_simp [hD_pos.ne']
  match hsig : r.sig with
  | [] =>
    simp only [hsig] at hrg
    have hr' := hratio _ _ hrg.1.1.1 hrg.1.1.2 hrg.2
    simpa [natListToSig, sigToList] using hr'
  | [t] =>
    simp only [hsig] at hrg
    have ht : t < 72 := hp.2.1 t (by rw [hsig]; exact List.mem_cons_self)
    have hr' := hratio _ _ hrg.1.1.1 hrg.1.1.2 hrg.2
    simp only [natListToSig, sigToList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, hfactor t ht]
    refine le_trans hr' (le_of_eq ?_)
    push_cast; ring
  | [t1, t2] =>
    simp only [hsig] at hrg
    have ht1 : t1 < 72 := hp.2.1 t1 (by rw [hsig]; exact List.mem_cons_self)
    have ht2 : t2 < 72 := hp.2.1 t2 (by rw [hsig]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    have hr' := hratio _ _ hrg.1.1.1 hrg.1.1.2 hrg.2
    simp only [natListToSig, sigToList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, hfactor t1 ht1, hfactor t2 ht2]
    refine le_trans hr' (le_of_eq ?_)
    push_cast; ring
  | _ :: _ :: _ :: _ =>
    have := hp.1; rw [hsig] at this; simp at this

end C9aShannon.Agg
