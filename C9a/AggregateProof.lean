module

public import C9a.AggKernel

@[expose] public section

namespace C9aShannon.Agg

open C9aShannon C9aShannon.FastLookup C9aShannon.JointData C9aShannon.JointCodes
open C9aShannon.JointEmbed C9aShannon.GrammarData C9aShannon.Grammar
open C9aShannon.BlocksData C9aShannon.Blocks C9aShannon.AggData C9aShannon.AggIndexData
open C9aShannon.AggKernel

/-!
# Pillar 6: Full Aggregation, Exact `C9aAlt` Lower Bounds, 36-Type Balance & Gain Floor (`C9a/AggregateProof.lean`)

Connects the 6,329 verified bilateral block rows (`BlocksProof`), the 105 verified request
policies (`JointEmbed`), the 295-signature exact integer equilibrium (`BilateralBalance`), and
all kernel certificates (`AggKernel`) to discharge every remaining field of `CertifiedBilateralSystem`:
1. Soundness of bottom-up `b8OfList3` / `b8OfList4` trees, literal `vPowData`, and literal 92-shape tables.
2. Kronecker substitution soundness (`polyEval_eq_of_kronecker`) + bitmask-verified partitions
   proving exact `leftTable` / `rightTable` weight sums `= polyEval recordBound bin.poly` for all 5 blocks.
3. Exact per-instruction integer request cost `reqCostInt` satisfying
   `(reqCostInt / G) ≤ reqProb * jointClassWt * ∏ x` and summing identically to `reqSumVecAt`.
4. Concrete `C9aAlt σ` (`Fintype`, `DecidableEq`, `alt_ext`), `c9aN_alt σ z` with exact `G^6`
   scaling (`hN_le`), and bilinear `bp`-grouped `vCross` factorization matching all 295
   `allListingRows` rows bit-for-bit (`hV_pos`, `hZ_eq`, `hB_eq`, `hBalance`).
5. Strict gain floor `ρ = 1 + 10⁻¹² > 1` (`hGain`) from `BilateralBalance.all_295_gain_floors_verified`.
-/

/-! ## 1. Bottom-Up `T8` Lookup Soundness, `vPowData`, & Literal 92-Shape Tables -/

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

lemma shapeTablesData_eq (s : ℕ) (hs : s < 92) :
    allShapeTables[s]! = b8Get3 [] shapeTablesData s := by
  have hsz : jointShapes.size = 92 := jointShapes_size_eq
  have hmap : allShapeTables[s]! = computeShapeTable jointShapes[s]! := by
    unfold allShapeTables
    have hlt1 : s < (jointShapes.map computeShapeTable).size := by simp [hsz]; exact hs
    have hlt2 : s < jointShapes.size := by omega
    rw [getElem!_pos (jointShapes.map computeShapeTable) s hlt1, getElem!_pos jointShapes s hlt2, Array.getElem_map]
  rw [hmap]
  by_cases h0 : s < 23
  · exact beq_iff_eq.mp (List.all_eq_true.mp shapeTablesData_eq_0 s (List.mem_range.mpr h0))
  · by_cases h1 : s < 46
    · have h := List.all_eq_true.mp shapeTablesData_eq_1 (s - 23) (List.mem_range.mpr (by omega))
      dsimp only at h; rw [show s - 23 + 23 = s by omega] at h; exact beq_iff_eq.mp h
    · by_cases h2 : s < 69
      · have h := List.all_eq_true.mp shapeTablesData_eq_2 (s - 46) (List.mem_range.mpr (by omega))
        dsimp only at h; rw [show s - 46 + 46 = s by omega] at h; exact beq_iff_eq.mp h
      · have h := List.all_eq_true.mp shapeTablesData_eq_3 (s - 69) (List.mem_range.mpr (by omega))
        dsimp only at h; rw [show s - 69 + 69 = s by omega] at h; exact beq_iff_eq.mp h

lemma allShapeTables_deg_lt_70 :
    (List.range 92).all (fun s =>
      (allShapeTables[s]!).all fun (_, p) => p.all fun x => decide (x.1 < 70)) = true := by
  rw [List.all_eq_true]
  intro s hs
  have hlt : s < 92 := List.mem_range.mp hs
  rw [shapeTablesData_eq s hlt]
  exact List.all_eq_true.mp shapeTablesData_deg_lt_70 s hs

/-! ## 2. Type/Signature Bijection & Supply Policy Determinism -/

def idxOfTyp (s : Typ) : ℕ := 2 * s.1.val + (if s.2 then 1 else 0)

def typOfIdx (t : ℕ) : Typ :=
  (⟨(t / 2) % 18, Nat.mod_lt _ (by omega)⟩, t % 2 == 1)

lemma idxOfTyp_lt (s : Typ) : idxOfTyp s < 36 := by
  unfold idxOfTyp; cases s.2 <;> have := s.1.isLt <;> simp <;> omega

lemma typOfIdx_idxOfTyp (s : Typ) : typOfIdx (idxOfTyp s) = s := by
  rcases s with ⟨⟨k, hk⟩, b⟩
  unfold typOfIdx idxOfTyp
  cases b <;> ext <;> simp <;> omega

lemma idxOfTyp_typOfIdx {t : ℕ} (ht : t < 36) : idxOfTyp (typOfIdx t) = t := by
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

lemma sigToNatList_natListToSig {l : List ℕ} (hlen : l.length ≤ 2) (hb : ∀ t ∈ l, t < 36) :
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

lemma supPoolOf_lt {h : ℕ} (hh : h < 77) (hsup : c9aIsSupPol ⟨h, by omega⟩ = true) :
    supPoolOf h < 18 := by
  have hk := List.all_eq_true.mp supPol_deterministic_ok h (List.mem_range.mpr hh)
  dsimp only at hk
  rw [dite_eq_left_of_eq_true (eq_true hh)] at hk
  simp only [hsup, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hk
  have h2 := hk.2.2
  split_ifs at h2 with he
  rcases List.length_eq_one_iff.mp hk.1 with ⟨inst, hpl⟩
  have hinst : (policies[h]!)[0]! = inst := by simp [hpl]
  rcases List.length_eq_one_iff.mp (hinst ▸ hk.2.1.2) with ⟨e, hent⟩
  have he' : inst.entries[0]! = e := by simp [hent]
  rw [hinst, he'] at he
  simp only [supPoolOf, hpl, hent]; omega

lemma c9aSupProb_of_supPoolOf {h : ℕ} (hh : h < 77) (hsup : c9aIsSupPol ⟨h, by omega⟩ = true) :
    c9aSupProb ⟨h, by omega⟩ ⟨supPoolOf h, supPoolOf_lt hh hsup⟩ = 1 := by
  have hk := List.all_eq_true.mp supPol_deterministic_ok h (List.mem_range.mpr hh)
  dsimp only at hk
  rw [dite_eq_left_of_eq_true (eq_true hh)] at hk
  simp only [hsup, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hk
  have hnum : supProbNum ⟨h, by omega⟩ ⟨supPoolOf h, supPoolOf_lt hh hsup⟩ = c9aPROB := by
    have h2 := hk.2.2
    split_ifs at h2 with he
    have hpeq : (⟨supPoolOf h, supPoolOf_lt hh hsup⟩ : Pool) =
        ⟨(((policies[h]!)[0]!).entries[0]!).toNat - 1, by omega⟩ := by
      apply Fin.ext; dsimp only [supPoolOf]
      rcases List.length_eq_one_iff.mp hk.1 with ⟨inst, hpl⟩
      have hinst : (policies[h]!)[0]! = inst := by simp [hpl]
      rcases List.length_eq_one_iff.mp (hinst ▸ hk.2.1.2) with ⟨e, hent⟩
      simp [hpl, hent]
    rw [hpeq]; exact beq_iff_eq.mp h2
  unfold c9aSupProb
  rw [hnum, div_self c9aPROB_pos.ne']

/-! ## 3. Bitmask Partition Soundness & All 5 Blocks' Left/Right Bin Verification -/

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

def toPolRole (p : ℕ × ℕ) : Pol × Role :=
  (⟨p.1 % 192, Nat.mod_lt _ (by omega)⟩, p.2 == 1)

def toPolKind (p : ℕ × ℕ) : Pol × Fin 3 :=
  (⟨p.1 % 192, Nat.mod_lt _ (by omega)⟩, ⟨p.2 % 3, Nat.mod_lt _ (by omega)⟩)

def binS (lb : LeftBin) : List (Pol × Role) := lb.supKey.map toPolRole
def binT (lb : LeftBin) : List (Pol × Fin 3) := lb.reqKey.map toPolKind
def binT' (rb : RightBin) : List (Pol × Fin 3) := rb.reqKey.map toPolKind

def binSig (lb : LeftBin) : Sig18 := natListToSig (binSigList lb)

private lemma blockBins_ok (b : Fin 5) : checkBlockBins b.val = true := by
  fin_cases b
  · exact blockBins_ok_0
  · exact blockBins_ok_1
  · exact blockBins_ok_2
  · exact blockBins_ok_3
  · exact blockBins_ok_4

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

/-- **Kronecker Substitution Soundness**: equal base-`2^544` packings with coefficient sums `< 2^544`
    imply identical real polynomial valuations `polyEval t p = polyEval t q` for every `t : ℝ`! -/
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
    let p := statePoly s; (packPoly p, polyEval1 p))
    (by simp [numStates]) s (by simp; exact hs)
  rw [hget]
  simp [List.getElem!_eq_getElem?_getD,
    List.getElem?_eq_getElem (show s < ((List.range numStates).map _).length by simp; exact hs)]

private lemma foldl_add_eq_sum {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) :
    l.foldl (fun acc x => Nat.add acc (f x)) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    change xs.foldl (fun acc y => Nat.add acc (f y)) (init + f x) = _
    rw [ih (init + f x)]; omega

private lemma rowPoly_deg_lt_135 (b : Fin 5) (r : C9aLeftRow b) :
    (rowPoly (rowEntryOf b r)).all (fun x => decide (x.1 < 135)) = true := by
  have hv := rowValidSpec_of b r
  have h0 := List.all_eq_true.mp statePoly_deg_lt_45 (rowEntryOf b r).s0 (List.mem_range.mpr hv.hs0)
  have h1 := List.all_eq_true.mp statePoly_deg_lt_45 (rowEntryOf b r).s1 (List.mem_range.mpr hv.hs1)
  have h2 := List.all_eq_true.mp statePoly_deg_lt_45 (rowEntryOf b r).s2 (List.mem_range.mpr hv.hs2)
  exact polyMul_all_lt (polyMul_all_lt h0 h1) h2

private lemma toPolRole_inj {p q : ℕ × ℕ} (hp : p.1 < 192 ∧ p.2 < 2) (hq : q.1 < 192 ∧ q.2 < 2)
    (heq : toPolRole p = toPolRole q) : p = q := by
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  simp only [toPolRole, Prod.mk.injEq, Fin.mk.injEq] at heq
  have h1 : p1 = q1 := by rw [Nat.mod_eq_of_lt hp.1, Nat.mod_eq_of_lt hq.1] at heq; exact heq.1
  have h2 : p2 = q2 := by
    have hb := heq.2
    have hp2 := hp.2; have hq2 := hq.2
    interval_cases p2 <;> interval_cases q2 <;> simp at hb ⊢
  subst h1; subst h2; rfl

private lemma toPolKind_inj {p q : ℕ × ℕ} (hp : p.1 < 192 ∧ p.2 < 3) (hq : q.1 < 192 ∧ q.2 < 3)
    (heq : toPolKind p = toPolKind q) : p = q := by
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  simp only [toPolKind, Prod.mk.injEq, Fin.mk.injEq] at heq
  have h1 : p1 = q1 := by rw [Nat.mod_eq_of_lt hp.1, Nat.mod_eq_of_lt hq.1] at heq; exact heq.1
  have h2 : p2 = q2 := by rw [Nat.mod_eq_of_lt hp.2, Nat.mod_eq_of_lt hq.2] at heq; exact heq.2
  subst h1; subst h2; rfl

private lemma map_toPolRole_inj {xs ys : List (ℕ × ℕ)}
    (hx : ∀ p ∈ xs, p.1 < 192 ∧ p.2 < 2) (hy : ∀ q ∈ ys, q.1 < 192 ∧ q.2 < 2)
    (h : xs.map toPolRole = ys.map toPolRole) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [toPolRole_inj (hx x List.mem_cons_self) (hy y List.mem_cons_self) h.1,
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

private lemma row_leftSup_bounds (b : Fin 5) (r : C9aLeftRow b) :
    ∀ p ∈ (rowEntryOf b r).leftSup.map Prod.snd, p.1 < 192 ∧ p.2 < 2 := by
  have hv := rowValidSpec_of b r
  intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨⟨s, h, a⟩, ht, rfl⟩
  have hc := hv.hsup_all (s, h, a) ht; unfold checkSupTag at hc; dsimp only at hc
  by_cases hs : s < 3
  · rw [dite_eq_left_of_eq_true (eq_true hs)] at hc
    by_cases hh : h < 77
    · rw [dite_eq_left_of_eq_true (eq_true hh)] at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; dsimp only; exact ⟨by omega, hc.1.1.1.2⟩
    · rw [dite_eq_right_of_eq_false (eq_false hh)] at hc; cases hc
  · rw [dite_eq_right_of_eq_false (eq_false hs)] at hc; cases hc

private lemma row_leftReq_bounds (b : Fin 5) (r : C9aLeftRow b) :
    ∀ p ∈ (rowEntryOf b r).leftReq.map Prod.snd, p.1 < 192 ∧ p.2 < 3 := by
  have hv := rowValidSpec_of b r
  intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨⟨s, h, c⟩, ht, rfl⟩
  have hc := hv.hlreq_all (s, h, c) ht; unfold checkOrdReqTag at hc; dsimp only at hc
  by_cases hs : s < 3
  · rw [dite_eq_left_of_eq_true (eq_true hs)] at hc
    by_cases hh : h < 77
    · rw [dite_eq_left_of_eq_true (eq_true hh)] at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; dsimp only; exact ⟨by omega, by omega⟩
    · rw [dite_eq_right_of_eq_false (eq_false hh)] at hc; cases hc
  · rw [dite_eq_right_of_eq_false (eq_false hs)] at hc; cases hc

private lemma row_rightReq_bounds (b : Fin 5) (r : C9aRightRow b) :
    ∀ p ∈ (rowEntryOf b r).rightReq.map Prod.snd, p.1 < 192 ∧ p.2 < 3 := by
  have hr_ok := (rowValidSpec_of b r).hrreq_ok
  intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨⟨s, h, c⟩, ht, rfl⟩
  cases hrr : (rowEntryOf b r).rightReq with
  | nil => rw [hrr] at ht; cases ht
  | cons t1 rest =>
    cases rest with
    | nil =>
      rw [hrr] at ht hr_ok; simp only [List.mem_singleton] at ht; subst ht
      by_cases hge : h ≥ 77
      · simp only [hge, ↓reduceIte] at hr_ok
        unfold checkCplReqTag at hr_ok; dsimp only at hr_ok
        by_cases hh : 77 ≤ h ∧ h < 123
        · rw [dite_eq_left_of_eq_true (eq_true hh)] at hr_ok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hr_ok
          dsimp only; exact ⟨by omega, hr_ok.1.1.1.1.1.1.1.2⟩
        · rw [dite_eq_right_of_eq_false (eq_false hh)] at hr_ok; cases hr_ok
      · simp only [hge, ↓reduceIte] at hr_ok
        unfold checkOrdReqTag at hr_ok; dsimp only at hr_ok
        by_cases hs : s < 3
        · rw [dite_eq_left_of_eq_true (eq_true hs)] at hr_ok
          by_cases hh : h < 77
          · rw [dite_eq_left_of_eq_true (eq_true hh)] at hr_ok
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hr_ok; dsimp only; exact ⟨by omega, by omega⟩
          · rw [dite_eq_right_of_eq_false (eq_false hh)] at hr_ok; cases hr_ok
        · rw [dite_eq_right_of_eq_false (eq_false hs)] at hr_ok; cases hr_ok
    | cons t2 rest2 =>
      rw [hrr] at ht hr_ok
      have hc := List.all_eq_true.mp hr_ok (s, h, c) ht
      unfold checkOrdReqTag at hc; dsimp only at hc
      by_cases hs : s < 3
      · rw [dite_eq_left_of_eq_true (eq_true hs)] at hc
        by_cases hh : h < 77
        · rw [dite_eq_left_of_eq_true (eq_true hh)] at hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; dsimp only; exact ⟨by omega, by omega⟩
        · rw [dite_eq_right_of_eq_false (eq_false hh)] at hc; cases hc
      · rw [dite_eq_right_of_eq_false (eq_false hs)] at hc; cases hc

/-- Sublist of a `Nodup` flatMap is `Nodup`. -/
private lemma nodup_of_mem_flatMap {α β : Type*} {xs : List α} {f : α → List β}
    (hnd : (xs.flatMap f).Nodup) {a : α} (ha : a ∈ xs) : (f a).Nodup := by
  induction xs with
  | nil => cases ha
  | cons y ys ih =>
    simp only [List.flatMap_cons, List.nodup_append] at hnd
    cases ha with
    | head => exact hnd.1
    | tail _ hmem => exact ih hnd.2.1 hmem

lemma leftBin_valid (b : Fin 5) {lb : LeftBin} (hlb : lb ∈ allLeftBins[b.val]!) :
    lb.supKey.length + lb.reqKey.length ≤ 2 ∧
    (∀ p ∈ lb.supKey, p.1 < 77 ∧ c9aIsSupPol ⟨p.1 % 192, Nat.mod_lt _ (by omega)⟩ = true ∧ p.2 < 2) ∧
    (∀ p ∈ lb.reqKey, p.1 < 123 ∧ c9aIsSupPol ⟨p.1 % 192, Nat.mod_lt _ (by omega)⟩ = false ∧ p.2 < 3) ∧
    lb.poly.all (fun x => decide (x.1 < 70)) = true := by
  have hb := blockBins_ok b; unfold checkBlockBins at hb
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hb
  have h1 := hb.1.1.1.1.2 lb hlb
  exact ⟨h1.1.1.1.1.1, fun p hp => by have := h1.1.1.1.1.2 p hp; exact ⟨this.1.1, this.1.2, this.2⟩,
         fun p hp => by have := h1.1.1.1.2 p hp; exact ⟨this.1.1, this.1.2, this.2⟩,
         List.all_eq_true.mpr fun x hx => decide_eq_true (h1.1.1.2 x hx)⟩

lemma rightBin_valid (b : Fin 5) {rb : RightBin} (hrb : rb ∈ allRightBins[b.val]!) :
    rb.reqKey.length ≤ 2 ∧
    (∀ p ∈ rb.reqKey, p.1 < 123 ∧ c9aIsSupPol ⟨p.1 % 192, Nat.mod_lt _ (by omega)⟩ = false ∧ p.2 < 3) ∧
    rb.poly.all (fun x => decide (x.1 < 70)) = true := by
  have hb := blockBins_ok b; unfold checkBlockBins at hb
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hb
  have h1 := hb.2 rb hrb
  exact ⟨h1.1.1.1.1, fun p hp => by have := h1.1.1.1.2 p hp; exact ⟨this.1.1, this.1.2, this.2⟩,
         List.all_eq_true.mpr fun x hx => decide_eq_true (h1.1.1.2 x hx)⟩

lemma leftBins_keys_nodup (b : Fin 5) :
    ((allLeftBins[b.val]!).map fun lb => (lb.supKey, lb.reqKey)).Nodup := by
  have hb := blockBins_ok b; unfold checkBlockBins at hb
  simp only [Bool.and_eq_true] at hb
  exact nodupB_sound hb.1.1.1.1.1.1.1.2

lemma rightBins_keys_nodup (b : Fin 5) :
    ((allRightBins[b.val]!).map RightBin.reqKey).Nodup := by
  have hb := blockBins_ok b; unfold checkBlockBins at hb
  simp only [Bool.and_eq_true] at hb
  exact nodupB_sound hb.1.1.1.2

/-- Exact `leftTable` sum for every left bin `lb ∈ allLeftBins[b]`! -/
theorem leftTable_sum_eq (b : Fin 5) {lb : LeftBin} (hlb : lb ∈ allLeftBins[b.val]!) :
    (∑ r ∈ Finset.univ.filter (fun r : C9aLeftRow b =>
        ((c9aLeftSupMarks r).map Prod.snd) = binS lb ∧
        ((c9aLeftReqCalls r).map Prod.snd) = binT lb),
      pwWeight recordBound (rowRemCode false b r)) =
    polyEval recordBound lb.poly := by
  have hb := blockBins_ok b; unfold checkBlockBins at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, Nat.beq_eq, Nat.blt_eq] at hb
  set rows := allBlockRows[b.val]!
  set n := rows.size
  set rowT := b8OfList4 (default, 0, 0) (rows.toList.map fun r =>
    let p0 := b8Get4 (0, 0) statePackT r.s0
    let p1 := b8Get4 (0, 0) statePackT r.s1
    let p2 := b8Get4 (0, 0) statePackT r.s2
    (r, Nat.mul (Nat.mul p0.1 p1.1) p2.1, Nat.mul (Nat.mul p0.2 p1.2) p2.2))
  have hn4096 : n ≤ 4096 := hb.1.1.1.1.1.1.1.1
  have hpart := bitmask_partition_sound hb.1.1.1.1.1.1.2 hb.1.1.1.1.1.2
  have hlb_ok := hb.1.1.1.1.2 lb hlb
  have hrowT_get : ∀ (idx : ℕ) (hidx : idx < n),
      b8Get4 (default, 0, 0) rowT idx =
        (rows[idx], packPoly (rowPoly rows[idx]), polyEval1 (rowPoly rows[idx])) := by
    intro idx hidx
    have hget := b8Get4_b8OfList4 (default, 0, 0) (rows.toList.map fun r =>
      let p0 := b8Get4 (0, 0) statePackT r.s0
      let p1 := b8Get4 (0, 0) statePackT r.s1
      let p2 := b8Get4 (0, 0) statePackT r.s2
      (r, Nat.mul (Nat.mul p0.1 p1.1) p2.1, Nat.mul (Nat.mul p0.2 p1.2) p2.2))
      (by simp; exact hn4096) idx (by simp; exact hidx)
    rw [hget]
    simp only [List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem (show idx < (rows.toList.map _).length by simp; exact hidx),
      Option.getD_some, List.getElem_map, Array.getElem_toList]
    have hv := rowValidSpec_of b ⟨idx, hidx⟩
    have hre : rows[idx] = rowEntryOf b ⟨idx, hidx⟩ := rfl
    simp only [hre]
    rw [statePackT_get _ hv.hs0, statePackT_get _ hv.hs1, statePackT_get _ hv.hs2]
    simp only [rowPoly, packPoly_mul, polyEval1_mul]; rfl
  have hnd_lb : lb.rowIdxs.Nodup := nodup_of_mem_flatMap hpart.1 hlb
  have hvalid := leftBin_valid b hlb
  let finIdxs : List (C9aLeftRow b) :=
    lb.rowIdxs.pmap (fun idx h => ⟨idx, h⟩) (fun idx hidx => (hlb_ok.1.2 idx hidx).1)
  have hfin_nd : finIdxs.Nodup := by
    apply List.Nodup.of_map Fin.val
    have hmap : finIdxs.map Fin.val = lb.rowIdxs := by
      apply List.ext_getElem <;> simp [finIdxs]
    rwa [hmap]
  have hset_eq : (Finset.univ.filter fun r : C9aLeftRow b =>
      ((c9aLeftSupMarks r).map Prod.snd) = binS lb ∧
      ((c9aLeftReqCalls r).map Prod.snd) = binT lb) = finIdxs.toFinset := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, finIdxs,
      List.mem_pmap]
    have hsup_iff : ((c9aLeftSupMarks r).map Prod.snd) = binS lb ↔
        (rowEntryOf b r).leftSup.map Prod.snd = lb.supKey := by
      unfold c9aLeftSupMarks binS
      rw [List.map_map]
      have heq : (rowEntryOf b r).leftSup.map (Prod.snd ∘ toSupTag) =
          ((rowEntryOf b r).leftSup.map Prod.snd).map toPolRole := by
        rw [List.map_map]; rfl
      rw [heq]
      constructor
      · intro h
        exact map_toPolRole_inj (row_leftSup_bounds b r)
          (fun p hp => ⟨by have := (hvalid.2.1 p hp).1; omega, (hvalid.2.1 p hp).2.2⟩) h
      · intro h; rw [h]
    have hreq_iff : ((c9aLeftReqCalls r).map Prod.snd) = binT lb ↔
        (rowEntryOf b r).leftReq.map Prod.snd = lb.reqKey := by
      unfold c9aLeftReqCalls binT
      rw [List.map_map]
      have heq : (rowEntryOf b r).leftReq.map (Prod.snd ∘ toReqCall) =
          ((rowEntryOf b r).leftReq.map Prod.snd).map toPolKind := by
        rw [List.map_map]; rfl
      rw [heq]
      constructor
      · intro h
        exact map_toPolKind_inj (row_leftReq_bounds b r)
          (fun p hp => ⟨by have := (hvalid.2.2.1 p hp).1; omega, (hvalid.2.2.1 p hp).2.2⟩) h
      · intro h; rw [h]
    rw [hsup_iff, hreq_iff]
    constructor
    · rintro ⟨hs, hr⟩
      have hin := List.mem_flatMap.mp (hpart.2 r.val r.isLt)
      rcases hin with ⟨lb', hlb', hr_in⟩
      have hlb'_ok := hb.1.1.1.1.2 lb' hlb'
      have hkey' := hlb'_ok.1.2 r.val hr_in
      rw [hrowT_get r.val r.isLt] at hkey'
      have hkeys_eq : (lb'.supKey, lb'.reqKey) = (lb.supKey, lb.reqKey) := by
        ext1
        · exact hkey'.2.1.symm.trans hs
        · exact hkey'.2.2.symm.trans hr
      have hlb_eq : lb' = lb := by
        have hndK := leftBins_keys_nodup b
        have aux : ∀ (l : List LeftBin), (l.map fun x => (x.supKey, x.reqKey)).Nodup →
            ∀ x ∈ l, ∀ y ∈ l, (x.supKey, x.reqKey) = (y.supKey, y.reqKey) → x = y := by
          intro l; induction l with
          | nil => intro _ _ h; cases h
          | cons a as ihl =>
            intro hnd x hx y hy hk
            simp only [List.map_cons, List.nodup_cons] at hnd
            cases hx with
            | head =>
              cases hy with
              | head => rfl
              | tail _ hy' =>
                exact absurd (hk ▸ List.mem_map.mpr ⟨y, hy', rfl⟩) hnd.1
            | tail _ hx' =>
              cases hy with
              | head =>
                exact absurd (hk.symm ▸ List.mem_map.mpr ⟨x, hx', rfl⟩) hnd.1
              | tail _ hy' => exact ihl hnd.2 x hx' y hy' hk
        exact aux _ hndK lb' hlb' lb hlb hkeys_eq
      subst hlb_eq
      exact ⟨r.val, hr_in, rfl⟩
    · rintro ⟨idx, hidx, rfl⟩
      have hkey := hlb_ok.1.2 idx hidx
      rw [hrowT_get idx hkey.1] at hkey
      exact ⟨hkey.2.1, hkey.2.2⟩
  rw [hset_eq, List.sum_toFinset _ hfin_nd]
  let rowPolys : List Poly := finIdxs.map fun r => rowPoly (rowEntryOf b r)
  have hmap_wt : finIdxs.map (fun r => pwWeight recordBound (rowRemCode false b r)) =
      rowPolys.map (polyEval recordBound) := by
    dsimp only [rowPolys]; rw [List.map_map]
    apply List.map_congr_left
    intro r _; exact (rowRemCode_props false b r).2.2.2 recordBound recordBound_pos
  rw [hmap_wt, ← polyEval_sum]
  have hsum_deg : (polySum rowPolys).all (fun x => decide (x.1 < 135)) = true := by
    apply polySum_all_lt
    intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨r, _, rfl⟩
    exact rowPoly_deg_lt_135 b r
  have hlb_deg : lb.poly.all (fun x => decide (x.1 < 135)) = true := by
    rw [List.all_eq_true]; intro x hx
    have := decide_eq_true_eq.mp (List.all_eq_true.mp hvalid.2.2.2 x hx)
    exact decide_eq_true (by omega)
  have hpack_eq : packPoly (polySum rowPolys) = packPoly lb.poly := by
    rw [packPoly_sum]
    have hmap : rowPolys.map packPoly =
        lb.rowIdxs.map fun idx => (b8Get4 (default, 0, 0) rowT idx).2.1 := by
      dsimp only [rowPolys, finIdxs]
      apply List.ext_getElem
      · simp
      · intro k h1 h2
        simp only [List.getElem_map, List.getElem_pmap]
        have hmem : lb.rowIdxs[k]'(by simp at h2; exact h2) ∈ lb.rowIdxs := List.getElem_mem _
        have hlt : lb.rowIdxs[k]'(by simp at h2; exact h2) < n := (hlb_ok.1.2 _ hmem).1
        exact (congrArg (fun x => x.2.1) (hrowT_get _ hlt)).symm
    rw [hmap]
    have hfold := foldl_add_eq_sum (fun idx => (b8Get4 (default, 0, 0) rowT idx).2.1) lb.rowIdxs 0
    rw [Nat.zero_add] at hfold; rw [← hfold]
    exact hlb_ok.2.1.1
  have hp1_lt : polyEval1 (polySum rowPolys) < kroneckerLim := by
    rw [polyEval1_sum]
    have hmap : rowPolys.map polyEval1 =
        lb.rowIdxs.map fun idx => (b8Get4 (default, 0, 0) rowT idx).2.2 := by
      dsimp only [rowPolys, finIdxs]
      apply List.ext_getElem
      · simp
      · intro k h1 h2
        simp only [List.getElem_map, List.getElem_pmap]
        have hmem : lb.rowIdxs[k]'(by simp at h2; exact h2) ∈ lb.rowIdxs := List.getElem_mem _
        have hlt : lb.rowIdxs[k]'(by simp at h2; exact h2) < n := (hlb_ok.1.2 _ hmem).1
        exact (congrArg (fun x => x.2.2) (hrowT_get _ hlt)).symm
    rw [hmap]
    have hfold := foldl_add_eq_sum (fun idx => (b8Get4 (default, 0, 0) rowT idx).2.2) lb.rowIdxs 0
    rw [Nat.zero_add] at hfold; rw [← hfold]
    exact hlb_ok.2.1.2
  exact polyEval_eq_of_kronecker recordBound hsum_deg hlb_deg hpack_eq hp1_lt hlb_ok.2.2

/-- Exact `rightTable` sum for every right bin `rb ∈ allRightBins[b]`! -/
theorem rightTable_sum_eq (b : Fin 5) {rb : RightBin} (hrb : rb ∈ allRightBins[b.val]!) :
    (∑ r ∈ Finset.univ.filter (fun r : C9aRightRow b =>
        ((c9aRightReqCalls r).map Prod.snd) = binT' rb),
      pwWeight recordBound (rowRemCode true b r)) =
    polyEval recordBound rb.poly := by
  have hb := blockBins_ok b; unfold checkBlockBins at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, Nat.beq_eq, Nat.blt_eq] at hb
  set rows := allBlockRows[b.val]!
  set n := rows.size
  set rowT := b8OfList4 (default, 0, 0) (rows.toList.map fun r =>
    let p0 := b8Get4 (0, 0) statePackT r.s0
    let p1 := b8Get4 (0, 0) statePackT r.s1
    let p2 := b8Get4 (0, 0) statePackT r.s2
    (r, Nat.mul (Nat.mul p0.1 p1.1) p2.1, Nat.mul (Nat.mul p0.2 p1.2) p2.2))
  have hn4096 : n ≤ 4096 := hb.1.1.1.1.1.1.1.1
  have hpart := bitmask_partition_sound hb.1.1.2 hb.1.2
  have hrb_ok := hb.2 rb hrb
  have hrowT_get : ∀ (idx : ℕ) (hidx : idx < n),
      b8Get4 (default, 0, 0) rowT idx =
        (rows[idx], packPoly (rowPoly rows[idx]), polyEval1 (rowPoly rows[idx])) := by
    intro idx hidx
    have hget := b8Get4_b8OfList4 (default, 0, 0) (rows.toList.map fun r =>
      let p0 := b8Get4 (0, 0) statePackT r.s0
      let p1 := b8Get4 (0, 0) statePackT r.s1
      let p2 := b8Get4 (0, 0) statePackT r.s2
      (r, Nat.mul (Nat.mul p0.1 p1.1) p2.1, Nat.mul (Nat.mul p0.2 p1.2) p2.2))
      (by simp; exact hn4096) idx (by simp; exact hidx)
    rw [hget]
    simp only [List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem (show idx < (rows.toList.map _).length by simp; exact hidx),
      Option.getD_some, List.getElem_map, Array.getElem_toList]
    have hv := rowValidSpec_of b ⟨idx, hidx⟩
    have hre : rows[idx] = rowEntryOf b ⟨idx, hidx⟩ := rfl
    simp only [hre]
    rw [statePackT_get _ hv.hs0, statePackT_get _ hv.hs1, statePackT_get _ hv.hs2]
    simp only [rowPoly, packPoly_mul, polyEval1_mul]; rfl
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
        (rowEntryOf b r).rightReq.map Prod.snd = rb.reqKey := by
      unfold c9aRightReqCalls binT'
      rw [List.map_map]
      have heq : (rowEntryOf b r).rightReq.map (Prod.snd ∘ toReqCall) =
          ((rowEntryOf b r).rightReq.map Prod.snd).map toPolKind := by
        rw [List.map_map]; rfl
      rw [heq]
      constructor
      · intro h
        exact map_toPolKind_inj (row_rightReq_bounds b r)
          (fun p hp => ⟨by have := (hvalid.2.1 p hp).1; omega, (hvalid.2.1 p hp).2.2⟩) h
      · intro h; rw [h]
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
              | tail _ hy' =>
                exact absurd (hk ▸ List.mem_map.mpr ⟨y, hy', rfl⟩) hnd.1
            | tail _ hx' =>
              cases hy with
              | head =>
                exact absurd (hk.symm ▸ List.mem_map.mpr ⟨x, hx', rfl⟩) hnd.1
              | tail _ hy' => exact ihl hnd.2 x hx' y hy' hk
        exact aux _ hndK rb' hrb' rb hrb hkeys_eq
      subst hrb_eq
      exact ⟨r.val, hr_in, rfl⟩
    · rintro ⟨idx, hidx, rfl⟩
      have hkey := hrb_ok.1.2 idx hidx
      rw [hrowT_get idx hkey.1] at hkey
      exact hkey.2
  rw [hset_eq, List.sum_toFinset _ hfin_nd]
  let rowPolys : List Poly := finIdxs.map fun r => rowPoly (rowEntryOf b r)
  have hmap_wt : finIdxs.map (fun r => pwWeight recordBound (rowRemCode true b r)) =
      rowPolys.map (polyEval recordBound) := by
    dsimp only [rowPolys]; rw [List.map_map]
    apply List.map_congr_left
    intro r _; exact (rowRemCode_props true b r).2.2.2 recordBound recordBound_pos
  rw [hmap_wt, ← polyEval_sum]
  have hsum_deg : (polySum rowPolys).all (fun x => decide (x.1 < 135)) = true := by
    apply polySum_all_lt
    intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨r, _, rfl⟩
    exact rowPoly_deg_lt_135 b r
  have hrb_deg : rb.poly.all (fun x => decide (x.1 < 135)) = true := by
    rw [List.all_eq_true]; intro x hx
    have := decide_eq_true_eq.mp (List.all_eq_true.mp hvalid.2.2 x hx)
    exact decide_eq_true (by omega)
  have hpack_eq : packPoly (polySum rowPolys) = packPoly rb.poly := by
    rw [packPoly_sum]
    have hmap : rowPolys.map packPoly =
        rb.rowIdxs.map fun idx => (b8Get4 (default, 0, 0) rowT idx).2.1 := by
      dsimp only [rowPolys, finIdxs]
      apply List.ext_getElem
      · simp
      · intro k h1 h2
        simp only [List.getElem_map, List.getElem_pmap]
        have hmem : rb.rowIdxs[k]'(by simp at h2; exact h2) ∈ rb.rowIdxs := List.getElem_mem _
        have hlt : rb.rowIdxs[k]'(by simp at h2; exact h2) < n := (hrb_ok.1.2 _ hmem).1
        exact (congrArg (fun x => x.2.1) (hrowT_get _ hlt)).symm
    rw [hmap]
    have hfold := foldl_add_eq_sum (fun idx => (b8Get4 (default, 0, 0) rowT idx).2.1) rb.rowIdxs 0
    rw [Nat.zero_add] at hfold; rw [← hfold]
    exact hrb_ok.2.1.1
  have hp1_lt : polyEval1 (polySum rowPolys) < kroneckerLim := by
    rw [polyEval1_sum]
    have hmap : rowPolys.map polyEval1 =
        rb.rowIdxs.map fun idx => (b8Get4 (default, 0, 0) rowT idx).2.2 := by
      dsimp only [rowPolys, finIdxs]
      apply List.ext_getElem
      · simp
      · intro k h1 h2
        simp only [List.getElem_map, List.getElem_pmap]
        have hmem : rb.rowIdxs[k]'(by simp at h2; exact h2) ∈ rb.rowIdxs := List.getElem_mem _
        have hlt : rb.rowIdxs[k]'(by simp at h2; exact h2) < n := (hrb_ok.1.2 _ hmem).1
        exact (congrArg (fun x => x.2.2) (hrowT_get _ hlt)).symm
    rw [hmap]
    have hfold := foldl_add_eq_sum (fun idx => (b8Get4 (default, 0, 0) rowT idx).2.2) rb.rowIdxs 0
    rw [Nat.zero_add] at hfold; rw [← hfold]
    exact hrb_ok.2.1.2
  exact polyEval_eq_of_kronecker recordBound hsum_deg hrb_deg hpack_eq hp1_lt hrb_ok.2.2

/-! ## 4. Exact Integer Request Costs (`reqCostInt`) & `reqSumVecAt` Verification -/

/-- Rational price `x_s = xVec[idxOfTyp s]! / D > 0`. -/
noncomputable def c9aX (s : Typ) : ℝ :=
  (C9a.Bilateral.xVec[idxOfTyp s]! : ℝ) / (c9aD : ℝ)

lemma c9aX_pos (s : Typ) : 0 < c9aX s := by
  have hx := xVec_pos_ok
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hx
  have hpos : 0 < C9a.Bilateral.xVec[idxOfTyp s]! := hx.2 (idxOfTyp s) (List.mem_range.mpr (idxOfTyp_lt s))
  unfold c9aX
  exact div_pos (Nat.cast_pos.mpr hpos) (Nat.cast_pos.mpr (by unfold c9aD; decide))

/-- Exact integer cost of a single `(g, inst, c, parRoles)` request alternative. -/
def reqCostInt (g : Pol) (inst : C9aReqInstr g) (c : Fin 3)
    (parRoles : Fin (c9aReqParPools g inst).length → Role) : ℕ :=
  match hd : reqDescOf g inst with
  | none => 0
  | some d =>
    have hpool_eq : descParPools d = c9aReqParPools g inst := by
      unfold c9aReqParPools; rw [hd]
    let probNum :=
      if h1 : g.val < 77 ∧ c9aIsSupPol g = false then
        ((policies[g.val]!).get (reqInstrEquiv h1 inst)).probNum
      else 1
    (allShapeTables[d.shapeId.val]!).foldr (fun (rs, p) acc =>
      if descKindOfRoles d rs == c &&
         (List.finRange _).all (fun idx =>
           descParRolesOfRoles d rs idx == parRoles (idx.cast (congrArg List.length hpool_eq))) then
        descTermCostWith vPowData probNum d rs p + acc
      else acc) 0

/-- **Request Cost Soundness**: `(reqCostInt / G) ≤ c9aReqProb * c9aJointClassWt * ∏ c9aX`! -/
theorem reqCostInt_div_G_le (g : Pol) (inst : C9aReqInstr g) (c : Fin 3)
    (parRoles : Fin (c9aReqParPools g inst).length → Role) :
    (reqCostInt g inst c parRoles : ℝ) / (c9aG : ℝ) ≤
      c9aReqProb g inst * c9aJointClassWt recordBound g inst c parRoles *
        ∏ p : Fin (c9aReqParPools g inst).length, c9aX ((c9aReqParPools g inst).get p, parRoles p) := by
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
  · have hv := reqDescOf_valid hd
    have hpool_eq : descParPools d = c9aReqParPools g inst := by
      unfold c9aReqParPools; rw [hd]
    have hrc_eq : reqCostInt g inst c parRoles =
        let probNum :=
          if h1 : g.val < 77 ∧ c9aIsSupPol g = false then
            ((policies[g.val]!).get (reqInstrEquiv h1 inst)).probNum
          else 1
        (allShapeTables[d.shapeId.val]!).foldr (fun (rs, p) acc =>
          if descKindOfRoles d rs == c &&
             (List.finRange _).all (fun idx =>
               descParRolesOfRoles d rs idx == parRoles (idx.cast (congrArg List.length hpool_eq))) then
            descTermCostWith vPowData probNum d rs p + acc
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
      if h1 : g.val < 77 ∧ c9aIsSupPol g = false then
        ((policies[g.val]!).get (reqInstrEquiv h1 inst)).probNum
      else 1
    have hprob_eq : c9aReqProb g inst =
        (probNum : ℝ) / ((if d.isCoupled then 1 else c9aPROB : ℕ) : ℝ) := by
      unfold reqDescOf at hd
      by_cases h1 : g.val < 77 ∧ c9aIsSupPol g = false
      · rw [dite_eq_left_of_eq_true (eq_true h1)] at hd; dsimp only at hd
        by_cases hsid1 : ((policies[g.val]!).get (reqInstrEquiv h1 inst)).shapeId < 92
        · rw [dite_eq_left_of_eq_true (eq_true hsid1)] at hd
          injection hd with hd_eq; subst hd_eq
          dsimp only [probNum]; rw [dite_eq_left_of_eq_true (eq_true h1)]
          unfold c9aReqProb; rw [dite_eq_left_of_eq_true (eq_true h1)]; rfl
        · rw [dite_eq_right_of_eq_false (eq_false hsid1)] at hd; cases hd
      · rw [dite_eq_right_of_eq_false (eq_false h1)] at hd
        by_cases h2 : 77 ≤ g.val ∧ g.val < 123
        · rw [dite_eq_left_of_eq_true (eq_true h2)] at hd; dsimp only at hd
          by_cases hsid2 : (couplings[g.val - 77]!).shapeId < 92
          · rw [dite_eq_left_of_eq_true (eq_true hsid2)] at hd
            injection hd with hd_eq; subst hd_eq
            dsimp only [probNum]; rw [dite_eq_right_of_eq_false (eq_false h1)]
            unfold c9aReqProb; rw [dite_eq_right_of_eq_false (eq_false h1)]; simp
          · rw [dite_eq_right_of_eq_false (eq_false hsid2)] at hd; cases hd
        · rw [dite_eq_right_of_eq_false (eq_false h2)] at hd; cases hd
    -- Express `∏ c9aX` as `(xProd : ℝ) / (c9aD ^ parIdxs.length : ℝ)` for any matching `rs`!
    have hxprod_eq : ∀ rs : List Bool,
        (∀ idx : Fin (descParPools d).length,
          descParRolesOfRoles d rs idx = parRoles (idx.cast (congrArg List.length hpool_eq))) →
        (((descParIndices d).foldl (fun acc i =>
            let pool0 := (d.entries[i]!).toNat - 1
            let roleBit := if rs[i]! then 1 else 0
            acc * C9a.Bilateral.xVec[2 * pool0 + roleBit]!) 1 : ℕ) : ℝ) /
          ((c9aD ^ (descParIndices d).length : ℕ) : ℝ) =
        ∏ p : Fin (c9aReqParPools g inst).length, c9aX ((c9aReqParPools g inst).get p, parRoles p) := by
      intro rs hrs
      have hfold_prod : ∀ (l : List ℕ) (f : ℕ → ℕ) (init : ℕ),
          l.foldl (fun acc i => acc * f i) init = init * (l.map f).prod := by
        intro l f; induction l with
        | nil => intro init; simp
        | cons x xs ih => intro init; simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih]; ring
      rw [hfold_prod, Nat.one_mul]
      have hlist_prod :
          (((descParIndices d).map fun i =>
            C9a.Bilateral.xVec[2 * ((d.entries[i]!).toNat - 1) + (if rs[i]! then 1 else 0)]!).prod : ℝ) /
            ((c9aD ^ (descParIndices d).length : ℕ) : ℝ) =
          ∏ k : Fin (descParIndices d).length,
            (C9a.Bilateral.xVec[2 * ((d.entries[(descParIndices d).get k]!).toNat - 1) +
              (if rs[(descParIndices d).get k]! then 1 else 0)]! : ℝ) / (c9aD : ℝ) := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 1
        · rw [← Nat.cast_prod]; congr 1
          rw [Fin.prod_univ_def]
          congr 1; apply List.ext_getElem <;> simp [List.get_eq_getElem]
        · push_cast; rfl
      rw [hlist_prod]
      let e : Fin (descParIndices d).length ≃ Fin (c9aReqParPools g inst).length :=
        finCongr (by rw [← hpool_eq]; unfold descParPools; rw [List.length_map])
      refine Fintype.prod_equiv e _ _ fun k => ?_
      unfold c9aX idxOfTyp
      congr 2
      have hk_mem : (descParIndices d).get k ∈ descParIndices d := List.get_mem _ _
      have hk18 : 1 ≤ d.entries[(descParIndices d).get k]! ∧ d.entries[(descParIndices d).get k]! ≤ 18 := by
        have hf := (List.mem_filter.mp hk_mem).2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hf; exact hf.2
      have hsub18 : (d.entries[(descParIndices d).get k]!).toNat - 1 < 18 := by omega
      have hpool_val : ((c9aReqParPools g inst).get (e k)).val =
          (d.entries[(descParIndices d).get k]!).toNat - 1 := by
        have hstep : ∀ (P : List Pool) (heq : ((descParIndices d).map fun i =>
            let v := (d.entries[i]!).toNat - 1; if hv' : v < 18 then (⟨v, hv'⟩ : Pool) else ⟨0, by omega⟩) = P),
            (P.get (k.cast (by rw [← heq, List.length_map]))).val =
            (d.entries[(descParIndices d).get k]!).toNat - 1 := by
          intro P heq; subst heq
          simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]
          rw [← List.get_eq_getElem]
          simp only [hsub18, ↓reduceDIte]
        exact hstep (c9aReqParPools g inst) hpool_eq
      have hrole_eq : parRoles (e k) = rs[(descParIndices d).get k]! := by
        let hk' : Fin (descParPools d).length := k.cast (by unfold descParPools; rw [List.length_map])
        have hr := hrs hk'
        unfold descParRolesOfRoles at hr
        have heq_cast : hk'.cast (congrArg List.length hpool_eq) = e k := Fin.ext (by simp [hk', e])
        have hk_back : hk'.cast (by unfold descParPools; rw [List.length_map]) = k := Fin.ext (by simp [hk'])
        rw [heq_cast, hk_back] at hr
        exact hr.symm
      rw [hpool_val, hrole_eq]
    have hdeg_all := List.all_eq_true.mp (List.all_eq_true.mp allShapeTables_deg_lt_70
      d.shapeId.val (List.mem_range.mpr d.shapeId.isLt))
    have hG_pos : (0 : ℝ) < (c9aG : ℝ) := Nat.cast_pos.mpr (by unfold c9aG; decide)
    -- Prove term-by-term by induction on `l ⊆ allShapeTables[d.shapeId]!`!
    have hind : ∀ l : List (List Bool × Poly),
        (∀ q ∈ l, q.2.all (fun x => decide (x.1 < 70)) = true) →
        ((l.foldr (fun (rs, p) acc =>
            if descKindOfRoles d rs == c &&
               (List.finRange _).all (fun idx =>
                 descParRolesOfRoles d rs idx == parRoles (idx.cast (congrArg List.length hpool_eq))) then
              descTermCostWith vPowData probNum d rs p + acc
            else acc) 0 : ℕ) : ℝ) / (c9aG : ℝ) ≤
        c9aReqProb g inst *
          polyEval recordBound (l.foldr (fun (rs, p) acc =>
            if descKindOfRoles d rs == c &&
               (List.finRange _).all (fun idx =>
                 descParRolesOfRoles d rs idx == parRoles (idx.cast (congrArg List.length hpool_eq))) then
              polyAdd p acc
            else acc) []) *
          ∏ p : Fin (c9aReqParPools g inst).length, c9aX ((c9aReqParPools g inst).get p, parRoles p) := by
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
          have hterm_le : (descTermCostWith vPowData probNum d rs p : ℝ) / (c9aG : ℝ) ≤
              c9aReqProb g inst * polyEval recordBound p *
                ∏ q : Fin (c9aReqParPools g inst).length, c9aX ((c9aReqParPools g inst).get q, parRoles q) := by
            unfold descTermCostWith
            rw [wtPolyFast_eq hp70]
            set den := (if d.isCoupled then 1 else c9aPROB) * c9aD ^ (descParIndices d).length
            set xProd := (descParIndices d).foldl (fun acc i =>
              let pool0 := (d.entries[i]!).toNat - 1
              let roleBit := if rs[i]! then 1 else 0
              acc * C9a.Bilateral.xVec[2 * pool0 + roleBit]!) 1
            have hdiv_le : (((probNum * wtPoly p * xProd) / den : ℕ) : ℝ) ≤
                ((probNum * wtPoly p * xProd : ℕ) : ℝ) / (den : ℝ) := Nat.cast_div_le
            have hwt := wtPoly_div_G_le p
            have hstep1 : (((probNum * wtPoly p * xProd) / den : ℕ) : ℝ) / (c9aG : ℝ) ≤
                ((probNum : ℝ) / ((if d.isCoupled then 1 else c9aPROB : ℕ) : ℝ)) *
                ((wtPoly p : ℝ) / (c9aG : ℝ)) *
                ((xProd : ℝ) / ((c9aD ^ (descParIndices d).length : ℕ) : ℝ)) := by
              calc (((probNum * wtPoly p * xProd) / den : ℕ) : ℝ) / (c9aG : ℝ)
                  ≤ (((probNum * wtPoly p * xProd : ℕ) : ℝ) / (den : ℝ)) / (c9aG : ℝ) :=
                    div_le_div_of_nonneg_right hdiv_le hG_pos.le
                _ = ((probNum : ℝ) / ((if d.isCoupled then 1 else c9aPROB : ℕ) : ℝ)) *
                    ((wtPoly p : ℝ) / (c9aG : ℝ)) *
                    ((xProd : ℝ) / ((c9aD ^ (descParIndices d).length : ℕ) : ℝ)) := by
                    dsimp only [den]; push_cast; ring
            refine le_trans hstep1 ?_
            rw [← hprob_eq, hxprod_eq rs hcond.2]
            have hxp_nn : 0 ≤ ∏ q : Fin (c9aReqParPools g inst).length,
                c9aX ((c9aReqParPools g inst).get q, parRoles q) :=
              Finset.prod_nonneg fun q _ => (c9aX_pos _).le
            have hmul1 := mul_le_mul_of_nonneg_left hwt (c9aReqProb_nonneg g inst)
            exact mul_le_mul_of_nonneg_right hmul1 hxp_nn
          linarith
        · exact htl
    exact hind (allShapeTables[d.shapeId.val]!) hdeg_all

/-! ## 5. Exact 37-Vector Arithmetic (`vAdd`, `vScale`, `vCross`) & `reqSumVecAt` Verification -/

private lemma reqSumVecFast_eq (g : ℕ) (hg : g < 123) (c : ℕ) (hc : c < 3) :
    computeReqSumVecFast g c = reqSumVecAt g c := by
  by_cases h0 : g < 41
  · exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp reqSumVec_ok_0 g (List.mem_range.mpr h0))
      c (List.mem_range.mpr hc))
  · by_cases h1 : g < 82
    · have h := List.all_eq_true.mp (List.all_eq_true.mp reqSumVec_ok_1 (g - 41) (List.mem_range.mpr (by omega)))
        c (List.mem_range.mpr hc)
      rw [show g - 41 + 41 = g by omega] at h; exact beq_iff_eq.mp h
    · have h := List.all_eq_true.mp (List.all_eq_true.mp reqSumVec_ok_2 (g - 82) (List.mem_range.mpr (by omega)))
        c (List.mem_range.mpr hc)
      rw [show g - 82 + 82 = g by omega] at h; exact beq_iff_eq.mp h

private lemma vAdd37_len {x y : ℕ × List ℕ} (hx : x.2.length = 36) (hy : y.2.length = 36) :
    (vAdd37 x y).2.length = 36 := by
  unfold vAdd37
  have aux : ∀ a b : List ℕ, a.length = b.length → (C9a.Bilateral.vecAdd a b).length = a.length := by
    intro a; induction a with
    | nil => intro b h; cases b <;> simp [C9a.Bilateral.vecAdd]
    | cons u us ih => intro b h; cases b with | nil => simp at h | cons v vs => simp [C9a.Bilateral.vecAdd, ih vs (by simpa using h)]
  rw [aux x.2 y.2 (by omega), hx]

private lemma vAdd37_get {x y : ℕ × List ℕ} (hx : x.2.length = 36) (hy : y.2.length = 36)
    {t : ℕ} (ht : t < 36) :
    (vAdd37 x y).2[t]! = x.2[t]! + y.2[t]! := by
  unfold vAdd37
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

private lemma vScale37_len (c : ℕ) {x : ℕ × List ℕ} (hx : x.2.length = 36) :
    (vScale37 c x).2.length = 36 := by
  simp [vScale37, hx]

private lemma vScale37_get (c : ℕ) {x : ℕ × List ℕ} (hx : x.2.length = 36) {t : ℕ} (ht : t < 36) :
    (vScale37 c x).2[t]! = c * x.2[t]! := by
  unfold vScale37
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (show t < x.2.length by omega), Option.map_some, Option.getD_some]

private lemma vCross37_len {x y : ℕ × List ℕ} (hx : x.2.length = 36) (hy : y.2.length = 36) :
    (vCross37 x y).2.length = 36 := by
  simp [vCross37, hx, hy]

private lemma vCross37_get {x y : ℕ × List ℕ} (hx : x.2.length = 36) (hy : y.2.length = 36)
    {t : ℕ} (ht : t < 36) :
    (vCross37 x y).2[t]! = x.1 * y.2[t]! + x.2[t]! * y.1 := by
  unfold vCross37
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
    | zero =>
      cases t with
      | zero => simp [C9a.Bilateral.addAtIdx]
      | succ k => simp [C9a.Bilateral.addAtIdx]
    | succ i' =>
      cases t with
      | zero => simp [C9a.Bilateral.addAtIdx]
      | succ k =>
        simp only [C9a.Bilateral.addAtIdx, List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ]
        have h := ih i' k (by simp at ht; omega)
        simp only [List.getElem!_eq_getElem?_getD] at h
        rw [h]; split_ifs <;> omega

/-- Parent demand count of a single `(g, inst, parRoles)` for type `s`. -/
def singleReqDemand (g : Pol) (inst : C9aReqInstr g)
    (parRoles : Fin (c9aReqParPools g inst).length → Role) (s : Typ) : ℕ :=
  (Finset.univ.filter fun p : Fin (c9aReqParPools g inst).length =>
    ((c9aReqParPools g inst).get p, parRoles p) = s).card

private lemma addTermDemand_props {g : Pol} {inst : C9aReqInstr g} {d : ReqDesc}
    (hd : reqDescOf g inst = some d) (cost : ℕ) (rs : List Bool)
    {acc : ℕ × List ℕ} (hacc : acc.2.length = 36) :
    have hpool_eq : descParPools d = c9aReqParPools g inst := by unfold c9aReqParPools; rw [hd]
    (addTermDemand cost d rs acc).2.length = 36 ∧
    (addTermDemand cost d rs acc).1 = acc.1 + cost ∧
    ∀ s : Typ, (addTermDemand cost d rs acc).2[idxOfTyp s]! =
      acc.2[idxOfTyp s]! + cost * singleReqDemand g inst
        (fun idx => descParRolesOfRoles d rs (idx.cast (congrArg List.length hpool_eq.symm))) s := by
  intro hpool_eq
  have hfold_len : ∀ (l : List ℕ) (v : List ℕ), v.length = 36 →
      (l.foldl (fun a i =>
        C9a.Bilateral.addAtIdx (2 * ((d.entries[i]!).toNat - 1) + (if rs[i]! then 1 else 0)) cost a) v).length = 36 := by
    intro l; induction l with
    | nil => intro v h; exact h
    | cons x xs ih => intro v h; exact ih _ (by rw [addAtIdx_len']; exact h)
  have hfold_get : ∀ (l : List ℕ) (v : List ℕ), v.length = 36 → ∀ t < 36,
      (l.foldl (fun a i =>
        C9a.Bilateral.addAtIdx (2 * ((d.entries[i]!).toNat - 1) + (if rs[i]! then 1 else 0)) cost a) v)[t]! =
      v[t]! + cost * l.countP (fun i => decide (t = 2 * ((d.entries[i]!).toNat - 1) + (if rs[i]! then 1 else 0))) := by
    intro l; induction l with
    | nil => intro v _ t _; simp
    | cons x xs ih =>
      intro v hlen t ht
      simp only [List.foldl_cons, List.countP_cons]
      rw [ih _ (by rw [addAtIdx_len']; exact hlen) t ht, addAtIdx_get' _ cost v t (by omega)]
      by_cases h : t = 2 * ((d.entries[x]!).toNat - 1) + (if rs[x]! then 1 else 0)
      · simp [h, Nat.mul_add]; ring
      · simp only [h, ↓reduceIte, decide_false, Bool.false_eq_true, Nat.add_zero]
  refine ⟨hfold_len _ _ hacc, rfl, fun s => ?_⟩
  unfold addTermDemand
  rw [hfold_get _ _ hacc (idxOfTyp s) (idxOfTyp_lt s)]
  congr 2
  unfold singleReqDemand
  rw [Finset.card_filter]
  let e : Fin (descParIndices d).length ≃ Fin (c9aReqParPools g inst).length :=
    finCongr (by rw [← hpool_eq]; unfold descParPools; rw [List.length_map])
  rw [← Equiv.sum_comp e, Fin.sum_univ_def]
  have hcnt : ∀ (l : List ℕ) (p : ℕ → Bool), l.countP p = (l.map fun x => if p x then 1 else 0).sum := by
    intro l p; induction l with
    | nil => simp
    | cons x xs ih => simp [List.countP_cons, ih]; cases p x <;> simp; omega
  rw [hcnt]
  congr 1
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_map, List.getElem_finRange]
    have hk_lt : k < (descParIndices d).length := by simp at h1; exact h1
    have hk_mem : (descParIndices d)[k]'hk_lt ∈ descParIndices d := List.getElem_mem _
    have hk18 : 1 ≤ d.entries[(descParIndices d)[k]'hk_lt]! ∧ d.entries[(descParIndices d)[k]'hk_lt]! ≤ 18 := by
      have hf := (List.mem_filter.mp hk_mem).2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hf; exact hf.2
    have hsub18 : (d.entries[(descParIndices d)[k]'hk_lt]!).toNat - 1 < 18 := by omega
    have hpair_eq : ((c9aReqParPools g inst).get (e ⟨k, hk_lt⟩),
        descParRolesOfRoles d rs ((e ⟨k, hk_lt⟩).cast (congrArg List.length hpool_eq.symm))) =
        (⟨(d.entries[(descParIndices d)[k]'hk_lt]!).toNat - 1, hsub18⟩,
         rs[(descParIndices d)[k]'hk_lt]!) := by
      ext
      · have hstep : ∀ (P : List Pool) (heq : ((descParIndices d).map fun i =>
            let v := (d.entries[i]!).toNat - 1; if hv' : v < 18 then ⟨v, hv'⟩ else ⟨0, by omega⟩) = P),
            (P.get ((⟨k, hk_lt⟩ : Fin _).cast (by rw [← heq, List.length_map]))).val =
            (d.entries[(descParIndices d)[k]'hk_lt]!).toNat - 1 := by
          intro P heq; subst heq; simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast, hsub18, ↓reduceDIte]
        exact hstep (c9aReqParPools g inst) hpool_eq
      · unfold descParRolesOfRoles
        dsimp only [e, finCongr]
        rw [List.get_eq_getElem]; simp only [Equiv.coe_fn_mk, Fin.val_cast]
    have hiff : idxOfTyp s = 2 * ((d.entries[(descParIndices d)[k]'hk_lt]!).toNat - 1) +
        (if rs[(descParIndices d)[k]'hk_lt]! then 1 else 0) ↔
        (⟨(d.entries[(descParIndices d)[k]'hk_lt]!).toNat - 1, hsub18⟩,
         rs[(descParIndices d)[k]'hk_lt]!) = s := by
      constructor
      · intro h
        exact idxOfTyp_inj h.symm
      · intro h; rw [← h]; rfl
    change (if decide (idxOfTyp s = 2 * ((d.entries[(descParIndices d)[k]'hk_lt]!).toNat - 1) +
              (if rs[(descParIndices d)[k]'hk_lt]! then 1 else 0)) then 1 else 0) =
           if ((c9aReqParPools g inst).get (e ⟨k, hk_lt⟩),
               descParRolesOfRoles d rs ((e ⟨k, hk_lt⟩).cast (congrArg List.length hpool_eq.symm))) = s then 1 else 0
    rw [hpair_eq]
    by_cases hp : (⟨(d.entries[(descParIndices d)[k]'hk_lt]!).toNat - 1, hsub18⟩,
        rs[(descParIndices d)[k]'hk_lt]!) = s
    · simp only [hp, hiff.mpr hp, ↓reduceIte, decide_true]
    · have hnf : ¬ (idxOfTyp s = 2 * ((d.entries[(descParIndices d)[k]'hk_lt]!).toNat - 1) +
        (if rs[(descParIndices d)[k]'hk_lt]! then 1 else 0)) := fun h => hp (hiff.mp h)
      simp only [hp, hnf, ↓reduceIte, decide_false, Bool.false_eq_true]

/-- **Master `reqSumVecAt` Exactness Theorem**:
    For every request policy `g < 123` (`c9aIsSupPol g = false`) and kind `c : Fin 3`,
    `(reqSumVecAt g.val c.val)` has length 36, `.1 = ∑ inst, ∑ parRoles, reqCostInt`, and
    `.2[idxOfTyp s]! = ∑ inst, ∑ parRoles, reqCostInt * singleReqDemand`! -/
theorem reqSumVecAt_exact (g : Pol) (hg : g.val < 123) (hreq : c9aIsSupPol g = false) (c : Fin 3) :
    (reqSumVecAt g.val c.val).2.length = 36 ∧
    (reqSumVecAt g.val c.val).1 =
      (∑ inst : C9aReqInstr g, ∑ parRoles : Fin (c9aReqParPools g inst).length → Role,
        reqCostInt g inst c parRoles) ∧
    (∀ s : Typ, (reqSumVecAt g.val c.val).2[idxOfTyp s]! =
      ∑ inst : C9aReqInstr g, ∑ parRoles : Fin (c9aReqParPools g inst).length → Role,
        reqCostInt g inst c parRoles * singleReqDemand g inst parRoles s) := by
  rw [← reqSumVecFast_eq g.val hg c.val c.isLt]
  have hsingle_inst : ∀ (inst : C9aReqInstr g) (d : ReqDesc) (hd : reqDescOf g inst = some d)
      (probNum : ℕ)
      (hpn : probNum = if h1 : g.val < 77 ∧ c9aIsSupPol g = false then
        ((policies[g.val]!).get (reqInstrEquiv h1 inst)).probNum else 1)
      (init : ℕ × List ℕ) (hinit : init.2.length = 36),
      let sub := (b8Get3 [] shapeTablesData d.shapeId.val).foldr (fun (rs, p) subAcc =>
        if descKindOfRoles d rs == ⟨c.val % 3, Nat.mod_lt _ (by omega)⟩ then
          addTermDemand (descTermCostWith vPowData probNum d rs p) d rs subAcc
        else subAcc) init
      sub.2.length = 36 ∧
      sub.1 = init.1 + (∑ parRoles : Fin (c9aReqParPools g inst).length → Role, reqCostInt g inst c parRoles) ∧
      (∀ s : Typ, sub.2[idxOfTyp s]! = init.2[idxOfTyp s]! +
        ∑ parRoles : Fin (c9aReqParPools g inst).length → Role,
          reqCostInt g inst c parRoles * singleReqDemand g inst parRoles s) := by
    intro inst d hd probNum hpn init hinit
    have hcmod : (⟨c.val % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = c := Fin.ext (Nat.mod_eq_of_lt c.isLt)
    have hpool_eq : descParPools d = c9aReqParPools g inst := by unfold c9aReqParPools; rw [hd]
    have hsh_eq : allShapeTables[d.shapeId.val]! = b8Get3 [] shapeTablesData d.shapeId.val :=
      shapeTablesData_eq d.shapeId.val d.shapeId.isLt
    have hrc_eq : ∀ parRoles : Fin (c9aReqParPools g inst).length → Role,
        reqCostInt g inst c parRoles =
          (b8Get3 [] shapeTablesData d.shapeId.val).foldr (fun (rs, p) acc =>
            if descKindOfRoles d rs == c &&
               (List.finRange _).all (fun idx =>
                 descParRolesOfRoles d rs idx == parRoles (idx.cast (congrArg List.length hpool_eq))) then
              descTermCostWith vPowData probNum d rs p + acc
            else acc) 0 := by
      intro parRoles; unfold reqCostInt
      split
      · rename_i hn; rw [hd] at hn; cases hn
      · rename_i d' hd'
        have heq : d' = d := Option.some.inj (hd'.symm.trans hd)
        subst heq; simp only [← hpn, hsh_eq]
    simp_rw [hrc_eq, hcmod]
    have hind : ∀ l : List (List Bool × Poly),
        let sub := l.foldr (fun (rs, p) subAcc =>
          if descKindOfRoles d rs == c then
            addTermDemand (descTermCostWith vPowData probNum d rs p) d rs subAcc
          else subAcc) init
        sub.2.length = 36 ∧
        sub.1 = init.1 + (∑ parRoles : Fin (c9aReqParPools g inst).length → Role,
          l.foldr (fun (rs, p) acc =>
            if descKindOfRoles d rs == c &&
               (List.finRange _).all (fun idx =>
                 descParRolesOfRoles d rs idx == parRoles (idx.cast (congrArg List.length hpool_eq))) then
              descTermCostWith vPowData probNum d rs p + acc
            else acc) 0) ∧
        (∀ s : Typ, sub.2[idxOfTyp s]! = init.2[idxOfTyp s]! +
          ∑ parRoles : Fin (c9aReqParPools g inst).length → Role,
            (l.foldr (fun (rs, p) acc =>
              if descKindOfRoles d rs == c &&
                 (List.finRange _).all (fun idx =>
                   descParRolesOfRoles d rs idx == parRoles (idx.cast (congrArg List.length hpool_eq))) then
                descTermCostWith vPowData probNum d rs p + acc
              else acc) 0) * singleReqDemand g inst parRoles s) := by
      intro l
      induction l with
      | nil => exact ⟨hinit, by simp, fun _ => by simp⟩
      | cons hd_q tl ih =>
        rcases hd_q with ⟨rs, p⟩
        dsimp only at ih ⊢
        simp only [List.foldr_cons]
        let pr0 : Fin (c9aReqParPools g inst).length → Role :=
          fun idx => descParRolesOfRoles d rs (idx.cast (congrArg List.length hpool_eq.symm))
        have hmatch_iff : ∀ parRoles : Fin (c9aReqParPools g inst).length → Role,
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
          have hatd := addTermDemand_props hd (descTermCostWith vPowData probNum d rs p) rs ih.1
          refine ⟨hatd.1, ?_, fun s => ?_⟩
          · rw [hatd.2.1, ih.2.1]
            have hsum_step :
                (∑ parRoles : Fin (c9aReqParPools g inst).length → Role,
                  if (List.finRange _).all (fun idx =>
                      descParRolesOfRoles d rs idx == parRoles (idx.cast (congrArg List.length hpool_eq))) then
                    descTermCostWith vPowData probNum d rs p +
                      tl.foldr (fun (rs', p') acc =>
                        if descKindOfRoles d rs' == c &&
                           (List.finRange _).all (fun idx =>
                             descParRolesOfRoles d rs' idx == parRoles (idx.cast (congrArg List.length hpool_eq))) then
                          descTermCostWith vPowData probNum d rs' p' + acc
                        else acc) 0
                  else
                    tl.foldr (fun (rs', p') acc =>
                      if descKindOfRoles d rs' == c &&
                         (List.finRange _).all (fun idx =>
                           descParRolesOfRoles d rs' idx == parRoles (idx.cast (congrArg List.length hpool_eq))) then
                        descTermCostWith vPowData probNum d rs' p' + acc
                      else acc) 0) =
                (∑ parRoles : Fin (c9aReqParPools g inst).length → Role,
                  if parRoles = pr0 then descTermCostWith vPowData probNum d rs p else 0) +
                (∑ parRoles : Fin (c9aReqParPools g inst).length → Role,
                  tl.foldr (fun (rs', p') acc =>
                    if descKindOfRoles d rs' == c &&
                       (List.finRange _).all (fun idx =>
                         descParRolesOfRoles d rs' idx == parRoles (idx.cast (congrArg List.length hpool_eq))) then
                      descTermCostWith vPowData probNum d rs' p' + acc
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
                (∑ parRoles : Fin (c9aReqParPools g inst).length → Role,
                  (if (List.finRange _).all (fun idx =>
                      descParRolesOfRoles d rs idx == parRoles (idx.cast (congrArg List.length hpool_eq))) then
                    descTermCostWith vPowData probNum d rs p +
                      tl.foldr (fun (rs', p') acc =>
                        if descKindOfRoles d rs' == c &&
                           (List.finRange _).all (fun idx =>
                             descParRolesOfRoles d rs' idx == parRoles (idx.cast (congrArg List.length hpool_eq))) then
                          descTermCostWith vPowData probNum d rs' p' + acc
                        else acc) 0
                  else
                    tl.foldr (fun (rs', p') acc =>
                      if descKindOfRoles d rs' == c &&
                         (List.finRange _).all (fun idx =>
                           descParRolesOfRoles d rs' idx == parRoles (idx.cast (congrArg List.length hpool_eq))) then
                        descTermCostWith vPowData probNum d rs' p' + acc
                      else acc) 0) * singleReqDemand g inst parRoles s) =
                (∑ parRoles : Fin (c9aReqParPools g inst).length → Role,
                  if parRoles = pr0 then descTermCostWith vPowData probNum d rs p * singleReqDemand g inst parRoles s else 0) +
                (∑ parRoles : Fin (c9aReqParPools g inst).length → Role,
                  (tl.foldr (fun (rs', p') acc =>
                    if descKindOfRoles d rs' == c &&
                       (List.finRange _).all (fun idx =>
                         descParRolesOfRoles d rs' idx == parRoles (idx.cast (congrArg List.length hpool_eq))) then
                      descTermCostWith vPowData probNum d rs' p' + acc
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
    exact hind (b8Get3 [] shapeTablesData d.shapeId.val)
  unfold computeReqSumVecFast
  by_cases hg77 : g.val < 77
  · have hcond : g.val < 77 ∧ c9aIsSupPol g = false := ⟨hg77, hreq⟩
    have hgeq : (⟨g.val, by omega⟩ : Pol) = g := Fin.ext rfl
    simp only [hg77, ↓reduceDIte, hgeq, hreq, Bool.false_eq_true, ↓reduceIte]
    let e : Fin (policies[g.val]!).length ≃ C9aReqInstr g := (reqInstrEquiv hcond).symm
    have hpol := policies_and_couplings_ok; unfold checkPoliciesAndCouplings at hpol
    simp only [Bool.and_eq_true, beq_iff_eq] at hpol
    have hp := List.all_eq_true.mp hpol.1.2 g.val (List.mem_range.mpr hg77)
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    have hnotSup : ((policies[g.val]!)[0]!).distPos ≠ -1 := by
      have hsz : policies.size = 77 := hpol.1.1.1
      have hsf := hreq; unfold c9aIsSupPol at hsf; rw [dite_eq_left_of_eq_true (eq_true (by omega))] at hsf
      have hltp : g.val < policies.size := by omega
      have hpos : policies[g.val]! = policies[g.val]'hltp := getElem!_pos policies g.val hltp
      rw [hpos]
      generalize hpl : policies[g.val]'hltp = pl at hsf ⊢
      cases pl with
      | nil =>
        have hne : (policies[g.val]!).isEmpty = false := by simpa using hp.1
        rw [hpos, hpl] at hne; cases hne
      | cons x xs =>
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
        intro heq; simp [heq] at hsf
    have hsid_all : ∀ i : Fin (policies[g.val]!).length, ((policies[g.val]!).get i).shapeId < 92 := by
      intro i
      have hpi := List.all_eq_true.mp hp.2.2 ((policies[g.val]!).get i) (List.get_mem _ _)
      simp only [hnotSup, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hpi
      exact hpi.2.1.1.1.1.1.1.1
    let stepFn (pi : PolInstr) (acc : ℕ × List ℕ) : ℕ × List ℕ :=
      if hsid : pi.shapeId < 92 then
        let d : ReqDesc := ⟨⟨pi.shapeId, hsid⟩, pi.entries, false, pi.distPos.toNat, 0, ⟨0, by omega⟩, ⟨1, by omega⟩⟩
        (b8Get3 [] shapeTablesData pi.shapeId).foldr (fun (rs, p) subAcc =>
          if descKindOfRoles d rs == ⟨c.val % 3, Nat.mod_lt _ (by omega)⟩ then
            addTermDemand (descTermCostWith vPowData pi.probNum d rs p) d rs subAcc
          else subAcc) acc
      else acc
    have hstep_eq : ∀ (i : Fin (policies[g.val]!).length) (acc : ℕ × List ℕ), acc.2.length = 36 →
        let res := stepFn ((policies[g.val]!).get i) acc
        res.2.length = 36 ∧
        res.1 = acc.1 + (∑ parRoles : Fin (c9aReqParPools g (e i)).length → Role, reqCostInt g (e i) c parRoles) ∧
        (∀ s : Typ, res.2[idxOfTyp s]! = acc.2[idxOfTyp s]! +
          ∑ parRoles : Fin (c9aReqParPools g (e i)).length → Role,
            reqCostInt g (e i) c parRoles * singleReqDemand g (e i) parRoles s) := by
      intro i acc hacc
      have hsid := hsid_all i
      let pi := (policies[g.val]!).get i
      let d : ReqDesc := ⟨⟨pi.shapeId, hsid⟩, pi.entries, false, pi.distPos.toNat, 0, ⟨0, by omega⟩, ⟨1, by omega⟩⟩
      have he_eq : reqInstrEquiv hcond (e i) = i := (reqInstrEquiv hcond).apply_symm_apply i
      have hd : reqDescOf g (e i) = some d := by
        unfold reqDescOf; rw [dite_eq_left_of_eq_true (eq_true hcond)]; simp only [he_eq, hsid, ↓reduceDIte]; rfl
      have hpn : pi.probNum = if h1 : g.val < 77 ∧ c9aIsSupPol g = false then
          ((policies[g.val]!).get (reqInstrEquiv h1 (e i))).probNum else 1 := by
        rw [dite_eq_left_of_eq_true (eq_true hcond), he_eq]
      dsimp only [stepFn]
      rw [dite_eq_left_of_eq_true (eq_true hsid)]
      exact hsingle_inst (e i) d hd pi.probNum hpn acc hacc
    have hfold_list : ∀ (l : List (Fin (policies[g.val]!).length)),
        let res := (l.map fun i => (policies[g.val]!).get i).foldr stepFn zero37
        res.2.length = 36 ∧
        res.1 = (l.map fun i => ∑ parRoles : Fin (c9aReqParPools g (e i)).length → Role,
          reqCostInt g (e i) c parRoles).sum ∧
        (∀ s : Typ, res.2[idxOfTyp s]! = (l.map fun i =>
          ∑ parRoles : Fin (c9aReqParPools g (e i)).length → Role,
            reqCostInt g (e i) c parRoles * singleReqDemand g (e i) parRoles s).sum) := by
      intro l
      induction l with
      | nil =>
        refine ⟨List.length_replicate, rfl, fun s => ?_⟩
        have hlt := idxOfTyp_lt s
        simp only [List.map_nil, List.foldr_nil, List.sum_nil, zero37,
          List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show idxOfTyp s < (List.replicate 36 0).length by simp [hlt]),
          List.getElem_replicate, Option.getD_some]
      | cons i is ih =>
        simp only [List.map_cons, List.foldr_cons, List.sum_cons]
        have hs := hstep_eq i _ ih.1
        refine ⟨hs.1, ?_, fun s => ?_⟩
        · rw [hs.2.1, ih.2.1]; omega
        · rw [hs.2.2 s, ih.2.2 s]; omega
    have hfr_map : (List.finRange (policies[g.val]!).length).map (fun i => (policies[g.val]!).get i) =
        policies[g.val]! := by
      apply List.ext_getElem <;> simp
    have hres := hfold_list (List.finRange (policies[g.val]!).length)
    rw [hfr_map] at hres
    refine ⟨hres.1, ?_, fun s => ?_⟩
    · rw [hres.2.1, ← Equiv.sum_comp e, Fin.sum_univ_def]
    · rw [hres.2.2 s, ← Equiv.sum_comp e, Fin.sum_univ_def]
  · have hcond : ¬ (g.val < 77 ∧ c9aIsSupPol g = false) := fun h => hg77 h.1
    have hpol := policies_and_couplings_ok; unfold checkPoliciesAndCouplings at hpol
    simp only [Bool.and_eq_true] at hpol
    have hc := List.all_eq_true.mp hpol.2 (g.val - 77) (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hsid : (couplings[g.val - 77]!).shapeId < 92 := hc.1.1.1.1.1.1.1.1.1.1.1.1
    simp only [hg77, hg, ↓reduceDIte, hsid]
    let e : Fin 1 ≃ C9aReqInstr g := by
      unfold C9aReqInstr; simp only [hcond, ↓reduceIte]; exact Equiv.refl _
    let cp := couplings[g.val - 77]!
    let sA : Slot := if cp.slotA == 1 then ⟨1, by omega⟩ else ⟨2, by omega⟩
    let sB : Slot := if cp.slotB == 1 then ⟨1, by omega⟩ else ⟨2, by omega⟩
    let d : ReqDesc := ⟨⟨cp.shapeId, hsid⟩, cp.entries, true, cp.posJ, cp.posK, sA, sB⟩
    have hd : reqDescOf g (e ⟨0, by omega⟩) = some d := by
      unfold reqDescOf
      rw [dite_eq_right_of_eq_false (eq_false hcond), dite_eq_left_of_eq_true (eq_true (by omega))]
      simp only [hsid, ↓reduceDIte]; rfl
    have hpn : (1 : ℕ) = if h1 : g.val < 77 ∧ c9aIsSupPol g = false then
        ((policies[g.val]!).get (reqInstrEquiv h1 (e ⟨0, by omega⟩))).probNum else 1 := by
      rw [dite_eq_right_of_eq_false (eq_false hcond)]
    have hsi := hsingle_inst (e ⟨0, by omega⟩) d hd 1 hpn zero37 List.length_replicate
    refine ⟨hsi.1, ?_, fun s => ?_⟩
    · rw [hsi.2.1, ← Equiv.sum_comp e]; simp [zero37]
    · have hz0 : zero37.2[idxOfTyp s]! = 0 := by
        have hlt := idxOfTyp_lt s
        simp only [zero37, List.getElem!_eq_getElem?_getD,
          List.getElem?_eq_getElem (show idxOfTyp s < (List.replicate 36 0).length by simp [hlt]),
          List.getElem_replicate, Option.getD_some]
      rw [hsi.2.2 s, hz0, Nat.zero_add, ← Equiv.sum_comp e]; simp

/-! ## 6. Concrete `C9aAlt σ`, `c9aN_alt`, `hN_le`, and All-295 Bit-for-Bit Aggregation -/

/-- Exact expanded alternative `C9aAlt σ` for signature `σ : Sig18`. -/
structure C9aAlt (σ : Sig18) where
  bp : Fin 5
  lIdx : Fin (allLeftBins[bp.val]!).length
  hSig : binSig ((allLeftBins[bp.val]!).get lIdx) = σ
  rIdx : Fin (allRightBins[(rightBlock bp).val]!).length
  reqL : ∀ idx : Fin (binT ((allLeftBins[bp.val]!).get lIdx)).length,
    Σ inst : C9aReqInstr ((binT ((allLeftBins[bp.val]!).get lIdx)).get idx).1,
      Fin (c9aReqParPools ((binT ((allLeftBins[bp.val]!).get lIdx)).get idx).1 inst).length → Role
  reqR : ∀ idx : Fin (binT' ((allRightBins[(rightBlock bp).val]!).get rIdx)).length,
    Σ inst : C9aReqInstr ((binT' ((allRightBins[(rightBlock bp).val]!).get rIdx)).get idx).1,
      Fin (c9aReqParPools ((binT' ((allRightBins[(rightBlock bp).val]!).get rIdx)).get idx).1 inst).length → Role

/-- Equivalence to a standard nested Sigma type giving `Fintype` and `DecidableEq` cleanly! -/
def c9aAltEquiv (σ : Sig18) :
    C9aAlt σ ≃
      Σ bp : Fin 5,
      Σ lIdx : {i : Fin (allLeftBins[bp.val]!).length // binSig ((allLeftBins[bp.val]!).get i) = σ},
      Σ rIdx : Fin (allRightBins[(rightBlock bp).val]!).length,
        (∀ idx : Fin (binT ((allLeftBins[bp.val]!).get lIdx.val)).length,
          Σ inst : C9aReqInstr ((binT ((allLeftBins[bp.val]!).get lIdx.val)).get idx).1,
            Fin (c9aReqParPools _ inst).length → Role) ×
        (∀ idx : Fin (binT' ((allRightBins[(rightBlock bp).val]!).get rIdx)).length,
          Σ inst : C9aReqInstr ((binT' ((allRightBins[(rightBlock bp).val]!).get rIdx)).get idx).1,
            Fin (c9aReqParPools _ inst).length → Role) where
  toFun z := ⟨z.bp, ⟨z.lIdx, z.hSig⟩, z.rIdx, z.reqL, z.reqR⟩
  invFun x := ⟨x.1, x.2.1.val, x.2.1.property, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩
  left_inv z := by cases z; rfl
  right_inv x := by rcases x with ⟨bp, ⟨l, hl⟩, r, rL, rR⟩; rfl

instance (σ : Sig18) : Fintype (C9aAlt σ) := Fintype.ofEquiv _ (c9aAltEquiv σ).symm
instance (σ : Sig18) : DecidableEq (C9aAlt σ) := Equiv.decidableEq (c9aAltEquiv σ)

def c9aAltS {σ : Sig18} (z : C9aAlt σ) : List (Pol × Role) :=
  binS ((allLeftBins[z.bp.val]!).get z.lIdx)

def c9aAltT {σ : Sig18} (z : C9aAlt σ) : List (Pol × Fin 3) :=
  binT ((allLeftBins[z.bp.val]!).get z.lIdx)

def c9aAltT' {σ : Sig18} (z : C9aAlt σ) : List (Pol × Fin 3) :=
  binT' ((allRightBins[(rightBlock z.bp).val]!).get z.rIdx)

lemma c9aAltCompat {σ : Sig18} (z : C9aAlt σ) : sigCompat σ (c9aAltS z) := by
  unfold sigCompat c9aAltS
  set lb := (allLeftBins[z.bp.val]!).get z.lIdx
  have hval := leftBin_valid z.bp (List.get_mem _ z.lIdx)
  have hsig : binSig lb = σ := z.hSig
  rw [← hsig]
  unfold binSig binSigList binS
  have hlen : (lb.supKey.map fun p => 2 * supPoolOf p.1 + p.2).length ≤ 2 := by
    have h1 : lb.supKey.length + lb.reqKey.length ≤ 2 := hval.1; simp; omega
  have hb36 : ∀ t ∈ lb.supKey.map (fun p => 2 * supPoolOf p.1 + p.2), t < 36 := by
    intro t ht; rw [List.mem_map] at ht; rcases ht with ⟨p, hp, rfl⟩
    have hpv := hval.2.1 p hp
    have hlt18 := supPoolOf_lt hpv.1 (by
      have hmod : p.1 % 192 = p.1 := Nat.mod_eq_of_lt (by omega)
      have heq : (⟨p.1 % 192, Nat.mod_lt _ (by omega)⟩ : Pol) = ⟨p.1, by omega⟩ := Fin.ext hmod
      rw [← heq]; exact hpv.2.1)
    omega
  have hlist : (sigToList (natListToSig (lb.supKey.map fun p => 2 * supPoolOf p.1 + p.2))).map Prod.snd =
      (lb.supKey.map fun p => 2 * supPoolOf p.1 + p.2).map (fun t => t % 2 == 1) := by
    have aux : ∀ l : List ℕ, l.length ≤ 2 →
        (sigToList (natListToSig l)).map Prod.snd = l.map (fun t => t % 2 == 1) := by
      intro l hl; match l with
      | [] => rfl
      | [t] => rfl
      | [t1, t2] => rfl
      | _ :: _ :: _ :: _ => simp at hl
    exact aux _ hlen
  rw [hlist, List.map_map, List.map_map]
  apply List.map_congr_left
  intro p hp
  have hp2 := (hval.2.1 p hp).2.2
  dsimp only [Function.comp_apply, toPolRole]
  interval_cases h : p.2 <;> simp

lemma c9aAlt_ext {σ : Sig18} (z₁ z₂ : C9aAlt σ)
    (hbp : z₁.bp = z₂.bp) (hS : c9aAltS z₁ = c9aAltS z₂)
    (hT : c9aAltT z₁ = c9aAltT z₂) (hT' : c9aAltT' z₁ = c9aAltT' z₂)
    (hL : HEq z₁.reqL z₂.reqL) (hR : HEq z₁.reqR z₂.reqR) : z₁ = z₂ := by
  rcases z₁ with ⟨bp1, l1, hs1, r1, reqL1, reqR1⟩
  rcases z₂ with ⟨bp2, l2, hs2, r2, reqL2, reqR2⟩
  dsimp only at hbp hS hT hT' hL hR
  subst hbp
  have hv1 := leftBin_valid bp1 (List.get_mem _ l1)
  have hv2 := leftBin_valid bp1 (List.get_mem _ l2)
  have hSupEq : ((allLeftBins[bp1.val]!).get l1).supKey = ((allLeftBins[bp1.val]!).get l2).supKey :=
    map_toPolRole_inj
      (fun p hp => ⟨by have := (hv1.2.1 p hp).1; omega, (hv1.2.1 p hp).2.2⟩)
      (fun p hp => ⟨by have := (hv2.2.1 p hp).1; omega, (hv2.2.1 p hp).2.2⟩) hS
  have hReqEq : ((allLeftBins[bp1.val]!).get l1).reqKey = ((allLeftBins[bp1.val]!).get l2).reqKey :=
    map_toPolKind_inj
      (fun p hp => ⟨by have := (hv1.2.2.1 p hp).1; omega, (hv1.2.2.1 p hp).2.2⟩)
      (fun p hp => ⟨by have := (hv2.2.2.1 p hp).1; omega, (hv2.2.2.1 p hp).2.2⟩) hT
  have hl_eq : l1 = l2 := by
    have hnd := leftBins_keys_nodup bp1
    have hget : ((allLeftBins[bp1.val]!).map fun lb => (lb.supKey, lb.reqKey)).get (l1.cast (by simp)) =
        ((allLeftBins[bp1.val]!).map fun lb => (lb.supKey, lb.reqKey)).get (l2.cast (by simp)) := by
      simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]
      simp only [List.get_eq_getElem] at hSupEq hReqEq
      exact Prod.ext hSupEq hReqEq
    have hc := (List.Nodup.get_inj_iff hnd).mp hget
    exact Fin.ext (by simpa using congrArg Fin.val hc)
  have hrv1 := rightBin_valid (rightBlock bp1) (List.get_mem _ r1)
  have hrv2 := rightBin_valid (rightBlock bp1) (List.get_mem _ r2)
  have hRReqEq : ((allRightBins[(rightBlock bp1).val]!).get r1).reqKey =
      ((allRightBins[(rightBlock bp1).val]!).get r2).reqKey :=
    map_toPolKind_inj
      (fun p hp => ⟨by have := (hrv1.2.1 p hp).1; omega, (hrv1.2.1 p hp).2.2⟩)
      (fun p hp => ⟨by have := (hrv2.2.1 p hp).1; omega, (hrv2.2.1 p hp).2.2⟩) hT'
  have hr_eq : r1 = r2 := by
    have hnd := rightBins_keys_nodup (rightBlock bp1)
    have hget : ((allRightBins[(rightBlock bp1).val]!).map RightBin.reqKey).get (r1.cast (by simp)) =
        ((allRightBins[(rightBlock bp1).val]!).map RightBin.reqKey).get (r2.cast (by simp)) := by
      simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]
      simpa [List.get_eq_getElem] using hRReqEq
    have hc := (List.Nodup.get_inj_iff hnd).mp hget
    exact Fin.ext (by simpa using congrArg Fin.val hc)
  subst hl_eq; subst hr_eq
  rw [heq_iff_eq] at hL hR
  subst hL; subst hR
  rfl

/-- Exact integer alternative weight `c9aN_alt σ z` (scaled by `G^6 = C9a.Bilateral.G6`). -/
def c9aN_alt (σ : Sig18) (z : C9aAlt σ) : ℕ :=
  let lb := (allLeftBins[z.bp.val]!).get z.lIdx
  let rb := (allRightBins[(rightBlock z.bp).val]!).get z.rIdx
  let wL := wtPolyFast vPowData lb.poly * c9aG ^ (2 - lb.supKey.length - lb.reqKey.length)
  let wR := wtPolyFast vPowData rb.poly * c9aG ^ (2 - rb.reqKey.length)
  let prodL := ∏ idx : Fin (binT lb).length,
    reqCostInt ((binT lb).get idx).1 (z.reqL idx).1 ((binT lb).get idx).2 (z.reqL idx).2
  let prodR := ∏ idx : Fin (binT' rb).length,
    reqCostInt ((binT' rb).get idx).1 (z.reqR idx).1 ((binT' rb).get idx).2 (z.reqR idx).2
  c9aG ^ lb.supKey.length * ((wL * prodL) * (wR * prodR))

/-- Exact supply probability product equals `1` for every `z : C9aAlt σ` (all 18 supply policies are deterministic!). -/
lemma supProbProd_eq_one {σ : Sig18} (z : C9aAlt σ) :
    ((sigToList σ).zip (c9aAltS z)).foldl (fun acc p => acc * c9aSupProb p.2.1 p.1.1) 1 = 1 := by
  rcases z with ⟨bp, lIdx, rfl, rIdx, reqL, reqR⟩
  set lb := (allLeftBins[bp.val]!).get lIdx
  have hval := leftBin_valid bp (List.get_mem _ lIdx)
  unfold binSig binSigList c9aAltS binS
  dsimp only
  have hlen : lb.supKey.length ≤ 2 := by
    have h1 : lb.supKey.length + lb.reqKey.length ≤ 2 := hval.1; omega
  have hterm : ∀ p ∈ lb.supKey, c9aSupProb (toPolRole p).1 (typOfIdx (2 * supPoolOf p.1 + p.2)).1 = 1 := by
    intro p hp
    have hpv := hval.2.1 p hp
    have hmod : p.1 % 192 = p.1 := Nat.mod_eq_of_lt (by omega)
    have hpol_eq : (toPolRole p).1 = ⟨p.1, by omega⟩ := Fin.ext hmod
    have hsup : c9aIsSupPol ⟨p.1, by omega⟩ = true := by rw [← hpol_eq]; exact hpv.2.1
    have hlt18 := supPoolOf_lt hpv.1 hsup
    have hpool_eq : (typOfIdx (2 * supPoolOf p.1 + p.2)).1 = ⟨supPoolOf p.1, hlt18⟩ := by
      apply Fin.ext; unfold typOfIdx
      have hp2 := hpv.2.2
      dsimp only
      have hdiv : (2 * supPoolOf p.1 + p.2) / 2 = supPoolOf p.1 := by omega
      rw [hdiv, Nat.mod_eq_of_lt hlt18]
    rw [hpol_eq, hpool_eq]
    exact c9aSupProb_of_supPoolOf hpv.1 hsup
  match hsk : lb.supKey with
  | [] => simp [natListToSig, sigToList]
  | [p1] =>
    have h1 := hterm p1 (by rw [hsk]; exact List.mem_cons_self)
    simp [natListToSig, sigToList, h1]
  | [p1, p2] =>
    have h1 := hterm p1 (by rw [hsk]; exact List.mem_cons_self)
    have h2 := hterm p2 (by rw [hsk]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    simp [natListToSig, sigToList, h1, h2]
  | _ :: _ :: _ :: _ => rw [hsk] at hlen; simp at hlen

/-- **Soundness of `c9aN_alt` (`CertifiedBilateralSystem.hN_le`)**:
    `(c9aN_alt σ z : ℝ) / G6 ≤ altExactWt z`! -/
theorem c9a_hN_le (σ : Sig18) (z : C9aAlt σ) :
    (c9aN_alt σ z : ℝ) / (C9a.Bilateral.G6 : ℝ) ≤
      (∑ r ∈ Finset.univ.filter (fun r : C9aLeftRow (leftBlock z.bp) =>
          ((c9aLeftSupMarks r).map Prod.snd) = c9aAltS z ∧
          ((c9aLeftReqCalls r).map Prod.snd) = c9aAltT z),
        pwWeight recordBound (rowRemCode false (leftBlock z.bp) r)) *
      (∑ r' ∈ Finset.univ.filter (fun r' : C9aRightRow (rightBlock z.bp) =>
          ((c9aRightReqCalls r').map Prod.snd) = c9aAltT' z),
        pwWeight recordBound (rowRemCode true (rightBlock z.bp) r')) *
      (((sigToList σ).zip (c9aAltS z)).foldl (fun acc p => acc * c9aSupProb p.2.1 p.1.1) 1) *
      (∏ idx : Fin (c9aAltT z).length,
          let g := ((c9aAltT z).get idx).1
          let c := ((c9aAltT z).get idx).2
          let req := z.reqL idx
          let pools := c9aReqParPools g req.1
          c9aReqProb g req.1 * c9aJointClassWt recordBound g req.1 c req.2 *
            ∏ p : Fin pools.length, c9aX (pools.get p, req.2 p)) *
      (∏ idx : Fin (c9aAltT' z).length,
          let g := ((c9aAltT' z).get idx).1
          let c := ((c9aAltT' z).get idx).2
          let req := z.reqR idx
          let pools := c9aReqParPools g req.1
          c9aReqProb g req.1 * c9aJointClassWt recordBound g req.1 c req.2 *
            ∏ p : Fin pools.length, c9aX (pools.get p, req.2 p)) := by
  set lb := (allLeftBins[z.bp.val]!).get z.lIdx
  set rb := (allRightBins[(rightBlock z.bp).val]!).get z.rIdx
  have hlv := leftBin_valid z.bp (List.get_mem _ z.lIdx)
  have hrv := rightBin_valid (rightBlock z.bp) (List.get_mem _ z.rIdx)
  rw [supProbProd_eq_one z, mul_one, G6_eq_G_pow_6]
  unfold c9aAltS c9aAltT c9aAltT' leftBlock
  rw [leftTable_sum_eq z.bp (List.get_mem _ z.lIdx),
      rightTable_sum_eq (rightBlock z.bp) (List.get_mem _ z.rIdx)]
  unfold c9aN_alt
  dsimp only
  rw [wtPolyFast_eq hlv.2.2.2, wtPolyFast_eq hrv.2.2]
  have hG_pos : (0 : ℝ) < (c9aG : ℝ) := Nat.cast_pos.mpr (by unfold c9aG; decide)
  have hG_ne : (c9aG : ℝ) ≠ 0 := hG_pos.ne'
  -- Exact cancellation of powers of `G`: `|S| + (2 - |S| - |T|) + |T| + 1 = 3`, `(2 - |T'|) + |T'| + 1 = 3`!
  have hexpL : lb.supKey.length + (2 - lb.supKey.length - lb.reqKey.length) +
      (binT lb).length + 1 = 3 := by
    have h1 : lb.supKey.length + lb.reqKey.length ≤ 2 := hlv.1; unfold binT; simp; omega
  have hexpR : (2 - rb.reqKey.length) + (binT' rb).length + 1 = 3 := by
    have h1 : rb.reqKey.length ≤ 2 := hrv.1; unfold binT'; simp; omega
  have hG6_split : (c9aG : ℝ) ^ 6 =
      ((c9aG : ℝ) ^ lb.supKey.length * (c9aG : ℝ) ^ (2 - lb.supKey.length - lb.reqKey.length) *
       (c9aG : ℝ) ^ (2 - rb.reqKey.length)) *
      ((c9aG : ℝ) * (c9aG : ℝ) * (c9aG : ℝ) ^ (binT lb).length * (c9aG : ℝ) ^ (binT' rb).length) := by
    rw [show (c9aG : ℝ) * (c9aG : ℝ) = (c9aG : ℝ) ^ 2 by ring]
    repeat rw [← pow_add]
    congr 1; omega
  have hcast_eq :
      ((c9aG ^ lb.supKey.length *
        ((wtPoly lb.poly * c9aG ^ (2 - lb.supKey.length - lb.reqKey.length) *
          ∏ idx : Fin (binT lb).length, reqCostInt ((binT lb).get idx).1 (z.reqL idx).1 ((binT lb).get idx).2 (z.reqL idx).2) *
         (wtPoly rb.poly * c9aG ^ (2 - rb.reqKey.length) *
          ∏ idx : Fin (binT' rb).length, reqCostInt ((binT' rb).get idx).1 (z.reqR idx).1 ((binT' rb).get idx).2 (z.reqR idx).2)) : ℕ) : ℝ) /
        ((c9aG ^ 6 : ℕ) : ℝ) =
      ((wtPoly lb.poly : ℝ) / (c9aG : ℝ)) *
      ((wtPoly rb.poly : ℝ) / (c9aG : ℝ)) *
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
        ∏ p : Fin (c9aReqParPools _ (z.reqL idx).1).length, c9aX ((c9aReqParPools _ (z.reqL idx).1).get p, (z.reqL idx).2 p) :=
    hprod_le_real Finset.univ _ _ (fun idx _ => by positivity) fun idx _ =>
      reqCostInt_div_G_le ((binT lb).get idx).1 (z.reqL idx).1 ((binT lb).get idx).2 (z.reqL idx).2
  have h4 : (∏ idx : Fin (binT' rb).length,
        (reqCostInt ((binT' rb).get idx).1 (z.reqR idx).1 ((binT' rb).get idx).2 (z.reqR idx).2 : ℝ) / (c9aG : ℝ)) ≤
      ∏ idx : Fin (binT' rb).length,
        c9aReqProb ((binT' rb).get idx).1 (z.reqR idx).1 *
        c9aJointClassWt recordBound ((binT' rb).get idx).1 (z.reqR idx).1 ((binT' rb).get idx).2 (z.reqR idx).2 *
        ∏ p : Fin (c9aReqParPools _ (z.reqR idx).1).length, c9aX ((c9aReqParPools _ (z.reqR idx).1).get p, (z.reqR idx).2 p) :=
    hprod_le_real Finset.univ _ _ (fun idx _ => by positivity) fun idx _ =>
      reqCostInt_div_G_le ((binT' rb).get idx).1 (z.reqR idx).1 ((binT' rb).get idx).2 (z.reqR idx).2
  have hnn1 : 0 ≤ (wtPoly lb.poly : ℝ) / (c9aG : ℝ) := by positivity
  have hnn2 : 0 ≤ (wtPoly rb.poly : ℝ) / (c9aG : ℝ) := by positivity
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
      ∏ p : Fin (c9aReqParPools _ (z.reqL idx).1).length, c9aX ((c9aReqParPools _ (z.reqL idx).1).get p, (z.reqL idx).2 p) :=
    le_trans hnn3 h3
  exact mul_le_mul (mul_le_mul (mul_le_mul h1 h2 hnn2 hp1) h3 hnn3 (mul_nonneg hp1 hp2)) h4 hnn4
    (mul_nonneg (mul_nonneg hp1 hp2) hp3)

/-! ### Exact Factored 37-Vector Aggregation & Bit-for-Bit Match Against All 295 Listing Rows -/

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

private lemma all_295_agg_ok :
    (aggBuckets.zip C9a.Bilateral.allListingRows).all (fun (b, r) =>
      sumBucketBilinear b.sig.length b.bins == (r.valV, r.needs)) = true := by
  rw [List.all_eq_true]
  intro p hp
  rw [List.mem_iff_getElem] at hp
  rcases hp with ⟨k, hk, rfl⟩
  let xs := aggBuckets.zip C9a.Bilateral.allListingRows
  have hlen : xs.length = 295 := by
    have h1 := bucket_sigs_ok; unfold checkBucketSigs at h1
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    have h2 := C9a.Bilateral.all_295_rows_indexed.1
    simp [xs, h1.1.1, h2]
  by_cases h0 : k < 100
  · have hmem : xs[k]'hk ∈ xs.take 100 := by
      rw [List.mem_iff_getElem]
      exact ⟨k, by simp [hlen]; omega, by simp⟩
    exact List.all_eq_true.mp all_295_agg_ok_0 _ hmem
  · by_cases h1 : k < 200
    · have hmem : xs[k]'hk ∈ (xs.drop 100).take 100 := by
        rw [List.mem_iff_getElem]
        exact ⟨k - 100, by simp [hlen]; omega, by simp [show 100 + (k - 100) = k by omega]⟩
      exact List.all_eq_true.mp all_295_agg_ok_1 _ hmem
    · have hk295 : k < 295 := hlen ▸ hk
      have hmem : xs[k]'hk ∈ xs.drop 200 := by
        rw [List.mem_iff_getElem]
        exact ⟨k - 200, by simp [hlen]; omega, by simp [show 200 + (k - 200) = k by omega]⟩
      exact List.all_eq_true.mp all_295_agg_ok_2 _ hmem

private lemma replicate_zero_getElem! (t : ℕ) (ht : t < 36) :
    (List.replicate 36 (0 : ℕ))[t]! = 0 := by
  rw [getElem!_pos (List.replicate 36 (0 : ℕ)) t (by simp [ht]), List.getElem_replicate]

/-- Fast 3-case `binMass37` agrees identically with the general `foldl vCross37` form for `reqKey.length ≤ 2`. -/
private lemma binMass37_eq_foldl (supLen : ℕ) (reqKey : List (ℕ × ℕ)) (p : Poly)
    (hlen : reqKey.length ≤ 2)
    (hreq : ∀ rc ∈ reqKey, (reqSumVecAt rc.1 rc.2).2.length = 36) :
    binMass37 vPowData supLen reqKey p =
      reqKey.foldl (fun acc rc => vCross37 acc (reqSumVecAt rc.1 rc.2))
        (vScale37 (wtPolyFast vPowData p * c9aG ^ (2 - supLen - reqKey.length)) unit37) := by
  have hunit : ∀ w : ℕ, vScale37 w unit37 = (w, List.replicate 36 0) := by
    intro w; unfold vScale37 unit37; apply Prod.ext
    · simp
    · simp
  have hcross_zero : ∀ (w : ℕ) (r : ℕ × List ℕ), r.2.length = 36 →
      vCross37 (w, List.replicate 36 0) r = vScale37 w r := by
    intro w r hr; unfold vCross37 vScale37; apply Prod.ext
    · rfl
    · apply List.ext_getElem
      · simp [hr]
      · intro k h1 h2
        simp only [List.getElem_zipWith, List.getElem_replicate, List.getElem_map, Nat.zero_mul, Nat.add_zero]
  have hcross_scale : ∀ (w : ℕ) (r1 r2 : ℕ × List ℕ), r1.2.length = 36 → r2.2.length = 36 →
      vCross37 (vScale37 w r1) r2 = vScale37 w (vCross37 r1 r2) := by
    intro w r1 r2 h1 h2; unfold vCross37 vScale37; apply Prod.ext
    · dsimp only; ring
    · apply List.ext_getElem
      · simp [h1, h2]
      · intro k hk1 hk2
        simp only [List.getElem_zipWith, List.getElem_map]
        ring
  match reqKey with
  | [] => unfold binMass37; rw [hunit]; rfl
  | [rc1] =>
    unfold binMass37; rw [hunit]
    simp only [List.foldl_cons, List.foldl_nil]
    exact (hcross_zero _ _ (hreq rc1 List.mem_cons_self)).symm
  | [rc1, rc2] =>
    unfold binMass37; rw [hunit]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [hcross_zero _ _ (hreq rc1 List.mem_cons_self),
        hcross_scale _ _ _ (hreq rc1 List.mem_cons_self) (hreq rc2 (List.mem_cons_of_mem _ List.mem_cons_self))]
  | _ :: _ :: _ :: _ => simp at hlen

/-- Core `vCross37` factorization lemma for a list of request calls `reqKey`! -/
private lemma binMass37_exact (supLen : ℕ) (reqKey : List (ℕ × ℕ)) (p : Poly)
    (hlen : reqKey.length ≤ 2)
    (hreq : ∀ rc ∈ reqKey, rc.1 < 123 ∧ c9aIsSupPol ⟨rc.1 % 192, Nat.mod_lt _ (by omega)⟩ = false ∧ rc.2 < 3) :
    let m := binMass37 vPowData supLen reqKey p
    let T := reqKey.map toPolKind
    let w0 := wtPolyFast vPowData p * c9aG ^ (2 - supLen - reqKey.length)
    m.2.length = 36 ∧
    m.1 = w0 * (∑ req : (idx : Fin T.length) → Σ inst : C9aReqInstr (T.get idx).1,
        Fin (c9aReqParPools _ inst).length → Role,
      ∏ idx : Fin T.length, reqCostInt (T.get idx).1 (req idx).1 (T.get idx).2 (req idx).2) ∧
    (∀ s : Typ, m.2[idxOfTyp s]! = w0 * (∑ req : (idx : Fin T.length) → Σ inst : C9aReqInstr (T.get idx).1,
        Fin (c9aReqParPools _ inst).length → Role,
      (∏ idx : Fin T.length, reqCostInt (T.get idx).1 (req idx).1 (T.get idx).2 (req idx).2) *
      (∑ idx : Fin T.length, singleReqDemand (T.get idx).1 (req idx).1 (req idx).2 s))) := by
  intro m T w0
  have hlen36 : ∀ rc ∈ reqKey, (reqSumVecAt rc.1 rc.2).2.length = 36 := by
    intro rc hrc
    have h1 := hreq rc hrc
    let g : Pol := ⟨rc.1 % 192, Nat.mod_lt _ (by omega)⟩
    let c : Fin 3 := ⟨rc.2 % 3, Nat.mod_lt _ (by omega)⟩
    have hg_val : g.val = rc.1 := Nat.mod_eq_of_lt (by omega)
    have hc_val : c.val = rc.2 := Nat.mod_eq_of_lt h1.2.2
    have hrs := (reqSumVecAt_exact g (by omega) h1.2.1 c).1
    rwa [hg_val, hc_val] at hrs
  have hm_eq : m = reqKey.foldl (fun acc rc => vCross37 acc (reqSumVecAt rc.1 rc.2)) (vScale37 w0 unit37) :=
    binMass37_eq_foldl supLen reqKey p hlen hlen36
  -- Generalize over initial accumulator `init` (representing prefix of `reqKey`)!
  have hgen : ∀ (l : List (ℕ × ℕ)),
      (∀ rc ∈ l, rc.1 < 123 ∧ c9aIsSupPol ⟨rc.1 % 192, Nat.mod_lt _ (by omega)⟩ = false ∧ rc.2 < 3) →
      ∀ (acc : ℕ × List ℕ), acc.2.length = 36 →
      let res := l.foldl (fun a rc => vCross37 a (reqSumVecAt rc.1 rc.2)) acc
      let Tl := l.map toPolKind
      res.2.length = 36 ∧
      res.1 = acc.1 * (∑ req : (idx : Fin Tl.length) → Σ inst : C9aReqInstr (Tl.get idx).1,
          Fin (c9aReqParPools _ inst).length → Role,
        ∏ idx : Fin Tl.length, reqCostInt (Tl.get idx).1 (req idx).1 (Tl.get idx).2 (req idx).2) ∧
      (∀ s : Typ, res.2[idxOfTyp s]! =
        acc.1 * (∑ req : (idx : Fin Tl.length) → Σ inst : C9aReqInstr (Tl.get idx).1,
            Fin (c9aReqParPools _ inst).length → Role,
          (∏ idx : Fin Tl.length, reqCostInt (Tl.get idx).1 (req idx).1 (Tl.get idx).2 (req idx).2) *
          (∑ idx : Fin Tl.length, singleReqDemand (Tl.get idx).1 (req idx).1 (req idx).2 s)) +
        acc.2[idxOfTyp s]! * (∑ req : (idx : Fin Tl.length) → Σ inst : C9aReqInstr (Tl.get idx).1,
            Fin (c9aReqParPools _ inst).length → Role,
          ∏ idx : Fin Tl.length, reqCostInt (Tl.get idx).1 (req idx).1 (Tl.get idx).2 (req idx).2)) := by
    intro l
    induction l with
    | nil =>
      intro _ acc hacc
      refine ⟨hacc, by simp, fun s => by simp⟩
    | cons rc rest ih =>
      intro hl acc hacc
      have hrc := hl rc List.mem_cons_self
      have hrest := fun q hq => hl q (List.mem_cons_of_mem _ hq)
      let g : Pol := ⟨rc.1 % 192, Nat.mod_lt _ (by omega)⟩
      let c : Fin 3 := ⟨rc.2 % 3, Nat.mod_lt _ (by omega)⟩
      have hg_val : g.val = rc.1 := Nat.mod_eq_of_lt (by omega)
      have hc_val : c.val = rc.2 := Nat.mod_eq_of_lt hrc.2.2
      have hrs := reqSumVecAt_exact g (by omega) hrc.2.1 c
      rw [hg_val, hc_val] at hrs
      have hstep := ih hrest (vCross37 acc (reqSumVecAt rc.1 rc.2)) (vCross37_len hacc hrs.1)
      dsimp only at hstep ⊢
      simp only [List.foldl_cons]
      let Tcons := (rc :: rest).map toPolKind
      let Trest := rest.map toPolKind
      -- Equivalence splitting `Fin Tcons.length` into head `(g, c)` and tail `Fin Trest.length`!
      let HeadTy := Σ inst : C9aReqInstr g, Fin (c9aReqParPools g inst).length → Role
      let TailTy := (idx : Fin Trest.length) → Σ inst : C9aReqInstr (Trest.get idx).1,
        Fin (c9aReqParPools _ inst).length → Role
      let eSplit : ((idx : Fin Tcons.length) → Σ inst : C9aReqInstr (Tcons.get idx).1,
          Fin (c9aReqParPools _ inst).length → Role) ≃ (HeadTy × TailTy) :=
        { toFun := fun f => (f ⟨0, by simp [Tcons]⟩, fun idx => f ⟨idx.val + 1, by simp [Tcons]; exact (by simpa [Trest] using idx.isLt)⟩)
          invFun := fun p idx =>
            match idx with
            | ⟨0, _⟩ => p.1
            | ⟨k + 1, hk⟩ => p.2 ⟨k, by simp [Tcons, Trest] at hk ⊢; omega⟩
          left_inv := fun f => by
            funext ⟨k, hk⟩; cases k <;> rfl
          right_inv := fun ⟨h, t⟩ => by
            ext <;> rfl }
      have hhead_wt : (reqSumVecAt rc.1 rc.2).1 =
          ∑ x : HeadTy, reqCostInt g x.1 c x.2 := by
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
      · -- `.1` product
        rw [hstep.2.1]
        change (acc.1 * (reqSumVecAt rc.1 rc.2).1) * _ = _
        rw [hhead_wt, mul_assoc, Finset.sum_mul_sum]
        congr 1
        rw [← Equiv.sum_comp eSplit.symm]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        exact (hprod_split x y).symm
      · -- `.2[idxOfTyp s]!` cross term
        rw [hstep.2.2 s]
        change (acc.1 * (reqSumVecAt rc.1 rc.2).1) * _ +
            (vCross37 acc (reqSumVecAt rc.1 rc.2)).2[idxOfTyp s]! * _ = _
        rw [vCross37_get hacc hrs.1 (idxOfTyp_lt s), hhead_wt, hhead_dem s]
        have htot_eq :
            (∑ req : (idx : Fin Tcons.length) → Σ inst : C9aReqInstr (Tcons.get idx).1,
                Fin (c9aReqParPools _ inst).length → Role,
              ∏ idx : Fin Tcons.length, reqCostInt (Tcons.get idx).1 (req idx).1 (Tcons.get idx).2 (req idx).2) =
            (∑ x : HeadTy, reqCostInt g x.1 c x.2) *
            (∑ y : TailTy, ∏ idx : Fin Trest.length,
              reqCostInt (Trest.get idx).1 (y idx).1 (Trest.get idx).2 (y idx).2) := by
          rw [Finset.sum_mul_sum, ← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          exact hprod_split x y
        have hdem_eq :
            (∑ req : (idx : Fin Tcons.length) → Σ inst : C9aReqInstr (Tcons.get idx).1,
                Fin (c9aReqParPools _ inst).length → Role,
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
            intro x y
            rw [hprod_split x y, hsum_split x y s]
            ring
          simp_rw [hpair, Finset.sum_add_distrib]
          rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
        rw [htot_eq, hdem_eq]; ring
  have hinit_len : (vScale37 w0 unit37).2.length = 36 := vScale37_len w0 List.length_replicate
  have hres := hgen reqKey hreq (vScale37 w0 unit37) hinit_len
  rw [hm_eq]
  refine ⟨hres.1, ?_, fun s => ?_⟩
  · simpa [vScale37, unit37, w0, T] using hres.2.1
  · have hz0 : (vScale37 w0 unit37).2[idxOfTyp s]! = 0 := by
      rw [vScale37_get w0 List.length_replicate (idxOfTyp_lt s)]
      have hlt := idxOfTyp_lt s
      simp only [unit37, List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem (show idxOfTyp s < (List.replicate 36 0).length by simp [hlt]),
        List.getElem_replicate, Option.getD_some, Nat.mul_zero]
    have h2 := hres.2.2 s
    rw [hz0, Nat.zero_mul, Nat.add_zero] at h2
    simpa [vScale37, unit37, w0, T] using h2

private lemma binMass37_zero_imp (supLen : ℕ) (reqKey : List (ℕ × ℕ)) (p : Poly)
    (hlen : reqKey.length ≤ 2)
    (hreq : ∀ rc ∈ reqKey, rc.1 < 123 ∧ c9aIsSupPol ⟨rc.1 % 192, Nat.mod_lt _ (by omega)⟩ = false ∧ rc.2 < 3)
    (h0 : (binMass37 vPowData supLen reqKey p).1 = 0) :
    ∀ s : Typ, (binMass37 vPowData supLen reqKey p).2[idxOfTyp s]! = 0 := by
  have hbm := binMass37_exact supLen reqKey p hlen hreq
  intro s
  rw [hbm.2.2 s]
  rw [hbm.2.1] at h0
  rcases Nat.mul_eq_zero.mp h0 with hw0 | hsum0
  · rw [hw0, Nat.zero_mul]
  · rw [Finset.sum_eq_zero_iff] at hsum0
    have hz : (∑ req : (idx : Fin (reqKey.map toPolKind).length) →
        Σ inst : C9aReqInstr ((reqKey.map toPolKind).get idx).1,
        Fin (c9aReqParPools _ inst).length → Role,
        (∏ idx : Fin (reqKey.map toPolKind).length,
          reqCostInt ((reqKey.map toPolKind).get idx).1 (req idx).1 ((reqKey.map toPolKind).get idx).2 (req idx).2) *
        (∑ idx : Fin (reqKey.map toPolKind).length,
          singleReqDemand ((reqKey.map toPolKind).get idx).1 (req idx).1 (req idx).2 s)) = 0 := by
      apply Finset.sum_eq_zero; intro req hmem
      rw [hsum0 req hmem, Nat.zero_mul]
    rw [hz, Nat.mul_zero]

private lemma rightBlockVec_exact (b : Fin 5) :
    let rv := rightBlockVec vPowData b.val
    rv.2.length = 36 ∧
    rv.1 = (∑ rIdx : Fin (allRightBins[b.val]!).length,
      let rb := (allRightBins[b.val]!).get rIdx
      wtPolyFast vPowData rb.poly * c9aG ^ (2 - rb.reqKey.length) *
        ∑ reqR : (idx : Fin (binT' rb).length) → Σ inst : C9aReqInstr ((binT' rb).get idx).1,
          Fin (c9aReqParPools _ inst).length → Role,
        ∏ idx : Fin (binT' rb).length,
          reqCostInt ((binT' rb).get idx).1 (reqR idx).1 ((binT' rb).get idx).2 (reqR idx).2) ∧
    (∀ s : Typ, rv.2[idxOfTyp s]! =
      ∑ rIdx : Fin (allRightBins[b.val]!).length,
        let rb := (allRightBins[b.val]!).get rIdx
        wtPolyFast vPowData rb.poly * c9aG ^ (2 - rb.reqKey.length) *
          ∑ reqR : (idx : Fin (binT' rb).length) → Σ inst : C9aReqInstr ((binT' rb).get idx).1,
            Fin (c9aReqParPools _ inst).length → Role,
          (∏ idx : Fin (binT' rb).length,
            reqCostInt ((binT' rb).get idx).1 (reqR idx).1 ((binT' rb).get idx).2 (reqR idx).2) *
          (∑ idx : Fin (binT' rb).length,
            singleReqDemand ((binT' rb).get idx).1 (reqR idx).1 (reqR idx).2 s)) := by
  have hfold : ∀ (l : List (Fin (allRightBins[b.val]!).length)),
      let res := (l.map fun i => (allRightBins[b.val]!).get i).foldr
        (fun rb acc => vAdd37 (binMass37 vPowData 0 rb.reqKey rb.poly) acc) zero37
      res.2.length = 36 ∧
      res.1 = (l.map fun i => (binMass37 vPowData 0 ((allRightBins[b.val]!).get i).reqKey
        ((allRightBins[b.val]!).get i).poly).1).sum ∧
      (∀ s : Typ, res.2[idxOfTyp s]! = (l.map fun i => (binMass37 vPowData 0
        ((allRightBins[b.val]!).get i).reqKey ((allRightBins[b.val]!).get i).poly).2[idxOfTyp s]!).sum) := by
    intro l; induction l with
    | nil =>
      refine ⟨List.length_replicate, rfl, fun s => ?_⟩
      have hlt := idxOfTyp_lt s
      simp only [List.map_nil, List.foldr_nil, List.sum_nil, zero37,
        List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem (show idxOfTyp s < (List.replicate 36 0).length by simp [hlt]),
        List.getElem_replicate, Option.getD_some]
    | cons i is ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      have hrv := rightBin_valid b (List.get_mem _ i)
      have hbm := binMass37_exact 0 ((allRightBins[b.val]!).get i).reqKey ((allRightBins[b.val]!).get i).poly hrv.1 hrv.2.1
      refine ⟨vAdd37_len hbm.1 ih.1, ?_, fun s => ?_⟩
      · change _ + _ = _; rw [ih.2.1]
      · rw [vAdd37_get hbm.1 ih.1 (idxOfTyp_lt s), ih.2.2 s]
  have hfr : (List.finRange (allRightBins[b.val]!).length).map (fun i => (allRightBins[b.val]!).get i) =
      allRightBins[b.val]! := by apply List.ext_getElem <;> simp
  have hr := hfold (List.finRange (allRightBins[b.val]!).length)
  rw [hfr] at hr
  refine ⟨hr.1, ?_, fun s => ?_⟩
  · unfold rightBlockVec; rw [hr.2.1, Fin.sum_univ_def]
    congr 1; apply List.map_congr_left
    intro i _
    have hrv := rightBin_valid b (List.get_mem _ i)
    exact (binMass37_exact 0 ((allRightBins[b.val]!).get i).reqKey
      ((allRightBins[b.val]!).get i).poly hrv.1 hrv.2.1).2.1
  · unfold rightBlockVec; rw [hr.2.2 s, Fin.sum_univ_def]
    congr 1; apply List.map_congr_left
    intro i _
    have hrv := rightBin_valid b (List.get_mem _ i)
    exact (binMass37_exact 0 ((allRightBins[b.val]!).get i).reqKey
      ((allRightBins[b.val]!).get i).poly hrv.1 hrv.2.1).2.2 s

/-- Exact parent demand of `z : C9aAlt σ` for type `s` (matching `BilateralSystem.altParDemand`). -/
def c9aAltParDemand {σ : Sig18} (z : C9aAlt σ) (s : Typ) : ℕ :=
  (∑ idx : Fin (c9aAltT z).length, singleReqDemand ((c9aAltT z).get idx).1 (z.reqL idx).1 (z.reqL idx).2 s) +
  (∑ idx : Fin (c9aAltT' z).length, singleReqDemand ((c9aAltT' z).get idx).1 (z.reqR idx).1 (z.reqR idx).2 s)

private lemma nodup_of_filter_snd_nodup {l : List (ℕ × ℕ)}
    (hlt : ∀ p ∈ l, p.1 < 5)
    (hfib : ∀ bp < 5, ((l.filter fun p => p.1 == bp).map Prod.snd).Nodup) :
    l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rcases x with ⟨b0, i0⟩
    have hb0 : b0 < 5 := hlt (b0, i0) List.mem_cons_self
    have hfib0 := hfib b0 hb0
    simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons] at hfib0
    refine List.nodup_cons.mpr ⟨fun hmem => hfib0.1 ?_,
      ih (fun p hp => hlt p (List.mem_cons_of_mem _ hp)) (fun bp hbp => ?_)⟩
    · exact List.mem_map.mpr ⟨(b0, i0), List.mem_filter.mpr ⟨hmem, beq_self_eq_true _⟩, rfl⟩
    · have hf := hfib bp hbp
      simp only [List.filter_cons] at hf
      split_ifs at hf
      · simp only [List.map_cons, List.nodup_cons] at hf; exact hf.2
      · exact hf

private lemma mem_zip_of_mem_left {α β : Type*} {xs : List α} {ys : List β}
    (hlen : xs.length = ys.length) {a : α} (ha : a ∈ xs) :
    ∃ b, (a, b) ∈ xs.zip ys := by
  rw [List.mem_iff_get] at ha; rcases ha with ⟨i, rfl⟩
  refine ⟨ys.get (i.cast hlen), ?_⟩
  rw [List.mem_iff_get]
  refine ⟨i.cast (by simp [hlen]), ?_⟩
  simp [List.get_eq_getElem]

private lemma mem_zip_of_mem_right {α β : Type*} {xs : List α} {ys : List β}
    (hlen : xs.length = ys.length) {b : β} (hb : b ∈ ys) :
    ∃ a, (a, b) ∈ xs.zip ys := by
  rw [List.mem_iff_get] at hb; rcases hb with ⟨i, rfl⟩
  refine ⟨xs.get (i.cast hlen.symm), ?_⟩
  rw [List.mem_iff_get]
  refine ⟨i.cast (by simp [hlen]), ?_⟩
  simp [List.get_eq_getElem]

private lemma map_eq_of_zip_all {α β γ : Type*} {f : α → γ} {g : β → γ} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length →
      (∀ p ∈ xs.zip ys, f p.1 = g p.2) → xs.map f = ys.map g
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, hall => by
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨hall (x, y) List.mem_cons_self,
      map_eq_of_zip_all (by simpa using hlen) (fun p hp => hall p (List.mem_cons_of_mem _ hp))⟩

private lemma getLeftBinFast_eq (bp : Fin 5) (lIdx : ℕ) (hl : lIdx < (allLeftBins[bp.val]!).length) :
    getLeftBinFast bp.val lIdx = (allLeftBins[bp.val]!)[lIdx]! := by
  have hp := bucket_partition_ok; unfold checkBucketPartition at hp
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hp
  have hle : (allLeftBins[bp.val]!).length ≤ 512 := (hp bp.val bp.isLt).1.1.1
  fin_cases bp
  · exact b8Get3_b8OfList3 default leftBins0 hle lIdx hl
  · exact b8Get3_b8OfList3 default leftBins1 hle lIdx hl
  · exact b8Get3_b8OfList3 default leftBins2 hle lIdx hl
  · exact b8Get3_b8OfList3 default leftBins3 hle lIdx hl
  · exact b8Get3_b8OfList3 default leftBins4 hle lIdx hl

/-- **Master Bilinear Direct-Bucket Aggregation Theorem**: For EVERY paired
    `(b, r) ∈ aggBuckets.zip allListingRows` with `σ := natListToSig r.sig`,
    `sumBucketBilinear b.sig.length b.bins` equals the EXACT
    `(∑ z : C9aAlt σ, c9aN_alt σ z, ∑ z : C9aAlt σ, c9aN_alt σ z * c9aAltParDemand z s)`! -/
theorem sumBucketBilinear_exact {b : AggBucket} {r : C9a.Bilateral.ListingRow}
    (hbr : (b, r) ∈ aggBuckets.zip C9a.Bilateral.allListingRows) :
    let σ := natListToSig r.sig
    let agg := sumBucketBilinear b.sig.length b.bins
    agg.2.length = 36 ∧
    agg.1 = (∑ z : C9aAlt σ, c9aN_alt σ z) ∧
    (∀ s : Typ, agg.2[idxOfTyp s]! = ∑ z : C9aAlt σ, c9aN_alt σ z * c9aAltParDemand z s) := by
  intro σ agg
  have hps := bucket_partition_ok; unfold checkBucketPartition at hps
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hps
  have hbs := bucket_sigs_ok; unfold checkBucketSigs at hbs
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hbs
  have hlen_zip : aggBuckets.length = C9a.Bilateral.allListingRows.length := hbs.1.1
  have hnd_rows : (C9a.Bilateral.allListingRows.map C9a.Bilateral.ListingRow.sig).Nodup := nodupB_sound hbs.1.2
  have hsig_map : aggBuckets.map AggBucket.sig = C9a.Bilateral.allListingRows.map C9a.Bilateral.ListingRow.sig :=
    map_eq_of_zip_all hlen_zip fun p hp => (hbs.2 p hp).1.1.1.1.1
  have hnd_bkt : (aggBuckets.map AggBucket.sig).Nodup := by rw [hsig_map]; exact hnd_rows
  have hbr_ok := hbs.2 (b, r) hbr
  have hb_mem : b ∈ aggBuckets := (List.of_mem_zip hbr).1
  let pairTerm (bp : Fin 5) (lb : LeftBin) : ℕ × List ℕ :=
    vScale37 (c9aG ^ lb.supKey.length)
      (vCross37 (binMass37 vPowData lb.supKey.length lb.reqKey lb.poly)
        (rightBlockVec vPowData (rightBlock bp).val))
  have hpair_props : ∀ (bp : Fin 5) (lIdx : Fin (allLeftBins[bp.val]!).length),
      let lb := (allLeftBins[bp.val]!).get lIdx
      (pairTerm bp lb).2.length = 36 ∧
      (∀ (hSig : binSig lb = σ),
        (pairTerm bp lb).1 =
          (∑ rIdx : Fin (allRightBins[(rightBlock bp).val]!).length,
           ∑ reqL : (idx : Fin (binT lb).length) → Σ inst : C9aReqInstr ((binT lb).get idx).1,
             Fin (c9aReqParPools _ inst).length → Role,
           ∑ reqR : (idx : Fin (binT' ((allRightBins[(rightBlock bp).val]!).get rIdx)).length) →
             Σ inst : C9aReqInstr ((binT' ((allRightBins[(rightBlock bp).val]!).get rIdx)).get idx).1,
             Fin (c9aReqParPools _ inst).length → Role,
           c9aN_alt σ ⟨bp, lIdx, hSig, rIdx, reqL, reqR⟩) ∧
        (∀ s : Typ, (pairTerm bp lb).2[idxOfTyp s]! =
          ∑ rIdx : Fin (allRightBins[(rightBlock bp).val]!).length,
          ∑ reqL : (idx : Fin (binT lb).length) → Σ inst : C9aReqInstr ((binT lb).get idx).1,
            Fin (c9aReqParPools _ inst).length → Role,
          ∑ reqR : (idx : Fin (binT' ((allRightBins[(rightBlock bp).val]!).get rIdx)).length) →
            Σ inst : C9aReqInstr ((binT' ((allRightBins[(rightBlock bp).val]!).get rIdx)).get idx).1,
            Fin (c9aReqParPools _ inst).length → Role,
          c9aN_alt σ ⟨bp, lIdx, hSig, rIdx, reqL, reqR⟩ *
            c9aAltParDemand (⟨bp, lIdx, hSig, rIdx, reqL, reqR⟩ : C9aAlt σ) s)) := by
    intro bp lIdx
    set lb := (allLeftBins[bp.val]!).get lIdx
    have hlv := leftBin_valid bp (List.get_mem _ lIdx)
    have hlen_lb : lb.reqKey.length ≤ 2 := by
      have h1 : lb.supKey.length + lb.reqKey.length ≤ 2 := hlv.1; omega
    have hbmL := binMass37_exact lb.supKey.length lb.reqKey lb.poly hlen_lb hlv.2.2.1
    have hrvR := rightBlockVec_exact (rightBlock bp)
    have hfactor_outer : ∀ {α : Type} [Fintype α] (c a : ℕ) (f : α → ℕ),
        c * (a * ∑ x : α, f x) = ∑ x : α, c * (a * f x) := by
      intro α _ c a f; rw [Finset.mul_sum, Finset.mul_sum]
    have hfactor_sum : ∀ {α β : Type} [Fintype α] [Fintype β] (c a b : ℕ) (f : α → ℕ) (g : β → ℕ),
        c * ((a * ∑ x : α, f x) * (b * ∑ y : β, g y)) =
          ∑ x : α, ∑ y : β, c * ((a * f x) * (b * g y)) := by
      intro α β _ _ c a b f g
      rw [Finset.mul_sum (a := a), Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum (a := b), Finset.mul_sum, Finset.mul_sum]
    refine ⟨vScale37_len _ (vCross37_len hbmL.1 hrvR.1), fun hSig => ⟨?_, fun s => ?_⟩⟩
    · unfold pairTerm vScale37 vCross37
      dsimp only
      rw [hbmL.2.1, hrvR.2.1, hfactor_outer]
      refine Finset.sum_congr rfl fun rIdx _ => ?_
      dsimp only
      rw [hfactor_sum]
      refine Finset.sum_congr rfl fun reqL _ => Finset.sum_congr rfl fun reqR _ => ?_
      unfold c9aN_alt binT; dsimp only [lb]
    · unfold pairTerm
      rw [vScale37_get _ (vCross37_len hbmL.1 hrvR.1) (idxOfTyp_lt s),
          vCross37_get hbmL.1 hrvR.1 (idxOfTyp_lt s),
          hbmL.2.1, hbmL.2.2 s, hrvR.2.1, hrvR.2.2 s,
          Nat.mul_add, hfactor_outer, hfactor_outer, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun rIdx _ => ?_
      dsimp only
      rw [hfactor_sum, hfactor_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun reqL _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun reqR _ => ?_
      unfold c9aN_alt c9aAltParDemand c9aAltT c9aAltT' binT
      dsimp only [lb]
      ring
  -- 1. Prove `allPairs.Nodup`, hence `b.bins.Nodup`!
  let allPairs := aggBuckets.flatMap AggBucket.bins
  have hall_lt5 : ∀ p ∈ allPairs, p.1 < 5 := by
    intro p hp
    rcases List.mem_flatMap.mp hp with ⟨b', hb', hp'⟩
    rcases mem_zip_of_mem_left hlen_zip hb' with ⟨r', hbr'⟩
    exact ((hbs.2 (b', r') hbr').2 p hp').1.1
  have hfib_part : ∀ bp < 5,
      ((allPairs.filter fun p => p.1 == bp).map Prod.snd).Nodup ∧
      ∀ i < (allLeftBins[bp]!).length, i ∈ (allPairs.filter fun p => p.1 == bp).map Prod.snd := by
    intro bp hbp
    have h1 := hps bp hbp
    exact bitmask_partition_sound h1.1.1.2 h1.1.2
  have hall_nd : allPairs.Nodup := nodup_of_filter_snd_nodup hall_lt5 fun bp hbp => (hfib_part bp hbp).1
  have hb_nd : b.bins.Nodup := nodup_of_mem_flatMap hall_nd hb_mem
  -- 2. Lift `b.bins` via `pmap` into `IdxTy := Σ bp : Fin 5, {i // binSig ... = σ}` and show bijection!
  let IdxTy := Σ bp : Fin 5, {i : Fin (allLeftBins[bp.val]!).length // binSig ((allLeftBins[bp.val]!).get i) = σ}
  let BinPred (p : ℕ × ℕ) : Prop :=
    p.1 < 5 ∧ p.2 < (allLeftBins[p.1]!).length ∧
      binSig ((allLeftBins[p.1]!)[p.2]!) = σ ∧
      ((allLeftBins[p.1]!)[p.2]!).supKey.length = b.sig.length
  have hb_valid : ∀ p ∈ b.bins, BinPred p := by
    intro p hp
    have hpok := hbr_ok.2 p hp
    have htree := getLeftBinFast_eq ⟨p.1, hpok.1.1⟩ p.2 hpok.1.2
    refine ⟨hpok.1.1, hpok.1.2, ?_, ?_⟩
    · have hsig_eq : binSigList ((allLeftBins[p.1]!)[p.2]!) = r.sig := by
        rw [← htree]; exact hpok.2.trans hbr_ok.1.1.1.1.1
      unfold binSig; rw [hsig_eq]
    · have hsig_eq : binSigList ((allLeftBins[p.1]!)[p.2]!) = b.sig := by
        rw [← htree]; exact hpok.2
      have := congrArg List.length hsig_eq
      simpa [binSigList] using this
  let mkIdx : ∀ (p : ℕ × ℕ), BinPred p → IdxTy := fun p h =>
    ⟨⟨p.1, h.1⟩, ⟨⟨p.2, h.2.1⟩, by
      have hget : (allLeftBins[p.1]!).get ⟨p.2, h.2.1⟩ = (allLeftBins[p.1]!)[p.2]! := by
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h.2.1, List.get_eq_getElem]
      rw [hget]; exact h.2.2.1⟩⟩
  let finBins : List IdxTy := b.bins.pmap mkIdx hb_valid
  have hfin_nd : finBins.Nodup := by
    apply List.Nodup.of_map (fun x : IdxTy => (x.1.val, x.2.val.val))
    have hmap : finBins.map (fun x : IdxTy => (x.1.val, x.2.val.val)) = b.bins := by
      apply List.ext_getElem
      · simp [finBins]
      · intro k h1 h2
        have hk_pmap : finBins[k]'(by simpa [finBins] using h2) =
            mkIdx b.bins[k] (hb_valid _ (List.getElem_mem h2)) :=
          List.getElem_pmap mkIdx hb_valid (by simpa [finBins] using h2)
        rw [List.getElem_map, hk_pmap]
    rwa [hmap]
  have hfin_univ : finBins.toFinset = Finset.univ := by
    ext ⟨bp, ⟨lIdx, hSig⟩⟩
    simp only [Finset.mem_univ, iff_true, List.mem_toFinset, finBins, List.mem_pmap]
    have hmem_snd := (hfib_part bp.val bp.isLt).2 lIdx.val lIdx.isLt
    rcases List.mem_map.mp hmem_snd with ⟨⟨bp', l'⟩, hflt, rfl⟩
    rcases List.mem_filter.mp hflt with ⟨hp_in, hbp_eq⟩
    have hbp' : bp' = bp.val := beq_iff_eq.mp hbp_eq
    subst hbp'
    rcases List.mem_flatMap.mp hp_in with ⟨b', hb'_mem, hp_b'⟩
    rcases mem_zip_of_mem_left hlen_zip hb'_mem with ⟨r', hbr'⟩
    have hbr'_ok := hbs.2 (b', r') hbr'
    have hpok' := hbr'_ok.2 (bp.val, lIdx.val) hp_b'
    have htree := getLeftBinFast_eq bp lIdx.val lIdx.isLt
    have hget_eq : (allLeftBins[bp.val]!)[lIdx.val]! = (allLeftBins[bp.val]!).get lIdx := by
      rw [getElem!_pos (allLeftBins[bp.val]!) lIdx.val lIdx.isLt, List.get_eq_getElem]
    have hb'_sig : binSigList ((allLeftBins[bp.val]!).get lIdx) = b'.sig := by
      rw [← hget_eq, ← htree]; exact hpok'.2
    have hsig_eq : b'.sig = b.sig := by
      have hnat_eq : natListToSig b'.sig = natListToSig r.sig := by
        rw [← hb'_sig]; exact hSig
      have hlen' : b'.sig.length ≤ 2 := by rw [hbr'_ok.1.1.1.1.1]; exact hbr'_ok.1.1.1.1.2
      have hb36' : ∀ t ∈ b'.sig, t < 36 := by rw [hbr'_ok.1.1.1.1.1]; exact hbr'_ok.1.1.1.2
      have h1 := congrArg sigToNatList hnat_eq
      rw [sigToNatList_natListToSig hlen' hb36',
          sigToNatList_natListToSig hbr_ok.1.1.1.1.2 hbr_ok.1.1.1.2] at h1
      exact h1.trans hbr_ok.1.1.1.1.1.symm
    have hb_eq : b' = b := by
      have aux : ∀ (l : List AggBucket), (l.map AggBucket.sig).Nodup →
          ∀ x ∈ l, ∀ y ∈ l, x.sig = y.sig → x = y := by
        intro l; induction l with
        | nil => intro _ _ h; cases h
        | cons a as ihl =>
          intro hnd x hx y hy hs
          simp only [List.map_cons, List.nodup_cons] at hnd
          cases hx with
          | head =>
            cases hy with
            | head => rfl
            | tail _ hy' => exact absurd (hs ▸ List.mem_map.mpr ⟨y, hy', rfl⟩) hnd.1
          | tail _ hx' =>
            cases hy with
            | head => exact absurd (hs.symm ▸ List.mem_map.mpr ⟨x, hx', rfl⟩) hnd.1
            | tail _ hy' => exact ihl hnd.2 x hx' y hy' hs
      exact aux _ hnd_bkt b' hb'_mem b hb_mem hsig_eq
    subst hb_eq
    exact ⟨(bp.val, lIdx.val), hp_b', rfl⟩
  -- 3. Relate `sumBucketForBp bp.val b.bins` to the exact sum of `binMass37` over `x ∈ finBins` with `x.1 = bp`!
  have hsum_bp : ∀ (bp : Fin 5) (l : List (ℕ × ℕ)) (hl_ok : ∀ p ∈ l, BinPred p),
      let lv := sumBucketForBp bp.val l
      let pl : List IdxTy := l.pmap mkIdx hl_ok
      lv.2.length = 36 ∧
      (lv.1 = 0 → ∀ s : Typ, lv.2[idxOfTyp s]! = 0) ∧
      lv.1 = (pl.map fun x => if x.1 = bp then
        (binMass37 vPowData ((allLeftBins[x.1.val]!).get x.2.val).supKey.length
          ((allLeftBins[x.1.val]!).get x.2.val).reqKey
          ((allLeftBins[x.1.val]!).get x.2.val).poly).1 else 0).sum ∧
      (∀ s : Typ, lv.2[idxOfTyp s]! = (pl.map fun x => if x.1 = bp then
        (binMass37 vPowData ((allLeftBins[x.1.val]!).get x.2.val).supKey.length
          ((allLeftBins[x.1.val]!).get x.2.val).reqKey
          ((allLeftBins[x.1.val]!).get x.2.val).poly).2[idxOfTyp s]! else 0).sum) := by
    intro bp l
    induction l with
    | nil =>
      intro _
      refine ⟨List.length_replicate, fun _ s => replicate_zero_getElem! (idxOfTyp s) (idxOfTyp_lt s),
        rfl, fun s => replicate_zero_getElem! (idxOfTyp s) (idxOfTyp_lt s)⟩
    | cons p rest ih =>
      intro hl_ok
      rcases p with ⟨bp0, lIdx0⟩
      have hp0 := hl_ok (bp0, lIdx0) List.mem_cons_self
      have hrest := ih fun q hq => hl_ok q (List.mem_cons_of_mem _ hq)
      dsimp only at hrest ⊢
      simp only [sumBucketForBp, List.pmap, List.map_cons, List.sum_cons, mkIdx]
      by_cases hbe : bp0 = bp.val
      · subst hbe
        have hfeq : (⟨bp.val, hp0.1⟩ : Fin 5) = bp := Fin.ext rfl
        simp only [beq_self_eq_true, ↓reduceIte, hfeq]
        have hl0 : lIdx0 < (allLeftBins[bp.val]!).length := hp0.2.1
        have htree := getLeftBinFast_eq bp lIdx0 hl0
        have hget_eq : (allLeftBins[bp.val]!)[lIdx0]! = (allLeftBins[bp.val]!).get ⟨lIdx0, hl0⟩ := by
          simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hl0, Option.getD_some,
            List.get_eq_getElem]
        rw [htree]
        have hlv := leftBin_valid bp (List.get_mem _ ⟨lIdx0, hl0⟩)
        have hlen_l : ((allLeftBins[bp.val]!).get ⟨lIdx0, hl0⟩).reqKey.length ≤ 2 := by
          have h1 : ((allLeftBins[bp.val]!).get ⟨lIdx0, hl0⟩).supKey.length +
              ((allLeftBins[bp.val]!).get ⟨lIdx0, hl0⟩).reqKey.length ≤ 2 := hlv.1
          omega
        have hbm := binMass37_exact
          ((allLeftBins[bp.val]!).get ⟨lIdx0, hl0⟩).supKey.length
          ((allLeftBins[bp.val]!).get ⟨lIdx0, hl0⟩).reqKey
          ((allLeftBins[bp.val]!).get ⟨lIdx0, hl0⟩).poly hlen_l hlv.2.2.1
        rw [← hget_eq] at hbm
        refine ⟨vAdd37_len hbm.1 hrest.1, ?_, ?_, fun s => ?_⟩
        · intro h0 s
          change _ + _ = 0 at h0
          have hz := binMass37_zero_imp
            ((allLeftBins[bp.val]!).get ⟨lIdx0, hl0⟩).supKey.length
            ((allLeftBins[bp.val]!).get ⟨lIdx0, hl0⟩).reqKey
            ((allLeftBins[bp.val]!).get ⟨lIdx0, hl0⟩).poly hlen_l hlv.2.2.1
          rw [← hget_eq] at hz
          rw [vAdd37_get hbm.1 hrest.1 (idxOfTyp_lt s),
              hz (by omega) s, hrest.2.1 (by omega) s]
        · change _ + _ = _; rw [hrest.2.2.1]
          exact congrArg (· + _)
            (congrArg (fun lb : LeftBin => (binMass37 vPowData lb.supKey.length lb.reqKey lb.poly).1) hget_eq)
        · rw [vAdd37_get hbm.1 hrest.1 (idxOfTyp_lt s), hrest.2.2.2 s]
          exact congrArg (· + _)
            (congrArg (fun lb : LeftBin => (binMass37 vPowData lb.supKey.length lb.reqKey lb.poly).2[idxOfTyp s]!) hget_eq)
      · have hbf : (bp0 == bp.val) = false := beq_false_of_ne hbe
        have hfne : (⟨bp0, hp0.1⟩ : Fin 5) ≠ bp := fun h => hbe (congrArg Fin.val h)
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, hfne, Nat.zero_add]
        exact hrest
  -- 4. Combine the 5 `bp` fibers via bilinearity of `vCross37` and `vScale37`!
  have hbp_cross : ∀ bp : Fin 5,
      let lv := sumBucketForBp bp.val b.bins
      let rv := rightBlockVecData (rightBlockNat bp.val)
      let term := if lv.1 == 0 then zero37 else vCross37 lv rv
      term.2.length = 36 ∧
      c9aG ^ b.sig.length * term.1 =
        (finBins.map fun x => if x.1 = bp then (pairTerm x.1 ((allLeftBins[x.1.val]!).get x.2.val)).1 else 0).sum ∧
      (∀ s : Typ, c9aG ^ b.sig.length * term.2[idxOfTyp s]! =
        (finBins.map fun x => if x.1 = bp then (pairTerm x.1 ((allLeftBins[x.1.val]!).get x.2.val)).2[idxOfTyp s]! else 0).sum) := by
    intro bp
    have hsb := hsum_bp bp b.bins hb_valid
    set lv := sumBucketForBp bp.val b.bins
    have hrv_eq : rightBlockVecData (rightBlockNat bp.val) = rightBlockVec vPowData (rightBlock bp).val := by
      rw [rightBlockNat_eq bp, ← rightBlockVecData_eq (rightBlock bp)]
    have hrv_len : (rightBlockVecData (rightBlockNat bp.val)).2.length = 36 := by
      rw [hrv_eq]; exact (rightBlockVec_exact (rightBlock bp)).1
    have hpt_sup : ∀ x ∈ finBins, ((allLeftBins[x.1.val]!).get x.2.val).supKey.length = b.sig.length := by
      intro x hx
      dsimp only [finBins] at hx; rw [List.mem_pmap] at hx
      rcases hx with ⟨p, hp, rfl⟩
      have hvp := hb_valid p hp
      have hget : (allLeftBins[p.1]!).get ⟨p.2, hvp.2.1⟩ = (allLeftBins[p.1]!)[p.2]! := by
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hvp.2.1, List.get_eq_getElem]
      dsimp only [mkIdx]; rw [hget]; exact hvp.2.2.2
    have hvc_1 : c9aG ^ b.sig.length * (vCross37 lv (rightBlockVecData (rightBlockNat bp.val))).1 =
        (finBins.map fun x => if x.1 = bp then (pairTerm x.1 ((allLeftBins[x.1.val]!).get x.2.val)).1 else 0).sum := by
      change c9aG ^ b.sig.length * (lv.1 * (rightBlockVecData (rightBlockNat bp.val)).1) = _
      rw [hsb.2.2.1, hrv_eq]
      have hmul_sum : ∀ (c : ℕ) (l : List ℕ), c * l.sum = (l.map (c * ·)).sum := by
        intro c l; induction l with | nil => simp | cons a as ihl => simp [ihl, Nat.mul_add]
      have hsum_mul : ∀ (c : ℕ) (l : List ℕ), l.sum * c = (l.map (· * c)).sum := by
        intro c l; induction l with | nil => simp | cons a as ihl => simp [ihl, Nat.add_mul]
      rw [hsum_mul, hmul_sum, List.map_map, List.map_map]
      congr 1; apply List.map_congr_left
      intro x hx; dsimp only [Function.comp_apply]
      by_cases hxb : x.1 = bp
      · subst hxb
        simp only [↓reduceIte, pairTerm, vScale37, vCross37]
        rw [hpt_sup x hx]
      · simp [hxb]
    have hvc_2 : ∀ s : Typ, c9aG ^ b.sig.length * (vCross37 lv (rightBlockVecData (rightBlockNat bp.val))).2[idxOfTyp s]! =
        (finBins.map fun x => if x.1 = bp then (pairTerm x.1 ((allLeftBins[x.1.val]!).get x.2.val)).2[idxOfTyp s]! else 0).sum := by
      intro s
      rw [vCross37_get hsb.1 hrv_len (idxOfTyp_lt s), hsb.2.2.1, hsb.2.2.2 s, hrv_eq]
      have hmul_sum : ∀ (c : ℕ) (l : List ℕ), c * l.sum = (l.map (c * ·)).sum := by
        intro c l; induction l with | nil => simp | cons a as ihl => simp [ihl, Nat.mul_add]
      have hsum_mul : ∀ (c : ℕ) (l : List ℕ), l.sum * c = (l.map (· * c)).sum := by
        intro c l; induction l with | nil => simp | cons a as ihl => simp [ihl, Nat.add_mul]
      have hadd_map : ∀ {α : Type} (f g : α → ℕ) (l : List α),
          (l.map f).sum + (l.map g).sum = (l.map fun x => f x + g x).sum := by
        intro _ f g l; induction l with | nil => simp | cons a as ihl => simp only [List.map_cons, List.sum_cons, ← ihl]; omega
      rw [hsum_mul, hsum_mul, List.map_map, List.map_map, hadd_map, hmul_sum, List.map_map]
      congr 1; apply List.map_congr_left
      intro x hx; dsimp only [Function.comp_apply]
      by_cases hxb : x.1 = bp
      · subst hxb
        have hlvx := leftBin_valid x.1 (List.get_mem _ x.2.val)
        have hlen_x : ((allLeftBins[x.1.val]!).get x.2.val).reqKey.length ≤ 2 := by
          have := hlvx.1; omega
        have hbmL := binMass37_exact
          ((allLeftBins[x.1.val]!).get x.2.val).supKey.length
          ((allLeftBins[x.1.val]!).get x.2.val).reqKey
          ((allLeftBins[x.1.val]!).get x.2.val).poly hlen_x hlvx.2.2.1
        have hrvR := rightBlockVec_exact (rightBlock x.1)
        simp only [↓reduceIte, pairTerm]
        rw [vScale37_get _ (vCross37_len hbmL.1 hrvR.1) (idxOfTyp_lt s),
            vCross37_get hbmL.1 hrvR.1 (idxOfTyp_lt s), hpt_sup x hx]
      · simp [hxb]
    by_cases h0 : (lv.1 == 0) = true
    · have hl0 : lv.1 = 0 := beq_iff_eq.mp h0
      simp only [h0, ↓reduceIte]
      refine ⟨List.length_replicate, ?_, fun s => ?_⟩
      · rw [← hvc_1]; simp [zero37, vCross37, hl0]
      · rw [← hvc_2 s, vCross37_get hsb.1 hrv_len (idxOfTyp_lt s), hl0, hsb.2.1 hl0 s]
        unfold zero37; dsimp only
        rw [replicate_zero_getElem! (idxOfTyp s) (idxOfTyp_lt s)]; simp
    · have h0f : (lv.1 == 0) = false := Bool.eq_false_iff.mpr h0
      simp only [h0f, Bool.false_eq_true, ↓reduceIte]
      exact ⟨vCross37_len hsb.1 hrv_len, hvc_1, hvc_2⟩
  -- 5. Unfold `sumBucketBilinear` over `List.range 5 = [0, 1, 2, 3, 4]` and combine the 5 fibers!
  have hstep_fold : ∀ (acc : ℕ × List ℕ) (bp : Fin 5), acc.2.length = 36 →
      let lv := sumBucketForBp bp.val b.bins
      let next := if lv.1 == 0 then acc else vAdd37 acc (vCross37 lv (rightBlockVecData (rightBlockNat bp.val)))
      let term := if lv.1 == 0 then zero37 else vCross37 lv (rightBlockVecData (rightBlockNat bp.val))
      next.2.length = 36 ∧
      next.1 = acc.1 + term.1 ∧
      ∀ s : Typ, next.2[idxOfTyp s]! = acc.2[idxOfTyp s]! + term.2[idxOfTyp s]! := by
    intro acc bp hacc
    have hbc := hbp_cross bp
    by_cases h0 : ((sumBucketForBp bp.val b.bins).1 == 0) = true
    · simp only [h0, ↓reduceIte]
      refine ⟨hacc, by simp [zero37], fun s => ?_⟩
      change acc.2[idxOfTyp s]! = acc.2[idxOfTyp s]! + (List.replicate 36 (0 : ℕ))[idxOfTyp s]!
      rw [replicate_zero_getElem! (idxOfTyp s) (idxOfTyp_lt s), Nat.add_zero]
    · have h0f : ((sumBucketForBp bp.val b.bins).1 == 0) = false := Bool.eq_false_iff.mpr h0
      simp only [h0f, Bool.false_eq_true, ↓reduceIte] at hbc ⊢
      exact ⟨vAdd37_len hacc hbc.1, rfl, fun s => vAdd37_get hacc hbc.1 (idxOfTyp_lt s)⟩
  let acc0 := zero37
  have ha0 : acc0.2.length = 36 := List.length_replicate
  have hs0 := hstep_fold acc0 ⟨0, by omega⟩ ha0
  have hs1 := hstep_fold _ ⟨1, by omega⟩ hs0.1
  have hs2 := hstep_fold _ ⟨2, by omega⟩ hs1.1
  have hs3 := hstep_fold _ ⟨3, by omega⟩ hs2.1
  have hs4 := hstep_fold _ ⟨4, by omega⟩ hs3.1
  have hsum_alt : ∀ F : C9aAlt σ → ℕ,
      (∑ z : C9aAlt σ, F z) =
      ∑ x : IdxTy,
        ∑ rIdx : Fin (allRightBins[(rightBlock x.1).val]!).length,
          ∑ reqL : (idx : Fin (binT ((allLeftBins[x.1.val]!).get x.2.val)).length) →
            Σ inst : C9aReqInstr ((binT ((allLeftBins[x.1.val]!).get x.2.val)).get idx).1,
            Fin (c9aReqParPools _ inst).length → Role,
          ∑ reqR : (idx : Fin (binT' ((allRightBins[(rightBlock x.1).val]!).get rIdx)).length) →
            Σ inst : C9aReqInstr ((binT' ((allRightBins[(rightBlock x.1).val]!).get rIdx)).get idx).1,
            Fin (c9aReqParPools _ inst).length → Role,
          F ⟨x.1, x.2.val, x.2.property, rIdx, reqL, reqR⟩ := by
    intro F
    rw [← Equiv.sum_comp (c9aAltEquiv σ).symm]
    dsimp only [IdxTy]
    simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
    rfl
  have hsplit5 : ∀ (f : IdxTy → ℕ),
      (finBins.map fun x => if x.1 = ⟨0, by omega⟩ then f x else 0).sum +
      (finBins.map fun x => if x.1 = ⟨1, by omega⟩ then f x else 0).sum +
      (finBins.map fun x => if x.1 = ⟨2, by omega⟩ then f x else 0).sum +
      (finBins.map fun x => if x.1 = ⟨3, by omega⟩ then f x else 0).sum +
      (finBins.map fun x => if x.1 = ⟨4, by omega⟩ then f x else 0).sum =
      (finBins.map f).sum := by
    intro f
    have hadd_map : ∀ (g h : IdxTy → ℕ) (l : List IdxTy),
        (l.map g).sum + (l.map h).sum = (l.map fun x => g x + h x).sum := by
      intro g h l; induction l with | nil => simp | cons a as ihl => simp only [List.map_cons, List.sum_cons, ← ihl]; omega
    rw [hadd_map, hadd_map, hadd_map, hadd_map]
    congr 1; apply List.map_congr_left
    intro x _
    have hx := x.1.isLt
    match h1 : x.1 with
    | ⟨0, _⟩ => simp
    | ⟨1, _⟩ => simp
    | ⟨2, _⟩ => simp
    | ⟨3, _⟩ => simp
    | ⟨4, _⟩ => simp
  have hrange5 : List.range 5 = [0, 1, 2, 3, 4] := rfl
  have hagg_def : agg = vScale37 (c9aG ^ b.sig.length)
      ([0, 1, 2, 3, 4].foldl (fun a bp =>
        let lv := sumBucketForBp bp b.bins
        if lv.1 == 0 then a
        else vAdd37 a (vCross37 lv (rightBlockVecData (rightBlockNat bp)))) zero37) := by
    dsimp only [agg]; unfold sumBucketBilinear; rw [hrange5]
  rw [hagg_def]
  simp only [List.foldl_cons, List.foldl_nil]
  refine ⟨vScale37_len _ hs4.1, ?_, fun s => ?_⟩
  · change c9aG ^ b.sig.length * _ = _
    rw [hs4.2.1, hs3.2.1, hs2.2.1, hs1.2.1, hs0.2.1]
    change c9aG ^ b.sig.length * (0 + _ + _ + _ + _ + _) = _
    simp only [Nat.zero_add, Nat.mul_add,
      (hbp_cross ⟨0, by omega⟩).2.1, (hbp_cross ⟨1, by omega⟩).2.1,
      (hbp_cross ⟨2, by omega⟩).2.1, (hbp_cross ⟨3, by omega⟩).2.1,
      (hbp_cross ⟨4, by omega⟩).2.1]
    rw [hsplit5, ← List.sum_toFinset _ hfin_nd, hfin_univ, hsum_alt]
    refine Finset.sum_congr rfl fun x _ => ((hpair_props x.1 x.2.val).2 x.2.property).1
  · rw [vScale37_get _ hs4.1 (idxOfTyp_lt s),
        hs4.2.2 s, hs3.2.2 s, hs2.2.2 s, hs1.2.2 s, hs0.2.2 s]
    have hz0 : acc0.2[idxOfTyp s]! = 0 := replicate_zero_getElem! (idxOfTyp s) (idxOfTyp_lt s)
    rw [hz0]
    simp only [Nat.zero_add, Nat.mul_add,
      (hbp_cross ⟨0, by omega⟩).2.2 s, (hbp_cross ⟨1, by omega⟩).2.2 s,
      (hbp_cross ⟨2, by omega⟩).2.2 s, (hbp_cross ⟨3, by omega⟩).2.2 s,
      (hbp_cross ⟨4, by omega⟩).2.2 s]
    rw [hsplit5, ← List.sum_toFinset _ hfin_nd, hfin_univ, hsum_alt]
    refine Finset.sum_congr rfl fun x _ => ((hpair_props x.1 x.2.val).2 x.2.property).2 s

/-! ## 7. Active Signatures, `hV_pos`, `hZ_eq`, `hB_eq`, `hBalance`, and `hGain` -/

def c9aActiveSigs : Finset Sig18 :=
  (C9a.Bilateral.allListingRows.map fun r => natListToSig r.sig).toFinset

def c9aC_sig (σ : Sig18) : ℕ :=
  if σ ∈ c9aActiveSigs then C9a.Bilateral.rowC (sigToNatList σ) else 0

def c9aB (s : Typ) : ℕ := C9a.Bilateral.certDemandArr[idxOfTyp s]!

lemma c9aActiveSigs_nonempty : c9aActiveSigs.Nonempty := by
  have hlen := C9a.Bilateral.all_295_rows_indexed.1
  cases h : C9a.Bilateral.allListingRows with
  | nil => rw [h] at hlen; simp at hlen
  | cons r rs =>
    exact ⟨natListToSig r.sig, by unfold c9aActiveSigs; rw [h]; simp⟩

lemma listingRow_props {r : C9a.Bilateral.ListingRow} (hr : r ∈ C9a.Bilateral.allListingRows) :
    r.sig.length ≤ 2 ∧ (∀ t ∈ r.sig, t < 36) ∧ 0 < r.valV ∧ 0 < C9a.Bilateral.rowC r.sig ∧
    (∑ z : C9aAlt (natListToSig r.sig), c9aN_alt (natListToSig r.sig) z) = r.valV ∧
    (∀ s : Typ, (∑ z : C9aAlt (natListToSig r.sig),
        c9aN_alt (natListToSig r.sig) z * c9aAltParDemand z s) = r.needs[idxOfTyp s]!) := by
  have hbs := bucket_sigs_ok; unfold checkBucketSigs at hbs
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hbs
  have hok := all_295_agg_ok
  simp only [List.all_eq_true, beq_iff_eq] at hok
  rcases mem_zip_of_mem_right hbs.1.1 hr with ⟨b, hbr⟩
  have hbr_ok := hbs.2 (b, r) hbr
  have hagg_eq := hok (b, r) hbr
  have hagg := sumBucketBilinear_exact hbr
  rw [hagg_eq] at hagg
  exact ⟨hbr_ok.1.1.1.1.2, hbr_ok.1.1.1.2, hbr_ok.1.1.2, hbr_ok.1.2,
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
  have hlen : C9a.Bilateral.certDemandArr.size = 36 := certDemandArr_size_eq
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

/-- Connect `C9a.Bilateral.evalRows` to exact list sums over `allListingRows`! -/
private lemma evalRowsAcc_to_sums :
    ∀ (rows : List C9a.Bilateral.ListingRow) (ok : Bool) (z : ℕ) (b rq : List ℕ),
      (∀ r ∈ rows, r.needs.length = 36 ∧ r.sig.length ≤ 2 ∧ ∀ t ∈ r.sig, t < 36) →
      b.length = 36 → rq.length = 36 →
      let res := C9a.Bilateral.evalRowsAcc rows ok z b rq
      res.2.1 = z + (rows.map fun r => C9a.Bilateral.rowC r.sig * r.valV).sum ∧
      res.2.2.1.length = 36 ∧ res.2.2.2.length = 36 ∧
      (∀ t < 36, res.2.2.1[t]! = b[t]! + (rows.map fun r => C9a.Bilateral.rowC r.sig * r.valV * r.sig.count t).sum) ∧
      (∀ t < 36, res.2.2.2[t]! = rq[t]! + (rows.map fun r => C9a.Bilateral.rowC r.sig * r.needs[t]!).sum) := by
  intro rows
  induction rows with
  | nil => intro ok z b rq _ hb hrq; refine ⟨by simp [C9a.Bilateral.evalRowsAcc], hb, hrq, fun _ _ => by simp [C9a.Bilateral.evalRowsAcc], fun _ _ => by simp [C9a.Bilateral.evalRowsAcc]⟩
  | cons r rs ih =>
    intro ok z b rq hall hb hrq
    have hr := hall r List.mem_cons_self
    have hrs := fun q hq => hall q (List.mem_cons_of_mem _ hq)
    unfold C9a.Bilateral.evalRowsAcc
    dsimp only
    have hb'_len : (C9a.Bilateral.addSupply r.sig (C9a.Bilateral.rowC r.sig * r.valV) b).length = 36 := by
      unfold C9a.Bilateral.addSupply; split <;> simp [addAtIdx_len', hb]
    have hrq'_len : (C9a.Bilateral.vecAddScaled (C9a.Bilateral.rowC r.sig) rq r.needs).length = 36 := by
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
    simp only [Bool.and_eq_true] at hok; exact nodupB_sound hok.1.2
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
    ∀ r ∈ C9a.Bilateral.allListingRows, r.needs.length = 36 ∧ r.sig.length ≤ 2 ∧ ∀ t ∈ r.sig, t < 36 := by
  intro r hr
  have hp := listingRow_props hr
  exact ⟨beq_iff_eq.mp (List.all_eq_true.mp listingRows_needs_len_ok r hr), hp.1, hp.2.1⟩

private lemma evalRows_eq_acc (rows : List C9a.Bilateral.ListingRow) :
    C9a.Bilateral.evalRows rows =
      C9a.Bilateral.evalRowsAcc rows true 0 C9a.Bilateral.zeros36 C9a.Bilateral.zeros36 := rfl

private lemma evalRows_proj {rows : List C9a.Bilateral.ListingRow} {z : ℕ} {b rq : List ℕ}
    (heq : C9a.Bilateral.evalRows rows = (true, z, b, rq))
    (hlen : ∀ r ∈ rows, r.needs.length = 36 ∧ r.sig.length ≤ 2 ∧ ∀ t ∈ r.sig, t < 36) :
    z = (rows.map fun r => C9a.Bilateral.rowC r.sig * r.valV).sum ∧
    (∀ t < 36, b[t]! = (rows.map fun r => C9a.Bilateral.rowC r.sig * r.valV * r.sig.count t).sum) ∧
    (∀ t < 36, rq[t]! = (rows.map fun r => C9a.Bilateral.rowC r.sig * r.needs[t]!).sum) := by
  have hsum := evalRowsAcc_to_sums rows true 0 C9a.Bilateral.zeros36 C9a.Bilateral.zeros36 hlen rfl rfl
  rw [evalRows_eq_acc] at heq
  have h1 : (C9a.Bilateral.evalRowsAcc rows true 0 C9a.Bilateral.zeros36 C9a.Bilateral.zeros36).2.1 = z := by rw [heq]
  have h2 : (C9a.Bilateral.evalRowsAcc rows true 0 C9a.Bilateral.zeros36 C9a.Bilateral.zeros36).2.2.1 = b := by rw [heq]
  have h3 : (C9a.Bilateral.evalRowsAcc rows true 0 C9a.Bilateral.zeros36 C9a.Bilateral.zeros36).2.2.2 = rq := by rw [heq]
  refine ⟨by rw [← h1, hsum.1, Nat.zero_add], fun t ht => ?_, fun t ht => ?_⟩
  · rw [← h2, hsum.2.2.2.1 t ht, show C9a.Bilateral.zeros36[t]! = 0 from replicate_zero_getElem! t ht, Nat.zero_add]
  · rw [← h3, hsum.2.2.2.2 t ht, show C9a.Bilateral.zeros36[t]! = 0 from replicate_zero_getElem! t ht, Nat.zero_add]

/-- **Exact Partition Sum `Z` (`BilateralSystem.hZ_eq`)**! -/
theorem c9a_hZ_eq :
    C9a.Bilateral.certTotal =
      ∑ σ ∈ c9aActiveSigs, c9aC_sig σ * ∑ z : C9aAlt σ, c9aN_alt σ z := by
  have hproj := evalRows_proj C9a.Bilateral.exact_295_bilateral_equilibrium listingRows_needs_len
  rw [hproj.1, sum_activeSigs_eq_list_sum]
  exact congrArg List.sum (List.map_congr_left fun r hr => by
    have hp := listingRow_props hr
    have hmem : natListToSig r.sig ∈ c9aActiveSigs := (activeSigs_mem_iff _).mpr ⟨r, hr, rfl⟩
    unfold c9aC_sig
    simp only [hmem, ↓reduceIte, sigToNatList_natListToSig hp.1 hp.2.1, hp.2.2.2.2.1])

/-- **Exact 36-Type Supply `B s` (`BilateralSystem.hB_eq`)**! -/
theorem c9a_hB_eq (s : Typ) :
    c9aB s = ∑ σ ∈ c9aActiveSigs, c9aC_sig σ * (∑ z : C9aAlt σ, c9aN_alt σ z) * sigMult σ s := by
  have hproj := evalRows_proj C9a.Bilateral.exact_295_bilateral_equilibrium listingRows_needs_len
  have hd := C9a.Bilateral.demand_and_pools_consistent
  unfold C9a.Bilateral.checkDemandAndPools at hd
  simp only [Bool.and_eq_true, beq_iff_eq] at hd
  have hBs : c9aB s = C9a.Bilateral.certDemand[idxOfTyp s]! := by
    rw [← hd.1.1.1.1]; unfold c9aB
    have hlen : C9a.Bilateral.certDemandArr.size = 36 := certDemandArr_size_eq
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

/-- **Exact 36-Type Bilateral Equilibrium (`CertifiedBilateralSystem.hBalance`)**! -/
theorem c9a_hBalance (s : Typ) :
    c9aB s = ∑ σ ∈ c9aActiveSigs, c9aC_sig σ * ∑ z : C9aAlt σ, c9aN_alt σ z * c9aAltParDemand z s := by
  have hproj := evalRows_proj C9a.Bilateral.exact_295_bilateral_equilibrium listingRows_needs_len
  have hd := C9a.Bilateral.demand_and_pools_consistent
  unfold C9a.Bilateral.checkDemandAndPools at hd
  simp only [Bool.and_eq_true, beq_iff_eq] at hd
  have hBs : c9aB s = C9a.Bilateral.certDemand[idxOfTyp s]! := by
    rw [← hd.1.1.1.1]; unfold c9aB
    have hlen : C9a.Bilateral.certDemandArr.size = 36 := certDemandArr_size_eq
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
  have hg := C9a.Bilateral.all_295_gain_floors_verified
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
  -- From `10^23 < minGainFloor ≤ ((num - den) * 10^35) / den` and `0 < den < num`, get `1 + 10⁻¹² ≤ num / den`!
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
  have hfactor : ∀ t : ℕ, t < 36 →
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
    have ht : t < 36 := hp.2.1 t (by rw [hsig]; exact List.mem_cons_self)
    have hr' := hratio _ _ hrg.1.1.1 hrg.1.1.2 hrg.2
    simp only [natListToSig, sigToList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, hfactor t ht]
    refine le_trans hr' (le_of_eq ?_)
    push_cast; ring
  | [t1, t2] =>
    simp only [hsig] at hrg
    have ht1 : t1 < 36 := hp.2.1 t1 (by rw [hsig]; exact List.mem_cons_self)
    have ht2 : t2 < 36 := hp.2.1 t2 (by rw [hsig]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    have hr' := hratio _ _ hrg.1.1.1 hrg.1.1.2 hrg.2
    simp only [natListToSig, sigToList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, hfactor t1 ht1, hfactor t2 ht2]
    refine le_trans hr' (le_of_eq ?_)
    push_cast; ring
  | _ :: _ :: _ :: _ =>
    have := hp.1; rw [hsig] at this; simp at this

end C9aShannon.Agg
