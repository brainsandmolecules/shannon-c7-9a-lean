module

public import C9a.FactorsProof
public import C9a.Side9Data
public import C9a.FastLookup

@[expose] public section

namespace C9aShannon.Side9

open C9aShannon C9aShannon.Factors C9aShannon.Side9Data C9aShannon.FastLookup

/-!
# Pillar 3: Compressed `side[9]` Suffix DAG Verification (`C9a/Side9Proof.lean`)

Verifies the 2,067-node / 4,363-edge compressed suffix DAG of `side[9]` (`9,786` rows,
`47,877,905` naive pairs) via literal `T8` radix trees + `allSetBits` pruned bitmask iteration
over all 39,033 cross-separation pairs and depth-9 structural induction, producing:
- `side9Code : CodedBlock seedEven seedOdd 9` (`IsPartialCode`),
- `side9Code_hist_P : side9Code.hist.roleP = side9PolyP`,
- `side9Code_hist_Q : side9Code.hist.roleQ = side9PolyQ`!
-/

/-- Fast direct-primitive factor separation backed by `factorSepMaskT`. -/
def edgeFactorSep (f1 f2 : ℕ) : Bool :=
  if Nat.beq f1 wildFactor || Nat.beq f2 wildFactor then false
  else Nat.blt f1 82 && Nat.blt f2 82 && fastBit (factorSepMaskT.get f1) f2

/-- Symmetric `T8` bitmask lookup in `side9SepMaskT` (canonicalized via `min`/`max`). -/
def sepMaskBit (u v : ℕ) : Bool :=
  let a := min u v
  let b := max u v
  Nat.blt b numNodes && fastBit (side9SepMaskT.get a) b

lemma sepMaskBit_symm (u v : ℕ) : sepMaskBit u v = sepMaskBit v u := by
  simp only [sepMaskBit, Nat.min_comm, Nat.max_comm]

/-- Check structural validity of node `u`. -/
def checkNodeStruct (u : ℕ) : Bool :=
  let d := nodeDepthT.get u
  let es := nodeEdgesT.get u
  if Nat.beq d 0 then es.isEmpty
  else
    !es.isEmpty &&
    es.all fun (f, c) =>
      Nat.ble f wildFactor && Nat.blt c numNodes && Nat.beq (nodeDepthT.get c) (d - 1)

def checkAllStruct : Bool :=
  (List.range numNodes).all checkNodeStruct &&
  Nat.beq (nodeDepthT.get rootNode) 9 &&
  Nat.blt rootNode numNodes

/-- Check every edge pair `(f1, c1) ∈ u`, `(f2, c2) ∈ v` separates by factor or child bitmask. -/
def checkPairEdges (u v : ℕ) : Bool :=
  let du := nodeDepthT.get u
  Nat.blt u numNodes && Nat.blt v numNodes &&
  decide (u ≠ v) && Nat.beq du (nodeDepthT.get v) && Nat.blt 0 du &&
  (nodeEdgesT.get u).all fun (f1, c1) =>
    (nodeEdgesT.get v).all fun (f2, c2) =>
      edgeFactorSep f1 f2 || sepMaskBit c1 c2

/-- Pruned divide-and-conquer verification of every set bit `v ≥ u` in `side9SepMaskT[u]` for `u ∈ [lo, hi)`. -/
def checkSepMaskRows (lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all fun off =>
    let u := lo + off
    allSetBits 12 (side9SepMaskT.get u) 0 fun v =>
      if Nat.ble u v then checkPairEdges u v else true

/-- Check self-separation of every node's outgoing edges. -/
def checkEdgeListSelfSep : List (ℕ × ℕ) → Bool
  | [] => true
  | (f1, c1) :: rest =>
    rest.all (fun (f2, c2) => edgeFactorSep f1 f2 || sepMaskBit c1 c2) &&
    checkEdgeListSelfSep rest

def checkAllSelfSep : Bool :=
  (List.range numNodes).all fun u => checkEdgeListSelfSep (nodeEdgesT.get u)

/-- Exact bottom-up `Hist4Poly` verification for all 2,067 DAG nodes in `dag9HistT`. -/
def factorOrWildHist4 (f : ℕ) : Hist4Poly :=
  if Nat.beq f wildFactor then ⟨[], [], [], [(0, 1)]⟩
  else factorHist4T.get f

def checkDag9HistSlice (lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all fun off =>
    let u := lo + off
    let expected :=
      if Nat.beq (nodeDepthT.get u) 0 then ⟨[], [(0, 1)], [], []⟩
      else (nodeEdgesT.get u).foldr (fun (f, c) cur =>
        ((factorOrWildHist4 f).conv (dag9HistT.get c)).add cur) ⟨[], [], [], []⟩
    dag9HistT.get u == expected

/-- Check `factorSepMaskT` and `factorHist4T` match `FactorsData` on all 82 factors. -/
def checkFactorTablesMatch : Bool :=
  (List.range 82).all fun f =>
    Nat.beq (factorSepMaskT.get f) (FactorsData.factorSepMask[f]!) &&
    (factorHist4T.get f == hist4OfCounts (FactorsData.factorHist4[f]!))

private theorem factor_tables_ok : checkFactorTablesMatch = true := by decide +kernel
private theorem factorSep_symm_all :
    ∀ a b : Fin 82, factorSepBool a.val b.val = factorSepBool b.val a.val := by decide +kernel
private theorem struct_ok : checkAllStruct = true := by decide +kernel
private theorem self_sep_ok : checkAllSelfSep = true := by decide +kernel
private theorem sep_rows_0_ok : checkSepMaskRows 0 517 = true := by decide +kernel
private theorem sep_rows_1_ok : checkSepMaskRows 517 1034 = true := by decide +kernel
private theorem sep_rows_2_ok : checkSepMaskRows 1034 1551 = true := by decide +kernel
private theorem sep_rows_3_ok : checkSepMaskRows 1551 2067 = true := by decide +kernel
private theorem dag9_hist_0_ok : checkDag9HistSlice 0 1034 = true := by decide +kernel
private theorem dag9_hist_1_ok : checkDag9HistSlice 1034 2067 = true := by decide +kernel
private theorem dag9_root_poly_ok :
    let h := dag9HistT.get rootNode
    (h.roleP == side9PolyP) && (h.roleQ == side9PolyQ) = true := by decide +kernel

/-! ## Soundness Bridge: `side9_dag_blocks` & `side9Code` -/

private lemma factorSepMaskT_eq {f : ℕ} (hf : f < 82) :
    factorSepMaskT.get f = FactorsData.factorSepMask[f]! := by
  have h := List.all_eq_true.mp factor_tables_ok f (List.mem_range.mpr hf)
  simp only [Bool.and_eq_true] at h
  exact Nat.eq_of_beq_eq_true h.1

private lemma factorHist4T_eq {f : ℕ} (hf : f < 82) :
    factorHist4T.get f = hist4OfCounts (FactorsData.factorHist4[f]!) := by
  have h := List.all_eq_true.mp factor_tables_ok f (List.mem_range.mpr hf)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

private lemma edgeFactorSep_eq_bool (f1 f2 : ℕ) :
    edgeFactorSep f1 f2 =
      (if f1 == wildFactor || f2 == wildFactor then false else factorSepBool f1 f2) := by
  unfold edgeFactorSep factorSepBool
  have hb1 : Nat.beq f1 wildFactor = (f1 == wildFactor) := rfl
  have hb2 : Nat.beq f2 wildFactor = (f2 == wildFactor) := rfl
  rw [hb1, hb2]
  split_ifs
  · rfl
  · by_cases h1 : f1 < 82
    · by_cases h2 : f2 < 82
      · have hblt1 : Nat.blt f1 82 = true := Nat.blt_eq.mpr h1
        have hblt2 : Nat.blt f2 82 = true := Nat.blt_eq.mpr h2
        simp only [hblt1, hblt2, h1, h2, decide_true, Bool.true_and, factorSepMaskT_eq h1]
        rfl
      · have hblt2 : Nat.blt f2 82 = false := by
          cases h : Nat.blt f2 82; rfl; exact absurd (Nat.blt_eq.mp h) h2
        simp [h1, h2, hblt2]
    · have hblt1 : Nat.blt f1 82 = false := by
        cases h : Nat.blt f1 82; rfl; exact absurd (Nat.blt_eq.mp h) h1
      simp [h1, hblt1]

private lemma edgeFactorSep_symm (f1 f2 : ℕ) : edgeFactorSep f1 f2 = edgeFactorSep f2 f1 := by
  rw [edgeFactorSep_eq_bool, edgeFactorSep_eq_bool]
  by_cases h1 : f1 = wildFactor
  · subst h1; simp
  · by_cases h2 : f2 = wildFactor
    · subst h2; simp
    · have hb1 : (f1 == wildFactor) = false := beq_false_of_ne h1
      have hb2 : (f2 == wildFactor) = false := beq_false_of_ne h2
      simp only [hb1, hb2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      by_cases hf1 : f1 < 82 <;> by_cases hf2 : f2 < 82
      · exact factorSep_symm_all ⟨f1, hf1⟩ ⟨f2, hf2⟩
      · simp [factorSepBool, hf1, hf2]
      · simp [factorSepBool, hf1, hf2]
      · simp [factorSepBool, hf1, hf2]

private lemma checkPairEdges_symm {u v : ℕ} (h : checkPairEdges u v = true) :
    checkPairEdges v u = true := by
  unfold checkPairEdges at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨hu, hv⟩, hne⟩, hdeq⟩, hdpos⟩, hedges⟩
  have hdeq' : nodeDepthT.get u = nodeDepthT.get v := Nat.eq_of_beq_eq_true hdeq
  refine ⟨⟨⟨⟨⟨hv, hu⟩, hne.symm⟩, by rw [hdeq']; exact Nat.beq_refl _⟩, by rwa [← hdeq']⟩, ?_⟩
  intro e2 he2 e1 he1
  rcases hedges e1 he1 e2 he2 with hf | hc
  · left; rwa [edgeFactorSep_symm]
  · right; rwa [sepMaskBit_symm]

private lemma checkPairEdges_of_sepMaskBit {u v : ℕ} (h : sepMaskBit u v = true) :
    checkPairEdges u v = true := by
  let a := min u v
  let b := max u v
  unfold sepMaskBit at h
  simp only [Bool.and_eq_true] at h
  have hb : b < numNodes := Nat.blt_eq.mp h.1
  have hab : a ≤ b := le_trans (Nat.min_le_left u v) (Nat.le_max_left u v)
  have ha : a < numNodes := lt_of_le_of_lt hab hb
  have hb12 : b < 2 ^ 12 := by unfold numNodes at hb; omega
  have hbit : (side9SepMaskT.get a).testBit b = true := by
    rw [← fastBit_eq_testBit]; exact h.2
  have hrow : ∀ (lo hi : ℕ), lo ≤ a → a < hi → checkSepMaskRows lo hi = true →
      checkPairEdges a b = true := by
    intro lo hi hlo hhi hr
    have hall := List.all_eq_true.mp hr (a - lo) (List.mem_range.mpr (by omega))
    dsimp only at hall
    rw [show lo + (a - lo) = a by omega] at hall
    have hres := allSetBits_sound 12 (side9SepMaskT.get a) 0
      (fun w => if Nat.ble a w then checkPairEdges a w else true) hall b hb12 hbit
    have hble : Nat.ble a b = true := Nat.ble_eq.mpr hab
    simpa [hble] using hres
  have hfast : checkPairEdges a b = true := by
    unfold numNodes at ha
    by_cases h1' : a < 517
    · exact hrow 0 517 (by omega) h1' sep_rows_0_ok
    · by_cases h2' : a < 1034
      · exact hrow 517 1034 (by omega) h2' sep_rows_1_ok
      · by_cases h3' : a < 1551
        · exact hrow 1034 1551 (by omega) h3' sep_rows_2_ok
        · exact hrow 1551 2067 (by omega) ha sep_rows_3_ok
  by_cases huv : u ≤ v
  · have hae : a = u := Nat.min_eq_left huv
    have hbe : b = v := Nat.max_eq_right huv
    rwa [hae, hbe] at hfast
  · have hae : a = v := Nat.min_eq_right (by omega)
    have hbe : b = u := Nat.max_eq_left (by omega)
    rw [hae, hbe] at hfast
    exact checkPairEdges_symm hfast

private lemma dag9HistT_spec {u : ℕ} (hu : u < numNodes) :
    dag9HistT.get u =
      if Nat.beq (nodeDepthT.get u) 0 then ⟨[], [(0, 1)], [], []⟩
      else (nodeEdgesT.get u).foldr (fun (f, c) cur =>
        ((factorOrWildHist4 f).conv (dag9HistT.get c)).add cur) ⟨[], [], [], []⟩ := by
  have hslice : ∀ lo hi, lo ≤ u → u < hi → checkDag9HistSlice lo hi = true →
      dag9HistT.get u =
        if Nat.beq (nodeDepthT.get u) 0 then ⟨[], [(0, 1)], [], []⟩
        else (nodeEdgesT.get u).foldr (fun (f, c) cur =>
          ((factorOrWildHist4 f).conv (dag9HistT.get c)).add cur) ⟨[], [], [], []⟩ := by
    intro lo hi hlo hhi hs
    have h := List.all_eq_true.mp hs (u - lo) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [show lo + (u - lo) = u by omega] at h
    exact beq_iff_eq.mp h
  unfold numNodes at hu
  by_cases h1 : u < 1034
  · exact hslice 0 1034 (by omega) h1 dag9_hist_0_ok
  · exact hslice 1034 2067 (by omega) hu dag9_hist_1_ok

/-- Width-1 `CodedBlock` for a factor index `f ≤ wildFactor`: factor `0..81` or wildcard `82`. -/
noncomputable def factorOrWildBlock (f : ℕ) (_hf : f ≤ wildFactor) : CodedBlock seedEven seedOdd 1 :=
  if h : f < 82 then factorBlock ⟨f, h⟩
  else CodedBlock.wild seedEven seedOdd seedEven_nonempty seedOdd_nonempty (w := 1) (by omega)

lemma factorOrWildBlock_hist (f : ℕ) (hf : f ≤ wildFactor) :
    (factorOrWildBlock f hf).hist = factorOrWildHist4 f := by
  unfold factorOrWildBlock factorOrWildHist4
  by_cases h : f < 82
  · have hne : Nat.beq f wildFactor = false := by
      cases hb : Nat.beq f wildFactor; rfl
      have heq := Nat.eq_of_beq_eq_true hb; unfold wildFactor at heq; omega
    simp only [h, ↓reduceDIte, hne, Bool.false_eq_true, ↓reduceIte]
    rw [factorBlock_hist_eq ⟨f, h⟩, factorHist4T_eq h]
  · have heq : f = wildFactor := by unfold wildFactor at hf ⊢; omega
    subst heq
    have hbe : Nat.beq wildFactor wildFactor = true := Nat.beq_refl _
    simp only [h, ↓reduceDIte, hbe, ↓reduceIte, CodedBlock.wild]

lemma factorOrWildBlock_sep {f1 f2 : ℕ} (hf1 : f1 ≤ wildFactor) (hf2 : f2 ≤ wildFactor)
    (h : edgeFactorSep f1 f2 = true) :
    BlockSep seedEven seedOdd (factorOrWildBlock f1 hf1) (factorOrWildBlock f2 hf2) := by
  rw [edgeFactorSep_eq_bool] at h
  by_cases hw : (f1 == wildFactor || f2 == wildFactor) = true
  · simp [hw] at h
  · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hw
    have h1 : f1 < 82 := by unfold wildFactor at hf1 hw; omega
    have h2 : f2 < 82 := by unfold wildFactor at hf2 hw; omega
    simp only [factorOrWildBlock, h1, h2, ↓reduceDIte]
    exact factorBlock_sep h

/-- Cast a `CodedBlock` along a width equality `w1 = w2` (preserves words, `hist`, `BlockSep`). -/
def castBlock {w1 w2 : ℕ} (h : w1 = w2) (A : CodedBlock seedEven seedOdd w1) :
    CodedBlock seedEven seedOdd w2 := h ▸ A

lemma castBlock_hist {w1 w2 : ℕ} (h : w1 = w2) (A : CodedBlock seedEven seedOdd w1) :
    (castBlock h A).hist = A.hist := by subst h; rfl

lemma castBlock_sep {w1 w2 : ℕ} (h : w1 = w2) {A B : CodedBlock seedEven seedOdd w1}
    (hs : BlockSep seedEven seedOdd A B) :
    BlockSep seedEven seedOdd (castBlock h A) (castBlock h B) := by subst h; exact hs

/-- Simultaneous depth-induction construction of `CodedBlock` for EVERY `side[9]` DAG node
    together with exact `Hist4Poly` equality (`dag9HistT`) and `sepMaskBit` separation soundness! -/
theorem side9_dag_blocks :
    ∀ d : ℕ,
      ∃ blk : (u : ℕ) → u < numNodes → nodeDepthT.get u = d → CodedBlock seedEven seedOdd d,
        (∀ u hu hd, (blk u hu hd).hist = dag9HistT.get u) ∧
        (∀ u v hu hv hdu hdv, sepMaskBit u v = true →
          BlockSep seedEven seedOdd (blk u hu hdu) (blk v hv hdv)) := by
  intro d
  induction d with
  | zero =>
    refine ⟨fun _ _ _ => CodedBlock.unit0 seedEven seedOdd, ?_, ?_⟩
    · intro u hu hd
      rw [dag9HistT_spec hu, hd]; rfl
    · intro u v _ _ hdu _ hsep
      have hchk := checkPairEdges_of_sepMaskBit hsep
      unfold checkPairEdges at hchk
      simp only [Bool.and_eq_true] at hchk
      have hpos : 0 < nodeDepthT.get u := Nat.blt_eq.mp hchk.1.2
      omega
  | succ d ih =>
    rcases ih with ⟨prevBlk, hprevHist, hprevSep⟩
    have hstruct : ∀ u < numNodes, nodeDepthT.get u = d + 1 →
        ∀ e ∈ nodeEdgesT.get u, e.1 ≤ wildFactor ∧ e.2 < numNodes ∧ nodeDepthT.get e.2 = d := by
      intro u hu hd e he
      have hall := struct_ok
      unfold checkAllStruct at hall
      simp only [Bool.and_eq_true] at hall
      have hnu := List.all_eq_true.mp hall.1.1 u (List.mem_range.mpr hu)
      unfold checkNodeStruct at hnu
      have hne0 : Nat.beq (d + 1) 0 = false := rfl
      simp only [hd, hne0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at hnu
      have hne := hnu.2 e he
      exact ⟨Nat.ble_eq.mp hne.1.1, Nat.blt_eq.mp hne.1.2, by
        have := Nat.eq_of_beq_eq_true hne.2; omega⟩
    have hself : ∀ u < numNodes, checkEdgeListSelfSep (nodeEdgesT.get u) = true := by
      intro u hu
      exact List.all_eq_true.mp self_sep_ok u (List.mem_range.mpr hu)
    let mkEdgeBlock (e : ℕ × ℕ) (he : e.1 ≤ wildFactor ∧ e.2 < numNodes ∧ nodeDepthT.get e.2 = d) :
        CodedBlock seedEven seedOdd (d + 1) :=
      castBlock (Nat.add_comm 1 d)
        (CodedBlock.prod seedEven seedOdd (factorOrWildBlock e.1 he.1) (prevBlk e.2 he.2.1 he.2.2))
    have hedge_sep : ∀ e1 e2
        (h1 : e1.1 ≤ wildFactor ∧ e1.2 < numNodes ∧ nodeDepthT.get e1.2 = d)
        (h2 : e2.1 ≤ wildFactor ∧ e2.2 < numNodes ∧ nodeDepthT.get e2.2 = d),
        (edgeFactorSep e1.1 e2.1 || sepMaskBit e1.2 e2.2) = true →
        BlockSep seedEven seedOdd (mkEdgeBlock e1 h1) (mkEdgeBlock e2 h2) := by
      intro e1 e2 h1 h2 hor
      apply castBlock_sep (Nat.add_comm 1 d)
      intro x hx y hy
      open scoped Classical in
      simp only [CodedBlock.prod, Finset.mem_image, Finset.mem_product] at hx hy
      rcases hx with ⟨⟨u1, v1⟩, ⟨hu1, hv1⟩, rfl⟩
      rcases hy with ⟨⟨u2, v2⟩, ⟨hu2, hv2⟩, rfl⟩
      simp only [Bool.or_eq_true] at hor
      rcases hor with hf | hc
      · exact pwSeparated_concatWord5_left (factorOrWildBlock_sep h1.1 h2.1 hf u1 hu1 u2 hu2)
      · exact pwSeparated_concatWord5_right (hprevSep e1.2 e2.2 h1.2.1 h2.2.1 h1.2.2 h2.2.2 hc v1 hv1 v2 hv2)
    have hbuild : ∀ (es : List (ℕ × ℕ)),
        (∀ e ∈ es, e.1 ≤ wildFactor ∧ e.2 < numNodes ∧ nodeDepthT.get e.2 = d) →
        checkEdgeListSelfSep es = true →
        { l : List (CodedBlock seedEven seedOdd (d + 1)) //
          l.Pairwise (BlockSep seedEven seedOdd) ∧
          (∀ b ∈ l, ∃ e ∈ es, ∃ he, b = mkEdgeBlock e he) ∧
          (l.foldr (fun b acc => b.hist.add acc) ⟨[], [], [], []⟩ =
            es.foldr (fun (f, c) cur =>
              ((factorOrWildHist4 f).conv (dag9HistT.get c)).add cur) ⟨[], [], [], []⟩) } := by
      intro es
      induction es with
      | nil => intro _ _; exact ⟨[], ⟨List.Pairwise.nil, (fun _ h => by cases h), rfl⟩⟩
      | cons e rest ihe =>
        intro hval hss
        rcases e with ⟨f, c⟩
        unfold checkEdgeListSelfSep at hss
        simp only [Bool.and_eq_true, List.all_eq_true] at hss
        have he0 := hval (f, c) List.mem_cons_self
        obtain ⟨l, hpw, hmem, hhist⟩ := ihe (fun x hx => hval x (List.mem_cons_of_mem _ hx)) hss.2
        refine ⟨mkEdgeBlock (f, c) he0 :: l, ⟨List.Pairwise.cons ?_ hpw, ?_, ?_⟩⟩
        · intro b hb
          rcases hmem b hb with ⟨e', he', he'v, rfl⟩
          exact hedge_sep (f, c) e' he0 he'v (hss.1 e' he')
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hbl
          · exact ⟨(f, c), List.mem_cons_self, he0, rfl⟩
          · rcases hmem b hbl with ⟨e', he', he'v, rfl⟩
            exact ⟨e', List.mem_cons_of_mem _ he', he'v, rfl⟩
        · simp only [List.foldr_cons, hhist]
          congr 1
          rw [castBlock_hist]
          simp only [CodedBlock.prod, factorOrWildBlock_hist f he0.1, hprevHist c he0.2.1 he0.2.2]
    refine ⟨fun u hu hd =>
      let res := hbuild (nodeEdgesT.get u) (hstruct u hu hd) (hself u hu)
      CodedBlock.unionList seedEven seedOdd res.1 res.2.1, ?_, ?_⟩
    · intro u hu hd
      dsimp only
      rw [CodedBlock.hist_unionList, dag9HistT_spec hu]
      have hne0 : Nat.beq (d + 1) 0 = false := rfl
      simp only [hd, hne0, Bool.false_eq_true, ↓reduceIte]
      exact (hbuild (nodeEdgesT.get u) (hstruct u hu hd) (hself u hu)).2.2.2
    · intro u v hu hv hdu hdv hsep
      dsimp only
      intro x hx y hy
      rw [CodedBlock.mem_unionList_iff] at hx hy
      rcases hx with ⟨bu, hbu, hxu⟩
      rcases hy with ⟨bv, hbv, hyv⟩
      rcases (hbuild (nodeEdgesT.get u) (hstruct u hu hdu) (hself u hu)).2.2.1 bu hbu with ⟨e1, he1, he1v, rfl⟩
      rcases (hbuild (nodeEdgesT.get v) (hstruct v hv hdv) (hself v hv)).2.2.1 bv hbv with ⟨e2, he2, he2v, rfl⟩
      have hchk := checkPairEdges_of_sepMaskBit hsep
      unfold checkPairEdges at hchk
      simp only [Bool.and_eq_true, List.all_eq_true] at hchk
      exact hedge_sep e1 e2 he1v he2v (hchk.2 e1 he1 e2 he2) x hxu y hyv

lemma root_lt_numNodes : rootNode < numNodes := by
  have h := struct_ok; unfold checkAllStruct at h
  simp only [Bool.and_eq_true] at h; exact Nat.blt_eq.mp h.2

lemma root_depth_eq : nodeDepthT.get rootNode = 9 := by
  have h := struct_ok; unfold checkAllStruct at h
  simp only [Bool.and_eq_true] at h; exact Nat.eq_of_beq_eq_true h.1.2

/-- **Certified `side[9]` Partial Code (`CodedBlock seedEven seedOdd 9`)**:
    `IsPartialCode`, with exact `(P, Q)` polynomial weights `side9PolyP` & `side9PolyQ`! -/
noncomputable def side9Code : CodedBlock seedEven seedOdd 9 :=
  (side9_dag_blocks 9).choose rootNode root_lt_numNodes root_depth_eq

theorem side9Code_hist_P : side9Code.hist.roleP = side9PolyP := by
  have h1 := (side9_dag_blocks 9).choose_spec.1 rootNode root_lt_numNodes root_depth_eq
  have h2 := dag9_root_poly_ok
  dsimp only at h2
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  change ((side9_dag_blocks 9).choose rootNode root_lt_numNodes root_depth_eq).hist.roleP = side9PolyP
  rw [h1]; exact h2.1

theorem side9Code_hist_Q : side9Code.hist.roleQ = side9PolyQ := by
  have h1 := (side9_dag_blocks 9).choose_spec.1 rootNode root_lt_numNodes root_depth_eq
  have h2 := dag9_root_poly_ok
  dsimp only at h2
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
  change ((side9_dag_blocks 9).choose rootNode root_lt_numNodes root_depth_eq).hist.roleQ = side9PolyQ
  rw [h1]; exact h2.2

end C9aShannon.Side9
