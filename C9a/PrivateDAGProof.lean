module

public import C9a.RefinementDAG
public import C9a.PrivDAGCheck0
public import C9a.PrivDAGCheck1
public import C9a.PrivDAGCheck2
public import C9a.PrivDAGCheck3
public import C9a.PrivDAGCheck4

@[expose] public section

namespace C9aShannon.PrivateDAG

open C9aShannon C9aShannon.Factors C9aShannon.DAGData C9aShannon.RefDAG
open C9aShannon.PrivDAGData C9aShannon.PrivDAGCheck C9aShannon.PrivDAGSep
open C9aShannon.PrivDAGSep1 C9aShannon.PrivDAGSep2 C9aShannon.PrivDAGSep3 C9aShannon.PrivDAGSep4
open C9aShannon.FastLookup

/-!
# Pillar 4b: Unified 3,308-Node Compressed Private-Tree DAG → Certified `CodedBlock`s

Kernel-verifies ALL 30 private trees (`19..48`, widths `7..14`) × 13 labels (`A..Z, J, K`)
including recursive `J/K` (`privaterule.py`) AND all 41 `tiles.py` ternary covers (compressed 47×
via binary-trie DAG sharing into 3,308 nodes and 31,512 minimal transitive-closure `psep` pairs).
-/

private lemma pFastRefWidth_eq (r : Int) : pFastRefWidth r = pRefWidth r := rfl
private lemma pFastNodeSep_eq (a c : ℕ) : pFastNodeSep a c = pNodeSep a c := rfl
private lemma pFastPairSep_eq (a c : Int) : pFastPairSep a c = pPairSep a c := rfl
private lemma pIsRootEdge_eq (a b : ℕ) : pIsRootEdge a b = isRootEdge a b := rfl

private lemma privSep_bit_info {i j : ℕ} (hi : i < 3308) (hj : j < 3308)
    (hbit : fastBit (privSepTableT.get i) j = true) :
    fastBit (privSepTableT.get j) i = true ∧
    (j < i → pFastCheckSepCell i j = true) ∧
    (i < j → pFastCheckSepCell j i = true) ∧
    i ≠ j := by
  have hslice : ∀ {a b : ℕ}, a < 3308 → b < 3308 → fastBit (privSepTableT.get a) b = true →
      fastBit (privSepTableT.get b) a = true ∧
      (if Nat.blt b a then pFastCheckSepCell a b else Nat.blt a b) = true := by
    intro a b ha hb hba
    have hb12 : b < 2 ^ 12 := by omega
    have htb : (privSepTableT.get a).testBit b = true := by rwa [← fastBit_eq_testBit]
    have hrow : ∀ (lo hi' : ℕ), lo ≤ a → a < hi' → pFastCheckSepSlice lo hi' = true →
        (Nat.blt b numPrivNodes && fastBit (privSepTableT.get b) a &&
          (if Nat.blt b a then pFastCheckSepCell a b else Nat.blt a b)) = true := by
      intro lo hi' hlo hhi hs
      have hall := List.all_eq_true.mp hs (a - lo) (List.mem_range.mpr (by omega))
      dsimp only at hall
      rw [show lo + (a - lo) = a by omega] at hall
      have hr := allSetBits_sound 12 (privSepTableT.get a) 0
        (fun w => Nat.blt w numPrivNodes && fastBit (privSepTableT.get w) a &&
          (if Nat.blt w a then pFastCheckSepCell a w else Nat.blt a w))
        hall b hb12 htb
      simpa using hr
    have hres : (Nat.blt b numPrivNodes && fastBit (privSepTableT.get b) a &&
        (if Nat.blt b a then pFastCheckSepCell a b else Nat.blt a b)) = true := by
      by_cases h1 : a < 672
      · exact hrow 0 672 (by omega) h1 priv_sep_0_a
      · by_cases h2 : a < 1344
        · exact hrow 672 1344 (by omega) h2 priv_sep_0_b
        · by_cases h3 : a < 1672
          · exact hrow 1344 1672 (by omega) h3 priv_sep_1_a
          · by_cases h4 : a < 2001
            · exact hrow 1672 2001 (by omega) h4 priv_sep_1_b
            · by_cases h5 : a < 2269
              · exact hrow 2001 2269 (by omega) h5 priv_sep_2_a
              · by_cases h6 : a < 2537
                · exact hrow 2269 2537 (by omega) h6 priv_sep_2_b
                · by_cases h7 : a < 2922
                  · exact hrow 2537 2922 (by omega) h7 priv_sep_3_a
                  · exact hrow 2922 3308 (by omega) ha priv_sep_3_b
    simp only [Bool.and_eq_true] at hres
    exact ⟨hres.1.2, hres.2⟩
  obtain ⟨hsym, hcond⟩ := hslice hi hj hbit
  refine ⟨hsym, ?_, ?_, ?_⟩
  · intro hji
    have hlt : Nat.blt j i = true := Nat.blt_eq.mpr hji
    simpa [hlt] using hcond
  · intro hij
    obtain ⟨_, hcond'⟩ := hslice hj hi hsym
    have hlt : Nat.blt i j = true := Nat.blt_eq.mpr hij
    simpa [hlt] using hcond'
  · intro heq
    subst heq
    have hf : Nat.blt i i = false := by
      cases h : Nat.blt i i with
      | false => rfl
      | true => have := Nat.blt_eq.mp h; omega
    simp [hf] at hcond

private lemma pNode_valid_at (i : ℕ) (hi : i < 3308) : pCheckNodeValid i = true := by
  have hrow : ∀ (lo hi' : ℕ), lo ≤ i → i < hi' → pCheckNodesSlice lo hi' = true →
      pCheckNodeValid i = true := by
    intro lo hi' hlo hhi hs
    have hall := List.all_eq_true.mp hs (i - lo) (List.mem_range.mpr (by omega))
    rwa [show lo + (i - lo) = i by omega] at hall
  by_cases h1 : i < 414
  · exact hrow 0 414 (by omega) h1 priv_nodes_valid_0
  · by_cases h2 : i < 828
    · exact hrow 414 828 (by omega) h2 priv_nodes_valid_1
    · by_cases h3 : i < 1242
      · exact hrow 828 1242 (by omega) h3 priv_nodes_valid_2
      · by_cases h4 : i < 1656
        · exact hrow 1242 1656 (by omega) h4 priv_nodes_valid_3
        · by_cases h5 : i < 2070
          · exact hrow 1656 2070 (by omega) h5 priv_nodes_valid_4
          · by_cases h6 : i < 2484
            · exact hrow 2070 2484 (by omega) h6 priv_nodes_valid_5
            · by_cases h7 : i < 2898
              · exact hrow 2484 2898 (by omega) h7 priv_nodes_valid_6
              · exact hrow 2898 3308 (by omega) hi priv_nodes_valid_7

private lemma flipLbl_lt (l : ℕ) (hl : l < 11) : flipLbl[l]! < 11 := by
  have h := priv_roots_ok
  unfold pCheckRoots at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.2 l (List.mem_range.mpr hl)

/-! ## Explicit Fuel-Indexed Word Semantics (`pWords`) + Soundness Theorems -/

section WordSemantics

open scoped Classical

private lemma castWord5_concat_align {w1 w2 w1' w2' w : ℕ}
    (h1 : w1 = w1') (h2 : w2 = w2') (hs1 : w1 + w2 = w) (hs2 : w1' + w2' = w)
    (u1 : Word5 w1) (u2 : Word5 w2) :
    castWord5 hs1 (concatWord5 u1 u2) =
    castWord5 hs2 (concatWord5 (castWord5 h1 u1) (castWord5 h2 u2)) := by
  subst h1; subst h2; rfl

private lemma castWord5_concat_align2 {w1 w2 w1' w2' w w' : ℕ}
    (h1 : w1 = w1') (h2 : w2 = w2') (hw : w = w') (hs1 : w1 + w2 = w) (hs2 : w1' + w2' = w')
    (u1 : Word5 w1) (u2 : Word5 w2) :
    castWord5 hw (castWord5 hs1 (concatWord5 u1 u2)) =
    castWord5 hs2 (concatWord5 (castWord5 h1 u1) (castWord5 h2 u2)) := by
  subst h1; subst h2; subst hw; rfl

/-- Width-1 leaf block (`rootBlock 0 lbl` or flipped `rootBlock 0 (flipLbl[lbl])`). -/
noncomputable def pLeafBlock (isFlip : Bool) (lbl : ℕ) (hl : lbl < 11) :
    CodedBlock seedEven seedOdd 1 :=
  if isFlip then rootBlock ⟨0, by omega⟩ ⟨flipLbl[lbl]!, by have := flipLbl_lt lbl hl; omega⟩
  else rootBlock ⟨0, by omega⟩ ⟨lbl, by omega⟩

private lemma pLeafBlock_hist_total (isFlip : Bool) (lbl : ℕ) (hl : lbl < 11) :
    (pLeafBlock isFlip lbl hl).hist.total = pLeafTotalPoly isFlip lbl := by
  unfold pLeafBlock pLeafTotalPoly
  cases isFlip <;> rfl

noncomputable def pLeafWordsHelper (w : ℕ) (isFlip : Bool) (lbl : ℕ) : Finset (Word5 w) :=
  if h : lbl < 11 ∧ w = 1 then
    (pLeafBlock isFlip lbl h.1).words.image (castWord5 h.2.symm)
  else ∅

noncomputable def pUnionFoldStep (w : ℕ)
    (step : (j : ℕ) → Finset (Word5 (pWidth j)))
    (cs : List ℕ) : Finset (Word5 w) :=
  cs.foldr (fun c acc =>
    if hw : pWidth c = w then (step c).image (castWord5 hw) ∪ acc else acc) ∅

noncomputable def pProdFoldStep (w : ℕ)
    (step : (j : ℕ) → Finset (Word5 (pWidth j)))
    (ps : List (Int × Int)) : Finset (Word5 w) :=
  let refW (r : Int) : Finset (Word5 (pRefWidth r)) :=
    if hneg : r < 0 then {emptyPW (Fin (pRefWidth r) × Fin 5)}
    else (step r.toNat).image (castWord5 (by simp [pRefWidth, hneg]))
  ps.foldr (fun (a, b) acc =>
    if hw : pRefWidth a + pRefWidth b = w then
      ((refW a ×ˢ refW b).image fun p : Word5 (pRefWidth a) × Word5 (pRefWidth b) =>
        castWord5 hw (concatWord5 p.1 p.2)) ∪ acc
    else acc) ∅

noncomputable def pWordsStep (w : ℕ) (spec : PrivNodeSpec)
    (step : (j : ℕ) → Finset (Word5 (pWidth j))) : Finset (Word5 w) :=
  match spec with
  | .leaf isFlip lbl => pLeafWordsHelper w isFlip lbl
  | .union cs => pUnionFoldStep w step cs
  | .prod ps => pProdFoldStep w step ps

noncomputable def pWordsFuel : ℕ → (i : ℕ) → Finset (Word5 (pWidth i))
  | 0, _ => ∅
  | fuel + 1, i => pWordsStep (pWidth i) (pNode i) (pWordsFuel fuel)

noncomputable def pWords (i : ℕ) : Finset (Word5 (pWidth i)) :=
  pWordsFuel (i + 1) i

noncomputable def pRefWords (r : Int) : Finset (Word5 (pRefWidth r)) :=
  if hneg : r < 0 then {emptyPW (Fin (pRefWidth r) × Fin 5)}
  else (pWords r.toNat).image (castWord5 (by simp [pRefWidth, hneg]))

private lemma pUnion_node_info {i : ℕ} (hi : i < 3308) {cs : List ℕ}
    (hn : pNode i = .union cs) :
    (∀ c ∈ cs, c < i ∧ pWidth c = pWidth i) ∧
    pCheckUnionDisj cs = true ∧
    pPolyAt i = cs.foldr (fun c acc => polyAdd (pPolyAt c) acc) [] := by
  have h := pNode_valid_at i hi
  unfold pCheckNodeValid at h
  dsimp only at h
  rw [hn] at h
  cases cs with
  | nil => simp at h
  | cons c0 rest =>
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨h.1.1.1.1, h.1.2, h.2⟩

private lemma pProd_node_info {i : ℕ} (hi : i < 3308) {ps : List (Int × Int)}
    (hn : pNode i = .prod ps) :
    (∃ wL wR : ℕ, wL + wR = pWidth i ∧
      ∀ p ∈ ps, -15 ≤ p.1 ∧ p.1 < (i : Int) ∧ -15 ≤ p.2 ∧ p.2 < (i : Int) ∧
        0 < pRefWidth p.1 ∧ 0 < pRefWidth p.2 ∧ pRefWidth p.1 = wL ∧ pRefWidth p.2 = wR) ∧
    pCheckPairsDisj ps = true ∧
    pPolyAt i = ps.foldr (fun (a, b) acc => polyAdd (polyMul (pRefPoly a) (pRefPoly b)) acc) [] := by
  have h := pNode_valid_at i hi
  unfold pCheckNodeValid at h
  dsimp only at h
  rw [hn] at h
  cases ps with
  | nil => simp at h
  | cons p0 rest =>
    rcases p0 with ⟨a0, b0⟩
    dsimp only at h
    split_ifs at h with hok0
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨hall, hwsum⟩, _⟩, _⟩, hpd⟩, hpeq⟩
    refine ⟨⟨pRefWidth a0, pRefWidth b0, hwsum.symm, fun p hp => ?_⟩, hpd, hpeq⟩
    rcases hall p hp with ⟨⟨⟨⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, h5⟩, h6⟩, h7⟩, h8⟩
    exact ⟨h1, h2, h3, h4, h7, h8, h5, h6⟩

private lemma pWordsFuel_stable :
    ∀ i : ℕ, i < 3308 → ∀ f : ℕ, i < f → pWordsFuel f i = pWords i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi f hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    unfold pWords
    simp only [pWordsFuel]
    cases hni : pNode i with
    | leaf isFlip lbl => simp only [pWordsStep]
    | union cs =>
      simp only [pWordsStep, pUnionFoldStep]
      have hinfo := (pUnion_node_info hi hni).1
      have hfold : ∀ (l : List ℕ), (∀ c ∈ l, c < i) →
          l.foldr (fun c acc => if hw : pWidth c = pWidth i then (pWordsFuel f' c).image (castWord5 hw) ∪ acc else acc) ∅ =
          l.foldr (fun c acc => if hw : pWidth c = pWidth i then (pWordsFuel i c).image (castWord5 hw) ∪ acc else acc) ∅ := by
        intro l hl
        induction l with
        | nil => rfl
        | cons c rest ihl =>
          simp only [List.foldr_cons]
          rw [ihl (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
          have hc := hl c List.mem_cons_self
          rw [ih c hc (by omega) f' (by omega), ih c hc (by omega) i hc]
      exact hfold cs (fun c hc => (hinfo c hc).1)
    | prod ps =>
      simp only [pWordsStep, pProdFoldStep]
      obtain ⟨_, _, _, hinfo⟩ := (pProd_node_info hi hni).1
      have hfold : ∀ (l : List (Int × Int)),
          (∀ p ∈ l, p.1 < (i : Int) ∧ p.2 < (i : Int)) →
          l.foldr (fun (a, b) acc =>
            if hw : pRefWidth a + pRefWidth b = pWidth i then
              (((if hneg : a < 0 then {emptyPW (Fin (pRefWidth a) × Fin 5)}
                 else (pWordsFuel f' a.toNat).image (castWord5 (by simp [pRefWidth, hneg]))) ×ˢ
                (if hneg : b < 0 then {emptyPW (Fin (pRefWidth b) × Fin 5)}
                 else (pWordsFuel f' b.toNat).image (castWord5 (by simp [pRefWidth, hneg])))).image
                  fun p : Word5 (pRefWidth a) × Word5 (pRefWidth b) => castWord5 hw (concatWord5 p.1 p.2)) ∪ acc
            else acc) ∅ =
          l.foldr (fun (a, b) acc =>
            if hw : pRefWidth a + pRefWidth b = pWidth i then
              (((if hneg : a < 0 then {emptyPW (Fin (pRefWidth a) × Fin 5)}
                 else (pWordsFuel i a.toNat).image (castWord5 (by simp [pRefWidth, hneg]))) ×ˢ
                (if hneg : b < 0 then {emptyPW (Fin (pRefWidth b) × Fin 5)}
                 else (pWordsFuel i b.toNat).image (castWord5 (by simp [pRefWidth, hneg])))).image
                  fun p : Word5 (pRefWidth a) × Word5 (pRefWidth b) => castWord5 hw (concatWord5 p.1 p.2)) ∪ acc
            else acc) ∅ := by
        intro l hl
        induction l with
        | nil => rfl
        | cons p rest ihl =>
          rcases p with ⟨a, b⟩
          simp only [List.foldr_cons]
          rw [ihl (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
          have hp := hl (a, b) List.mem_cons_self
          have ha_eq :
              (if hneg : a < 0 then {emptyPW (Fin (pRefWidth a) × Fin 5)}
               else (pWordsFuel f' a.toNat).image (castWord5 (by simp [pRefWidth, hneg]))) =
              (if hneg : a < 0 then {emptyPW (Fin (pRefWidth a) × Fin 5)}
               else (pWordsFuel i a.toNat).image (castWord5 (by simp [pRefWidth, hneg]))) := by
            split_ifs with hneg
            · rfl
            · have halt : a.toNat < i := by omega
              rw [ih a.toNat halt (by omega) f' (by omega), ih a.toNat halt (by omega) i halt]
          have hb_eq :
              (if hneg : b < 0 then {emptyPW (Fin (pRefWidth b) × Fin 5)}
               else (pWordsFuel f' b.toNat).image (castWord5 (by simp [pRefWidth, hneg]))) =
              (if hneg : b < 0 then {emptyPW (Fin (pRefWidth b) × Fin 5)}
               else (pWordsFuel i b.toNat).image (castWord5 (by simp [pRefWidth, hneg]))) := by
            split_ifs with hneg
            · rfl
            · have hblt : b.toNat < i := by omega
              rw [ih b.toNat hblt (by omega) f' (by omega), ih b.toNat hblt (by omega) i hblt]
          rw [ha_eq, hb_eq]
      exact hfold ps (fun p hp => ⟨(hinfo p hp).2.1, (hinfo p hp).2.2.2.1⟩)

private lemma pWords_union_eq {i : ℕ} (hi : i < 3308) {cs : List ℕ}
    (hn : pNode i = .union cs) :
    pWords i =
      cs.foldr (fun c acc =>
        if hw : pWidth c = pWidth i then (pWords c).image (castWord5 hw) ∪ acc else acc) ∅ := by
  have hinfo := (pUnion_node_info hi hn).1
  unfold pWords
  simp only [pWordsFuel, hn, pWordsStep, pUnionFoldStep]
  have hfold : ∀ (l : List ℕ), (∀ c ∈ l, c < i) →
      l.foldr (fun c acc => if hw : pWidth c = pWidth i then (pWordsFuel i c).image (castWord5 hw) ∪ acc else acc) ∅ =
      l.foldr (fun c acc => if hw : pWidth c = pWidth i then (pWords c).image (castWord5 hw) ∪ acc else acc) ∅ := by
    intro l hl
    induction l with
    | nil => rfl
    | cons c rest ihl =>
      simp only [List.foldr_cons]
      rw [ihl (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
      have hc := hl c List.mem_cons_self
      rw [pWordsFuel_stable c (by omega) i hc]
  exact hfold cs (fun c hc => (hinfo c hc).1)

private lemma pWords_prod_eq {i : ℕ} (hi : i < 3308) {ps : List (Int × Int)}
    (hn : pNode i = .prod ps) :
    pWords i =
      ps.foldr (fun (a, b) acc =>
        if hw : pRefWidth a + pRefWidth b = pWidth i then
          ((pRefWords a ×ˢ pRefWords b).image fun p : Word5 (pRefWidth a) × Word5 (pRefWidth b) =>
            castWord5 hw (concatWord5 p.1 p.2)) ∪ acc
        else acc) ∅ := by
  obtain ⟨_, _, _, hinfo⟩ := (pProd_node_info hi hn).1
  unfold pWords
  simp only [pWordsFuel, hn, pWordsStep, pProdFoldStep]
  have hfold : ∀ (l : List (Int × Int)),
      (∀ p ∈ l, p.1 < (i : Int) ∧ p.2 < (i : Int)) →
      l.foldr (fun (a, b) acc =>
        if hw : pRefWidth a + pRefWidth b = pWidth i then
          (((if hneg : a < 0 then {emptyPW (Fin (pRefWidth a) × Fin 5)}
             else (pWordsFuel i a.toNat).image (castWord5 (by simp [pRefWidth, hneg]))) ×ˢ
            (if hneg : b < 0 then {emptyPW (Fin (pRefWidth b) × Fin 5)}
             else (pWordsFuel i b.toNat).image (castWord5 (by simp [pRefWidth, hneg])))).image
              fun p : Word5 (pRefWidth a) × Word5 (pRefWidth b) => castWord5 hw (concatWord5 p.1 p.2)) ∪ acc
        else acc) ∅ =
      l.foldr (fun (a, b) acc =>
        if hw : pRefWidth a + pRefWidth b = pWidth i then
          ((pRefWords a ×ˢ pRefWords b).image fun p : Word5 (pRefWidth a) × Word5 (pRefWidth b) =>
            castWord5 hw (concatWord5 p.1 p.2)) ∪ acc
        else acc) ∅ := by
    intro l hl
    induction l with
    | nil => rfl
    | cons p rest ihl =>
      rcases p with ⟨a, b⟩
      simp only [List.foldr_cons]
      rw [ihl (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
      have hp := hl (a, b) List.mem_cons_self
      have ha : (if hneg : a < 0 then {emptyPW (Fin (pRefWidth a) × Fin 5)}
          else (pWordsFuel i a.toNat).image (castWord5 (by simp [pRefWidth, hneg]))) = pRefWords a := by
        unfold pRefWords; split_ifs with hneg
        · rfl
        · rw [pWordsFuel_stable a.toNat (by omega) i (by omega)]
      have hb : (if hneg : b < 0 then {emptyPW (Fin (pRefWidth b) × Fin 5)}
          else (pWordsFuel i b.toNat).image (castWord5 (by simp [pRefWidth, hneg]))) = pRefWords b := by
        unfold pRefWords; split_ifs with hneg
        · rfl
        · rw [pWordsFuel_stable b.toNat (by omega) i (by omega)]
      rw [ha, hb]
  exact hfold ps (fun p hp => ⟨(hinfo p hp).2.1, (hinfo p hp).2.2.2.1⟩)

private lemma mem_foldr_union_iff {w : ℕ} (cs : List ℕ) (x : Word5 w) :
    x ∈ cs.foldr (fun c acc =>
      if hw : pWidth c = w then (pWords c).image (castWord5 hw) ∪ acc else acc) ∅ ↔
    ∃ c ∈ cs, ∃ hw : pWidth c = w, ∃ u ∈ pWords c, x = castWord5 hw u := by
  induction cs with
  | nil => simp
  | cons c rest ih =>
    simp only [List.foldr_cons]
    split_ifs with hw
    · simp only [Finset.mem_union, Finset.mem_image, ih, List.mem_cons]
      constructor
      · rintro (⟨u, hu, rfl⟩ | ⟨d, hd, hwd, u, hu, rfl⟩)
        · exact ⟨c, Or.inl rfl, hw, u, hu, rfl⟩
        · exact ⟨d, Or.inr hd, hwd, u, hu, rfl⟩
      · rintro ⟨d, rfl | hd, hwd, u, hu, rfl⟩
        · exact Or.inl ⟨u, hu, rfl⟩
        · exact Or.inr ⟨d, hd, hwd, u, hu, rfl⟩
    · simp only [ih, List.mem_cons]
      constructor
      · rintro ⟨d, hd, hwd, u, hu, rfl⟩
        exact ⟨d, Or.inr hd, hwd, u, hu, rfl⟩
      · rintro ⟨d, rfl | hd, hwd, u, hu, rfl⟩
        · exact absurd hwd hw
        · exact ⟨d, hd, hwd, u, hu, rfl⟩

private lemma mem_foldr_pprod_iff {w : ℕ} (ps : List (Int × Int)) (x : Word5 w) :
    x ∈ ps.foldr (fun (a, b) acc =>
      if hw : pRefWidth a + pRefWidth b = w then
        ((pRefWords a ×ˢ pRefWords b).image fun p : Word5 (pRefWidth a) × Word5 (pRefWidth b) =>
          castWord5 hw (concatWord5 p.1 p.2)) ∪ acc
      else acc) ∅ ↔
    ∃ p ∈ ps, ∃ hw : pRefWidth p.1 + pRefWidth p.2 = w,
      ∃ u ∈ pRefWords p.1, ∃ v ∈ pRefWords p.2, x = castWord5 hw (concatWord5 u v) := by
  induction ps with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [List.foldr_cons]
    split_ifs with hw
    · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, ih, List.mem_cons]
      constructor
      · rintro (⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩ | ⟨q, hq, hwq, u, hu, v, hv, rfl⟩)
        · exact ⟨(a, b), Or.inl rfl, hw, u, hu, v, hv, rfl⟩
        · exact ⟨q, Or.inr hq, hwq, u, hu, v, hv, rfl⟩
      · rintro ⟨q, rfl | hq, hwq, u, hu, v, hv, rfl⟩
        · exact Or.inl ⟨(u, v), ⟨hu, hv⟩, rfl⟩
        · exact Or.inr ⟨q, hq, hwq, u, hu, v, hv, rfl⟩
    · simp only [ih, List.mem_cons]
      constructor
      · rintro ⟨q, hq, hwq, u, hu, v, hv, rfl⟩
        exact ⟨q, Or.inr hq, hwq, u, hu, v, hv, rfl⟩
      · rintro ⟨q, rfl | hq, hwq, u, hu, v, hv, rfl⟩
        · exact absurd hwq hw
        · exact ⟨q, hq, hwq, u, hu, v, hv, rfl⟩

/-- **Theorem 1 (Private-DAG Separation Soundness)**: Any set bit `(i, j)` in `privSepTableT`
    implies every word of `pWords i` separates from every word of `pWords j`! -/
theorem pWords_sep :
    ∀ s : ℕ, ∀ i j : ℕ, i < 3308 → j < 3308 → i + j ≤ s →
      fastBit (privSepTableT.get i) j = true →
      ∀ (hw : pWidth i = pWidth j),
      ∀ u ∈ pWords i, ∀ v ∈ pWords j, PWSeparated (castWord5 hw u) v := by
  intro s
  induction s with
  | zero =>
    intro i j hi hj hsum hbit _ _ _ _ _
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    exact absurd rfl (privSep_bit_info hi hj hbit).2.2.2
  | succ s ih =>
    have hcell_sep : ∀ a b : ℕ, a < 3308 → b < 3308 → a + b ≤ s + 1 →
        pFastCheckSepCell a b = true →
        ∀ (hw : pWidth a = pWidth b),
        ∀ u ∈ pWords a, ∀ v ∈ pWords b, PWSeparated (castWord5 hw u) v := by
      intro a b ha hb hsum hcell hw u hu v hv
      unfold pFastCheckSepCell at hcell
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcell
      have hmatch := hcell.2
      rw [show privNodesT.get a = pNode a from rfl,
          show privNodesT.get b = pNode b from rfl] at hmatch
      cases hna : pNode a with
      | union cs =>
        rw [hna] at hmatch
        dsimp only at hmatch
        rw [List.all_eq_true] at hmatch
        rw [pWords_union_eq ha hna, mem_foldr_union_iff] at hu
        rcases hu with ⟨c, hc, hwc, u0, hu0, rfl⟩
        have hcm := hmatch c hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcm
        unfold pFastNodeSep at hcm
        simp only [Bool.and_eq_true, Nat.blt_eq] at hcm
        have hnum : numPrivNodes = 3308 := rfl
        rw [hnum] at hcm
        have hsep_cb := ih c b hcm.2.1.1 hb (by omega) hcm.2.2 (hwc.trans hw) u0 hu0 v hv
        rw [castWord5_trans]
        exact hsep_cb
      | leaf fa la =>
        cases hnb : pNode b with
        | union ds =>
          rw [hna, hnb] at hmatch
          dsimp only at hmatch
          rw [List.all_eq_true] at hmatch
          rw [pWords_union_eq hb hnb, mem_foldr_union_iff] at hv
          rcases hv with ⟨d, hd, hwd, v0, hv0, rfl⟩
          have hdm := hmatch d hd
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hdm
          unfold pFastNodeSep at hdm
          simp only [Bool.and_eq_true, Nat.blt_eq] at hdm
          have hnum : numPrivNodes = 3308 := rfl
          rw [hnum] at hdm
          have hsep_ad := ih a d ha hdm.2.1.2 (by omega) hdm.2.2 (hw.trans hwd.symm) u hu v0 hv0
          have hcast := pwSeparated_castWord5 hwd hsep_ad
          rw [castWord5_trans] at hcast
          have heq : (hw.trans hwd.symm).trans hwd = hw := Subsingleton.elim _ _
          rwa [heq] at hcast
        | prod _ => rw [hna, hnb] at hmatch; simp at hmatch
        | leaf fb lb =>
          rw [hna, hnb] at hmatch
          unfold pFastLeafSep at hmatch
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmatch
          rcases hmatch with ⟨⟨⟨hfeq, hla⟩, hlb⟩, hedge⟩
          subst hfeq
          unfold pWords at hu hv
          simp only [pWordsFuel, hna, hnb, pWordsStep, pLeafWordsHelper] at hu hv
          split_ifs at hu with h1
          · split_ifs at hv with h2
            · rw [Finset.mem_image] at hu hv
              rcases hu with ⟨u0, hu0, rfl⟩
              rcases hv with ⟨v0, hv0, rfl⟩
              rw [castWord5_trans, show h1.2.symm.trans hw = h2.2.symm from Subsingleton.elim _ _]
              apply pwSeparated_castWord5
              cases fa with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, pIsRootEdge_eq] at hedge
                simp only [pLeafBlock, Bool.false_eq_true, ↓reduceIte] at hu0 hv0
                exact rootBlock_sep ⟨0, by omega⟩ ⟨la, by omega⟩ ⟨lb, by omega⟩ hedge u0 hu0 v0 hv0
              | true =>
                simp only [↓reduceIte, pIsRootEdge_eq] at hedge
                simp only [pLeafBlock, ↓reduceIte] at hu0 hv0
                exact rootBlock_sep ⟨0, by omega⟩
                  ⟨flipLbl[la]!, by have := flipLbl_lt la hla; omega⟩
                  ⟨flipLbl[lb]!, by have := flipLbl_lt lb hlb; omega⟩ hedge u0 hu0 v0 hv0
            · cases hv
          · cases hu
      | prod ps =>
        cases hnb : pNode b with
        | union ds =>
          rw [hna, hnb] at hmatch
          dsimp only at hmatch
          rw [List.all_eq_true] at hmatch
          rw [pWords_union_eq hb hnb, mem_foldr_union_iff] at hv
          rcases hv with ⟨d, hd, hwd, v0, hv0, rfl⟩
          have hdm := hmatch d hd
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hdm
          unfold pFastNodeSep at hdm
          simp only [Bool.and_eq_true, Nat.blt_eq] at hdm
          have hnum : numPrivNodes = 3308 := rfl
          rw [hnum] at hdm
          have hsep_ad := ih a d ha hdm.2.1.2 (by omega) hdm.2.2 (hw.trans hwd.symm) u hu v0 hv0
          have hcast := pwSeparated_castWord5 hwd hsep_ad
          rw [castWord5_trans] at hcast
          have heq : (hw.trans hwd.symm).trans hwd = hw := Subsingleton.elim _ _
          rwa [heq] at hcast
        | leaf _ => rw [hna, hnb] at hmatch; simp at hmatch
        | prod qs =>
          rw [hna, hnb] at hmatch
          simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hmatch
          rcases hmatch with ⟨⟨hba, hbb⟩, hpsqs⟩
          rw [pWords_prod_eq ha hna] at hu
          rw [pWords_prod_eq hb hnb] at hv
          rw [mem_foldr_pprod_iff] at hu hv
          rcases hu with ⟨⟨p1, p2⟩, hp, hwp, u1, hu1, u2, hu2, rfl⟩
          rcases hv with ⟨⟨q1, q2⟩, hq, hwq, v1, hv1, v2, hv2, rfl⟩
          dsimp only at hwp hwq hu1 hu2 hv1 hv2
          have hpair := hpsqs (p1, p2) hp (q1, q2) hq
          dsimp only at hpair
          rcases hpair with ⟨⟨hwpq1, hwpq2⟩, hsep_ab⟩
          rw [pFastRefWidth_eq, pFastRefWidth_eq] at hwpq1
          rw [pFastRefWidth_eq, pFastRefWidth_eq] at hwpq2
          have hbp : p1 < (a : Int) ∧ p2 < (a : Int) := by
            unfold pFastPairsBounded at hba; rw [List.all_eq_true] at hba
            have h1 := hba (p1, p2) hp
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
            exact ⟨h1.1.1.2, h1.2⟩
          have hbq : q1 < (b : Int) ∧ q2 < (b : Int) := by
            unfold pFastPairsBounded at hbb; rw [List.all_eq_true] at hbb
            have h1 := hbb (q1, q2) hq
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
            exact ⟨h1.1.1.2, h1.2⟩
          rw [castWord5_concat_align2 hwpq1 hwpq2 hw hwp hwq u1 u2]
          apply pwSeparated_castWord5 hwq
          rcases hsep_ab with h1 | h2
          · apply pwSeparated_concatWord5_left
            unfold pFastPairSep pFastNodeSep at h1
            by_cases hneg : p1 < 0 ∨ q1 < 0
            · rcases hneg with hn | hn <;> simp [hn] at h1
            · push Not at hneg
              have hcond : (decide (p1 < 0) || decide (q1 < 0)) = false := by
                simp [not_lt.mpr hneg.1, not_lt.mpr hneg.2]
              simp only [hcond, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h1
              have hnum : numPrivNodes = 3308 := rfl
              rw [hnum] at h1
              have hp1_nl : ¬ p1 < 0 := not_lt.mpr hneg.1
              have hq1_nl : ¬ q1 < 0 := not_lt.mpr hneg.2
              unfold pRefWords at hu1 hv1
              simp only [hp1_nl, hq1_nl, ↓reduceDIte, Finset.mem_image] at hu1 hv1
              rcases hu1 with ⟨u1', hu1', rfl⟩
              rcases hv1 with ⟨v1', hv1', rfl⟩
              have hw' : pWidth p1.toNat = pWidth q1.toNat := by
                have e1 : pWidth p1.toNat = pRefWidth p1 := by simp [pRefWidth, hp1_nl]
                have e2 : pWidth q1.toNat = pRefWidth q1 := by simp [pRefWidth, hq1_nl]
                omega
              have hsep1 := ih p1.toNat q1.toNat h1.1.1 h1.1.2 (by omega) h1.2 hw' u1' hu1' v1' hv1'
              rw [castWord5_trans]
              have hce : (by simp [pRefWidth, hp1_nl] : pWidth p1.toNat = pRefWidth p1).trans hwpq1 =
                  hw'.trans (by simp [pRefWidth, hq1_nl] : pWidth q1.toNat = pRefWidth q1) := Subsingleton.elim _ _
              rw [hce, ← castWord5_trans hw']
              exact pwSeparated_castWord5 _ hsep1
          · apply pwSeparated_concatWord5_right
            unfold pFastPairSep pFastNodeSep at h2
            by_cases hneg : p2 < 0 ∨ q2 < 0
            · rcases hneg with hn | hn <;> simp [hn] at h2
            · push Not at hneg
              have hcond : (decide (p2 < 0) || decide (q2 < 0)) = false := by
                simp [not_lt.mpr hneg.1, not_lt.mpr hneg.2]
              simp only [hcond, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h2
              have hnum : numPrivNodes = 3308 := rfl
              rw [hnum] at h2
              have hp2_nl : ¬ p2 < 0 := not_lt.mpr hneg.1
              have hq2_nl : ¬ q2 < 0 := not_lt.mpr hneg.2
              unfold pRefWords at hu2 hv2
              simp only [hp2_nl, hq2_nl, ↓reduceDIte, Finset.mem_image] at hu2 hv2
              rcases hu2 with ⟨u2', hu2', rfl⟩
              rcases hv2 with ⟨v2', hv2', rfl⟩
              have hw' : pWidth p2.toNat = pWidth q2.toNat := by
                have e1 : pWidth p2.toNat = pRefWidth p2 := by simp [pRefWidth, hp2_nl]
                have e2 : pWidth q2.toNat = pRefWidth q2 := by simp [pRefWidth, hq2_nl]
                omega
              have hsep2 := ih p2.toNat q2.toNat h2.1.1 h2.1.2 (by omega) h2.2 hw' u2' hu2' v2' hv2'
              rw [castWord5_trans]
              have hce : (by simp [pRefWidth, hp2_nl] : pWidth p2.toNat = pRefWidth p2).trans hwpq2 =
                  hw'.trans (by simp [pRefWidth, hq2_nl] : pWidth q2.toNat = pRefWidth q2) := Subsingleton.elim _ _
              rw [hce, ← castWord5_trans hw']
              exact pwSeparated_castWord5 _ hsep2
    intro i j hi hj hsum hbit hw u hu v hv
    obtain ⟨_, hlt, hgt, hne⟩ := privSep_bit_info hi hj hbit
    rcases lt_or_gt_of_ne hne with hij | hji
    · have hsep_ji := hcell_sep j i hj hi (by omega) (hgt hij) hw.symm v hv u hu
      have hsym := pwSeparated_symm hsep_ji
      have hback : castWord5 hw (castWord5 hw.symm v) = v := by
        rw [castWord5_trans]; rfl
      have hcast := pwSeparated_castWord5 hw hsym
      rwa [hback] at hcast
    · exact hcell_sep i j hi hj hsum (hlt hji) hw u hu v hv

theorem pRefWords_sep {a c : Int} (hw : pRefWidth a = pRefWidth c)
    (hsep : pPairSep a c = true) :
    ∀ u ∈ pRefWords a, ∀ v ∈ pRefWords c, PWSeparated (castWord5 hw u) v := by
  unfold pPairSep at hsep
  by_cases ha_neg : a < 0
  · simp [ha_neg] at hsep
  · by_cases hc_neg : c < 0
    · simp [ha_neg, hc_neg] at hsep
    · simp only [ha_neg, hc_neg, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, Nat.blt_eq] at hsep
      have hnum : numPrivNodes = 3308 := rfl
      rw [hnum] at hsep
      intro u hu v hv
      unfold pRefWords at hu hv
      simp only [ha_neg, hc_neg, ↓reduceDIte, Finset.mem_image] at hu hv
      rcases hu with ⟨u', hu', rfl⟩
      rcases hv with ⟨v', hv', rfl⟩
      have hw' : pWidth a.toNat = pWidth c.toNat := by
        have h1 : pWidth a.toNat = pRefWidth a := by simp [pRefWidth, ha_neg]
        have h2 : pWidth c.toNat = pRefWidth c := by simp [pRefWidth, hc_neg]
        omega
      have hs := pWords_sep (a.toNat + c.toNat) a.toNat c.toNat hsep.1.1 hsep.1.2 le_rfl hsep.2 hw' u' hu' v' hv'
      have hgen : ∀ (h1 : pWidth a.toNat = pRefWidth a) (h2 : pWidth c.toNat = pRefWidth c),
          PWSeparated (castWord5 hw (castWord5 h1 u')) (castWord5 h2 v') := by
        intro h1 h2
        rw [castWord5_trans, show h1.trans hw = hw'.trans h2 from Subsingleton.elim _ _,
          ← castWord5_trans hw' h2]
        exact pwSeparated_castWord5 h2 hs
      exact hgen _ _

/-- **Theorem 2 & 3 (Private-DAG Validity & Exact Total Polynomial Weight)**:
    Every private DAG node `i < 3308` yields a genuine `IsPartialCode (pWords i)` whose
    exact `pwWeight t (pWords i) = polyEval t (pPolyAt i)` at every `t > 0`! -/
theorem pWords_valid_and_weight :
    ∀ i : ℕ, i < 3308 →
      IsPartialCode (pWords i) ∧
      ∀ t : ℝ, 0 < t → pwWeight t (pWords i) = polyEval t (pPolyAt i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have hval := pNode_valid_at i hi
    cases hni : pNode i with
    | leaf isFlip lbl =>
      unfold pCheckNodeValid at hval
      dsimp only at hval
      rw [hni] at hval
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hval
      rcases hval with ⟨⟨hl, hw1⟩, hpeq⟩
      have hdw : pWords i = (pLeafBlock isFlip lbl hl).words.image (castWord5 hw1.symm) := by
        unfold pWords; simp [pWordsFuel, pWordsStep, pLeafWordsHelper, hni, hl, hw1]
      rw [hdw]
      refine ⟨?_, ?_⟩
      · intro u hu v hv hne
        rw [Finset.mem_image] at hu hv
        rcases hu with ⟨u0, hu0, rfl⟩; rcases hv with ⟨v0, hv0, rfl⟩
        exact pwSeparated_castWord5 hw1.symm ((pLeafBlock isFlip lbl hl).valid u0 hu0 v0 hv0 fun e => hne (by subst e; rfl))
      · intro t ht
        unfold pwWeight
        rw [Finset.sum_image (fun a _ b _ h => castWord5_inj hw1.symm h)]
        simp_rw [specCount_castWord5]
        change pwWeight t (pLeafBlock isFlip lbl hl).words = _
        rw [CodedBlock.total_weight seedEven seedOdd (pLeafBlock isFlip lbl hl) ht,
            pLeafBlock_hist_total, ← hpeq]
    | union cs =>
      obtain ⟨hinfo, hud, hpeq⟩ := pUnion_node_info hi hni
      have hbuild : ∀ (l : List ℕ), (∀ c ∈ l, c < i ∧ pWidth c = pWidth i) →
          pCheckUnionDisj l = true →
          let W := l.foldr (fun c acc =>
            if hw : pWidth c = pWidth i then (pWords c).image (castWord5 hw) ∪ acc else acc) ∅
          IsPartialCode W ∧
          ∀ t : ℝ, 0 < t → pwWeight t W = polyEval t (l.foldr (fun c acc => polyAdd (pPolyAt c) acc) []) := by
        intro l
        induction l with
        | nil =>
          intro _ _
          exact ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ _ => by simp [pwWeight, polyEval]⟩
        | cons c rest ihl =>
          intro hl hdl
          unfold pCheckUnionDisj at hdl
          simp only [Bool.and_eq_true, List.all_eq_true] at hdl
          have hc0 := hl c List.mem_cons_self
          have hprev := ih c hc0.1 (by omega)
          obtain ⟨hrest_pc, hrest_wt⟩ := ihl (fun q hq => hl q (List.mem_cons_of_mem _ hq)) hdl.2
          let W0 := (pWords c).image (castWord5 hc0.2)
          let Wt := rest.foldr (fun d acc =>
            if hw : pWidth d = pWidth i then (pWords d).image (castWord5 hw) ∪ acc else acc) ∅
          have hsep0t : ∀ u ∈ W0, ∀ v ∈ Wt, PWSeparated u v := by
            intro u hu v hv
            rw [Finset.mem_image] at hu
            rcases hu with ⟨u0, hu0, rfl⟩
            rw [mem_foldr_union_iff] at hv
            rcases hv with ⟨d, hd, hwd, v0, hv0, rfl⟩
            have hcd := hdl.1 d hd
            unfold pNodeSep at hcd
            simp only [Bool.and_eq_true, Nat.blt_eq] at hcd
            have hnum : numPrivNodes = 3308 := rfl
            rw [hnum] at hcd
            have hwc_d : pWidth c = pWidth d := hc0.2.trans hwd.symm
            have hsep := pWords_sep (c + d) c d hcd.1.1 hcd.1.2 le_rfl hcd.2 hwc_d u0 hu0 v0 hv0
            have hcast := pwSeparated_castWord5 hwd hsep
            rw [castWord5_trans, show hwc_d.trans hwd = hc0.2 from Subsingleton.elim _ _] at hcast
            exact hcast
          have hdisj : Disjoint W0 Wt := by
            rw [Finset.disjoint_left]
            intro u hu0 hut
            exact pwSeparated_ne (hsep0t u hu0 u hut) rfl
          simp only [List.foldr_cons, hc0.2, ↓reduceDIte]
          refine ⟨?_, ?_⟩
          · intro u hu v hv hne
            rw [Finset.mem_union] at hu hv
            rcases hu with hu0 | hut <;> rcases hv with hv0 | hvt
            · rw [Finset.mem_image] at hu0 hv0
              rcases hu0 with ⟨u0, hu0', rfl⟩; rcases hv0 with ⟨v0, hv0', rfl⟩
              exact pwSeparated_castWord5 hc0.2 (hprev.1 u0 hu0' v0 hv0' fun e => hne (by subst e; rfl))
            · exact hsep0t u hu0 v hvt
            · exact pwSeparated_symm (hsep0t v hv0 u hut)
            · exact hrest_pc u hut v hvt hne
          · intro t ht
            unfold pwWeight
            rw [Finset.sum_union hdisj, polyEval_add]
            congr 1
            · rw [Finset.sum_image (fun x _ y _ h => castWord5_inj hc0.2 h)]
              simp_rw [specCount_castWord5]
              exact hprev.2 t ht
            · exact hrest_wt t ht
      rw [pWords_union_eq hi hni, hpeq]
      exact hbuild cs hinfo hud
    | prod ps =>
      obtain ⟨⟨wL, wR, hwLR, hinfo⟩, hpd, hpeq⟩ := pProd_node_info hi hni
      have href_ok : ∀ r : Int, r < (i : Int) → 0 < pRefWidth r →
          IsPartialCode (pRefWords r) ∧
          ∀ t : ℝ, 0 < t → pwWeight t (pRefWords r) = polyEval t (pRefPoly r) := by
        intro r hr hwr
        unfold pRefWords pRefPoly
        split_ifs with hneg
        · refine ⟨fun u hu v hv hne => by
              rw [Finset.mem_singleton] at hu hv; subst hu; subst hv; exact absurd rfl hne,
            fun t _ => by simp [pwWeight, specCount_emptyPW, polyEval]⟩
        · have hprev := ih r.toNat (by omega) (by omega)
          refine ⟨?_, ?_⟩
          · intro u hu v hv hne
            rw [Finset.mem_image] at hu hv
            rcases hu with ⟨u0, hu0, rfl⟩; rcases hv with ⟨v0, hv0, rfl⟩
            exact pwSeparated_castWord5 _ (hprev.1 u0 hu0 v0 hv0 fun e => hne (by subst e; rfl))
          · intro t ht
            unfold pwWeight
            rw [Finset.sum_image (fun x _ y _ h => castWord5_inj _ h)]
            simp_rw [specCount_castWord5]
            exact hprev.2 t ht
      have hbuild : ∀ (l : List (Int × Int)),
          (∀ p ∈ l, p.1 < (i : Int) ∧ p.2 < (i : Int) ∧ 0 < pRefWidth p.1 ∧ 0 < pRefWidth p.2 ∧
            pRefWidth p.1 = wL ∧ pRefWidth p.2 = wR) →
          pCheckPairsDisj l = true →
          let W := l.foldr (fun (a, b) acc =>
            if hw : pRefWidth a + pRefWidth b = pWidth i then
              ((pRefWords a ×ˢ pRefWords b).image fun p : Word5 (pRefWidth a) × Word5 (pRefWidth b) =>
                castWord5 hw (concatWord5 p.1 p.2)) ∪ acc
            else acc) ∅
          IsPartialCode W ∧
          ∀ t : ℝ, 0 < t → pwWeight t W =
            polyEval t (l.foldr (fun (a, b) acc => polyAdd (polyMul (pRefPoly a) (pRefPoly b)) acc) []) := by
        intro l
        induction l with
        | nil =>
          intro _ _
          exact ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ _ => by simp [pwWeight, polyEval]⟩
        | cons p rest ihl =>
          intro hl hdl
          rcases p with ⟨a, b⟩
          unfold pCheckPairsDisj at hdl
          simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hdl
          have hp0 := hl (a, b) List.mem_cons_self
          dsimp only at hp0
          have hp0_sum : pRefWidth a + pRefWidth b = pWidth i := by omega
          have hA := href_ok a hp0.1 hp0.2.2.1
          have hB := href_ok b hp0.2.1 hp0.2.2.2.1
          obtain ⟨hrest_pc, hrest_wt⟩ := ihl (fun q hq => hl q (List.mem_cons_of_mem _ hq)) hdl.2
          let W0 := (pRefWords a ×ˢ pRefWords b).image
            fun p : Word5 (pRefWidth a) × Word5 (pRefWidth b) => castWord5 hp0_sum (concatWord5 p.1 p.2)
          let Wt := rest.foldr (fun (a', b') acc =>
            if hw : pRefWidth a' + pRefWidth b' = pWidth i then
              ((pRefWords a' ×ˢ pRefWords b').image fun p : Word5 (pRefWidth a') × Word5 (pRefWidth b') =>
                castWord5 hw (concatWord5 p.1 p.2)) ∪ acc
            else acc) ∅
          have hsep0t : ∀ u ∈ W0, ∀ v ∈ Wt, PWSeparated u v := by
            intro u hu v hv
            rw [Finset.mem_image] at hu
            rcases hu with ⟨⟨u1, u2⟩, hu12, rfl⟩
            rw [Finset.mem_product] at hu12
            rw [mem_foldr_pprod_iff] at hv
            rcases hv with ⟨⟨c, d⟩, hcd, hwcd, v1, hv1, v2, hv2, rfl⟩
            dsimp only at hwcd hv1 hv2
            have hq0 := hl (c, d) (List.mem_cons_of_mem _ hcd)
            dsimp only at hq0
            have hwac : pRefWidth a = pRefWidth c := by omega
            have hwbd : pRefWidth b = pRefWidth d := by omega
            rw [castWord5_concat_align hwac hwbd hp0_sum hwcd u1 u2]
            apply pwSeparated_castWord5 hwcd
            rcases hdl.1 (c, d) hcd with hac | hbd
            · exact pwSeparated_concatWord5_left (pRefWords_sep hwac hac u1 hu12.1 v1 hv1)
            · exact pwSeparated_concatWord5_right (pRefWords_sep hwbd hbd u2 hu12.2 v2 hv2)
          have hdisj : Disjoint W0 Wt := by
            rw [Finset.disjoint_left]
            intro u hu0 hut
            exact pwSeparated_ne (hsep0t u hu0 u hut) rfl
          have hW0_pc : IsPartialCode W0 := by
            intro u hu v hv hne
            rw [Finset.mem_image] at hu hv
            rcases hu with ⟨⟨u1, u2⟩, hu12, rfl⟩
            rcases hv with ⟨⟨v1, v2⟩, hv12, rfl⟩
            rw [Finset.mem_product] at hu12 hv12
            apply pwSeparated_castWord5 hp0_sum
            by_cases h1 : u1 = v1
            · subst h1
              have h2 : u2 ≠ v2 := fun e => hne (by subst e; rfl)
              exact pwSeparated_concatWord5_right (hB.1 u2 hu12.2 v2 hv12.2 h2)
            · exact pwSeparated_concatWord5_left (hA.1 u1 hu12.1 v1 hv12.1 h1)
          have hinj0 : Set.InjOn (fun p : Word5 (pRefWidth a) × Word5 (pRefWidth b) =>
              castWord5 hp0_sum (concatWord5 p.1 p.2)) ((pRefWords a ×ˢ pRefWords b : Finset _) : Set _) := by
            rintro ⟨u1, u2⟩ hu12 ⟨v1, v2⟩ hv12 heq
            have hce := castWord5_inj hp0_sum heq
            by_contra hne
            have hsep : PWSeparated (concatWord5 u1 u2) (concatWord5 v1 v2) := by
              by_cases h1 : u1 = v1
              · subst h1
                have h2 : u2 ≠ v2 := fun e => hne (by subst e; rfl)
                exact pwSeparated_concatWord5_right (hB.1 u2 (Finset.mem_product.mp hu12).2 v2 (Finset.mem_product.mp hv12).2 h2)
              · exact pwSeparated_concatWord5_left (hA.1 u1 (Finset.mem_product.mp hu12).1 v1 (Finset.mem_product.mp hv12).1 h1)
            exact pwSeparated_ne hsep hce
          simp only [List.foldr_cons, hp0_sum, ↓reduceDIte]
          refine ⟨?_, ?_⟩
          · intro u hu v hv hne
            rw [Finset.mem_union] at hu hv
            rcases hu with hu0 | hut <;> rcases hv with hv0 | hvt
            · exact hW0_pc u hu0 v hv0 hne
            · exact hsep0t u hu0 v hvt
            · exact pwSeparated_symm (hsep0t v hv0 u hut)
            · exact hrest_pc u hut v hvt hne
          · intro t ht
            unfold pwWeight
            rw [Finset.sum_union hdisj, polyEval_add, polyEval_mul]
            congr 1
            · rw [Finset.sum_image hinj0]
              simp_rw [specCount_castWord5, specCount_concatWord5, pow_add]
              rw [Finset.sum_product]
              dsimp only
              rw [← Finset.sum_mul_sum]
              exact congrArg₂ (· * ·) (hA.2 t ht) (hB.2 t ht)
            · exact hrest_wt t ht
      rw [pWords_prod_eq hi hni, hpeq]
      exact hbuild ps (fun p hp =>
        have h := hinfo p hp
        ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩) hpd

/-- Certified word set for private tree `t : Fin 30` (ID `19 + t`) and label `lbl : Fin 13` (`A..Z, J, K`). -/
noncomputable def privWords (t : Fin 30) (lbl : Fin 13) : Finset (Word5 (privTreeWidths[t.val]!)) := by
  have hrm := priv_roots_ok
  unfold pCheckRoots at hrm
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hrm
  have ht := hrm.2 t.val (List.mem_range.mpr t.isLt)
  have hl := ht.1.2 lbl.val (List.mem_range.mpr lbl.isLt)
  exact (pWords ((privRoots[t.val]!)[lbl.val]!)).image (castWord5 hl.2)

theorem privWords_valid (t : Fin 30) (lbl : Fin 13) : IsPartialCode (privWords t lbl) := by
  have hrm := priv_roots_ok
  unfold pCheckRoots at hrm
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hrm
  have ht := hrm.2 t.val (List.mem_range.mpr t.isLt)
  have hl := ht.1.2 lbl.val (List.mem_range.mpr lbl.isLt)
  intro u hu v hv hne
  simp only [privWords, Finset.mem_image] at hu hv
  rcases hu with ⟨u0, hu0, rfl⟩; rcases hv with ⟨v0, hv0, rfl⟩
  exact pwSeparated_castWord5 hl.2 ((pWords_valid_and_weight _ hl.1).1 u0 hu0 v0 hv0 fun e => hne (by subst e; rfl))

theorem privWords_weight (t : Fin 30) (lbl : Fin 13) (s : ℝ) (hs : 0 < s) :
    pwWeight s (privWords t lbl) = polyEval s (pPolyAt ((privRoots[t.val]!)[lbl.val]!)) := by
  have hrm := priv_roots_ok
  unfold pCheckRoots at hrm
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hrm
  have ht := hrm.2 t.val (List.mem_range.mpr t.isLt)
  have hl := ht.1.2 lbl.val (List.mem_range.mpr lbl.isLt)
  unfold pwWeight privWords
  rw [Finset.sum_image (fun x _ y _ h => castWord5_inj hl.2 h)]
  simp_rw [specCount_castWord5]
  exact (pWords_valid_and_weight _ hl.1).2 s hs

theorem privWords_sep (t : Fin 30) (a b : Fin 13)
    (h : fastBit ((privEdgeMats[t.val]!)[a.val]!) b.val = true) :
    ∀ u ∈ privWords t a, ∀ v ∈ privWords t b, PWSeparated u v := by
  have hrm := priv_roots_ok
  unfold pCheckRoots at hrm
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hrm
  have ht := hrm.2 t.val (List.mem_range.mpr t.isLt)
  have ha := ht.1.2 a.val (List.mem_range.mpr a.isLt)
  have hb := ht.1.2 b.val (List.mem_range.mpr b.isLt)
  have hedge := ht.2 a.val (List.mem_range.mpr a.isLt) b.val (List.mem_range.mpr b.isLt)
  simp only [h, ↓reduceIte] at hedge
  unfold pNodeSep at hedge
  simp only [Bool.and_eq_true, Nat.blt_eq] at hedge
  let na := (privRoots[t.val]!)[a.val]!
  let nb := (privRoots[t.val]!)[b.val]!
  have hdw : pWidth na = pWidth nb := by dsimp only [na, nb]; rw [ha.2, hb.2]
  intro u hu v hv
  simp only [privWords, Finset.mem_image] at hu hv
  rcases hu with ⟨u0, hu0, rfl⟩; rcases hv with ⟨v0, hv0, rfl⟩
  have hs := pWords_sep (na + nb) na nb ha.1 hb.1 le_rfl hedge.2 hdw u0 hu0 v0 hv0
  have hgen : ∀ (hA : pWidth na = privTreeWidths[t.val]!) (hB : pWidth nb = privTreeWidths[t.val]!),
      PWSeparated (castWord5 hA u0) (castWord5 hB v0) := by
    intro hA hB
    rw [show hA = hdw.trans hB from Subsingleton.elim _ _, ← castWord5_trans hdw hB]
    exact pwSeparated_castWord5 hB hs
  exact hgen _ _

end WordSemantics

end C9aShannon.PrivateDAG
