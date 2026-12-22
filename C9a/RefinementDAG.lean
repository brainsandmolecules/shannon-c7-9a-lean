module

public import C9a.RefDAGCheck0
public import C9a.RefDAGCheck1

@[expose] public section

namespace C9aShannon.RefDAG

open C9aShannon C9aShannon.Factors C9aShannon.DAGData C9aShannon.FastLookup
open C9aShannon.RefDAGCheck C9aShannon.RefDAGSepCheck

/-!
# Pillar 4a: 1,324-Node Public Refinement DAG → Certified `CodedBlock`s (`C9a/RefinementDAG.lean`)

Kernel-verifies all 127 five-dimensional DAG leaves, all 1,324 public refinement DAG nodes
(1,270 base nodes + 54 recursive `J/K` nodes), all 10,333 minimal transitive-closure separation
pairs (`sepTableT`), internal pairwise separation, exact 4-bucket `dagHistT`, and all 9×13
root maps across all 26 separation edges (23 canonical + `JH, JK, VK`).
-/

theorem allDagLeaves_indep (i : Fin 127) : IsIndepSet5 (allLeaves[i.val]!) := by
  have hchk : checkLeafIndep (allLeaves[i.val]!) = true := by
    by_cases h1 : i.val < 32
    · have := List.all_eq_true.mp dagLeaves_indep_0 i.val (List.mem_range.mpr h1)
      simpa using this
    · by_cases h2 : i.val < 64
      · have := List.all_eq_true.mp dagLeaves_indep_1 (i.val - 32) (List.mem_range.mpr (by omega))
        simpa [show 32 + (i.val - 32) = i.val by omega] using this
      · by_cases h3 : i.val < 96
        · have := List.all_eq_true.mp dagLeaves_indep_2 (i.val - 64) (List.mem_range.mpr (by omega))
          simpa [show 64 + (i.val - 64) = i.val by omega] using this
        · have := List.all_eq_true.mp dagLeaves_indep_3 (i.val - 96) (List.mem_range.mpr (by omega))
          simpa [show 96 + (i.val - 96) = i.val by omega] using this
  exact checkLeafIndep_sound hchk

/-- Rotated `CodedBlock` for each of the 127 refinement DAG leaves. -/
noncomputable def dagLeafBlock (i : Fin 127) : CodedBlock seedEven seedOdd 1 :=
  codedBlockOfRot5 (allDagLeaves_indep i)

lemma dagLeafBlock_hist_eq (i : Fin 127) :
    (dagLeafBlock i).hist = hist4OfCounts (dagLeafHist4[i.val]!) := by
  have h := beq_iff_eq.mp (List.all_eq_true.mp dagLeafHist4_ok i.val (List.mem_range.mpr i.isLt))
  simp [dagLeafBlock, codedBlockOfRot5, h]

theorem leafSepBool_sound {i j : ℕ} (h : leafSepBool i j = true) :
    LeavesSeparated (allLeaves[i]!) (allLeaves[j]!) := by
  unfold leafSepBool at h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  rcases h with ⟨⟨hi, hj⟩, hbit⟩
  have hnum : numLeaves = 127 := rfl
  rw [hnum] at hi hj
  have hj7 : j < 2 ^ 7 := by omega
  have htb : (leafSepMaskT.get i).testBit j = true := by rwa [← fastBit_eq_testBit]
  have hrow : ∀ (lo hi' : ℕ), lo ≤ i → i < hi' → checkLeafSepSlice lo hi' = true →
      (Nat.blt j numLeaves && ((buildNhdMask (allLeaves[i]!) 0 &&& leafBitMasks[j]!) == 0)) = true := by
    intro lo hi' hlo hhi hs
    have hall := List.all_eq_true.mp hs (i - lo) (List.mem_range.mpr (by omega))
    dsimp only at hall
    rw [show lo + (i - lo) = i by omega] at hall
    have hr := allSetBits_sound 7 (leafSepMaskT.get i) 0
      (fun w => Nat.blt w numLeaves && ((buildNhdMask (allLeaves[i]!) 0 &&& leafBitMasks[w]!) == 0))
      hall j hj7 htb
    simpa using hr
  have hres : (Nat.blt j numLeaves && ((buildNhdMask (allLeaves[i]!) 0 &&& leafBitMasks[j]!) == 0)) = true := by
    by_cases h1 : i < 32
    · exact hrow 0 32 (by omega) h1 leafSep_ok_0
    · by_cases h2 : i < 64
      · exact hrow 32 64 (by omega) h2 leafSep_ok_1
      · by_cases h3 : i < 96
        · exact hrow 64 96 (by omega) h3 leafSep_ok_2
        · exact hrow 96 127 (by omega) hi leafSep_ok_3
  simp only [Bool.and_eq_true, beq_iff_eq] at hres
  have hdisj : (buildNhdMask (allLeaves[i]!) 0 &&& buildMask (allLeaves[j]!) 0) = 0 := by
    rw [← leafBitMasks_eq ⟨j, hj⟩]; exact hres.2
  exact leavesSeparated_of_nhd_disjoint (allDagLeaves_indep ⟨j, hj⟩).2.1 hdisj

/-- Canonical root-edge test on label indices `a, b : Fin 13` (26 undirected edges). -/
def isRootEdge (a b : ℕ) : Bool :=
  rootEdges.any fun p => (p.1 == a && p.2 == b) || (p.1 == b && p.2 == a)

private lemma fastPairSep_eq_pairSepFromTable (a c : Int) :
    fastPairSep a c = pairSepFromTable a c := rfl

private lemma fastRefWidth_eq_refWidth (r : Int) :
    fastRefWidth r = refWidth r := rfl

private lemma fastLeafSep_eq_leafSepBool (i j : ℕ) :
    fastLeafSep i j = leafSepBool i j := rfl

private lemma fastPairsBounded_eq (bound : ℕ) (ps : List (Int × Int)) :
    fastPairsBounded bound ps = pairsBounded bound ps := rfl

private lemma sepTable_bit_info {i j : ℕ} (hi : i < 1324) (hj : j < 1324)
    (hbit : fastBit (sepTableT.get i) j = true) :
    fastBit (sepTableT.get j) i = true ∧
    (j < i → fastCheckSepCell i j = true) ∧
    (i < j → fastCheckSepCell j i = true) ∧
    i ≠ j := by
  have hslice : ∀ {a b : ℕ}, a < 1324 → b < 1324 → fastBit (sepTableT.get a) b = true →
      fastBit (sepTableT.get b) a = true ∧
      (if Nat.blt b a then fastCheckSepCell a b else Nat.blt a b) = true := by
    intro a b ha hb hba
    have hb11 : b < 2 ^ 11 := by omega
    have htb : (sepTableT.get a).testBit b = true := by rwa [← fastBit_eq_testBit]
    have hrow : ∀ (lo hi' : ℕ), lo ≤ a → a < hi' → fastCheckSepTableSlice lo hi' = true →
        (Nat.blt b numNodes && fastBit (sepTableT.get b) a &&
          (if Nat.blt b a then fastCheckSepCell a b else Nat.blt a b)) = true := by
      intro lo hi' hlo hhi hs
      have hall := List.all_eq_true.mp hs (a - lo) (List.mem_range.mpr (by omega))
      dsimp only at hall
      rw [show lo + (a - lo) = a by omega] at hall
      have hr := allSetBits_sound 11 (sepTableT.get a) 0
        (fun w => Nat.blt w numNodes && fastBit (sepTableT.get w) a &&
          (if Nat.blt w a then fastCheckSepCell a w else Nat.blt a w))
        hall b hb11 htb
      simpa using hr
    have hres : (Nat.blt b numNodes && fastBit (sepTableT.get b) a &&
        (if Nat.blt b a then fastCheckSepCell a b else Nat.blt a b)) = true := by
      by_cases h1 : a < 331
      · exact hrow 0 331 (by omega) h1 sep_table_0_ok
      · by_cases h2 : a < 662
        · exact hrow 331 662 (by omega) h2 sep_table_1_ok
        · by_cases h3 : a < 993
          · exact hrow 662 993 (by omega) h3 sep_table_2_ok
          · exact hrow 993 1324 (by omega) ha sep_table_3_ok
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

private lemma node_valid_at (i : ℕ) (hi : i < 1324) :
    checkNodeWidthAndHist i = true ∧
    (match dagNode i with | NodeSpec.leaf _ => true | NodeSpec.prod ps => checkPairsDisjoint ps) = true := by
  have hrow : ∀ (lo hi' : ℕ), lo ≤ i → i < hi' → checkNodesSlice lo hi' = true →
      checkNodeWidthAndHist i = true ∧
      (match dagNode i with | NodeSpec.leaf _ => true | NodeSpec.prod ps => checkPairsDisjoint ps) = true := by
    intro lo hi' hlo hhi hs
    have hall := List.all_eq_true.mp hs (i - lo) (List.mem_range.mpr (by omega))
    dsimp only at hall
    rw [show lo + (i - lo) = i by omega] at hall
    exact Bool.and_eq_true _ _ |>.mp hall
  by_cases h1 : i < 331
  · exact hrow 0 331 (by omega) h1 nodes_valid_0
  · by_cases h2 : i < 662
    · exact hrow 331 662 (by omega) h2 nodes_valid_1
    · by_cases h3 : i < 993
      · exact hrow 662 993 (by omega) h3 nodes_valid_2
      · exact hrow 993 1324 (by omega) hi nodes_valid_3

/-! ## Explicit Fuel-Indexed Word Semantics (`dagWords`) + 3 Soundness Theorems -/

section WordSemantics

open scoped Classical

def castWord5 {w1 w2 : ℕ} (h : w1 = w2) (u : Word5 w1) : Word5 w2 := h ▸ u

lemma castWord5_inj {w1 w2 : ℕ} (h : w1 = w2) {u v : Word5 w1}
    (heq : castWord5 h u = castWord5 h v) : u = v := by subst h; exact heq

lemma pwSeparated_castWord5 {w1 w2 : ℕ} (h : w1 = w2) {u v : Word5 w1}
    (hs : PWSeparated u v) : PWSeparated (castWord5 h u) (castWord5 h v) := by subst h; exact hs

lemma specCount_castWord5 {w1 w2 : ℕ} (h : w1 = w2) (u : Word5 w1) :
    specCount (castWord5 h u) = specCount u := by subst h; rfl

lemma wordContactMask_castWord5 {w1 w2 : ℕ} (h : w1 = w2) (u : Word5 w1) :
    wordContactMask seedEven seedOdd (castWord5 h u) = wordContactMask seedEven seedOdd u := by
  subst h; rfl

lemma castWord5_trans {w1 w2 w3 : ℕ} (h1 : w1 = w2) (h2 : w2 = w3) (u : Word5 w1) :
    castWord5 h2 (castWord5 h1 u) = castWord5 (h1.trans h2) u := by subst h1; subst h2; rfl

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

/-- Helper for product fold step so `dagWordsFuel` is 1-step structural recursion on `fuel`. -/
noncomputable def prodFoldStep (w : ℕ)
    (step : (j : ℕ) → Finset (Word5 (dagWidth j)))
    (ps : List (Int × Int)) : Finset (Word5 w) :=
  let refW (r : Int) : Finset (Word5 (refWidth r)) :=
    if hneg : r < 0 then {emptyPW (Fin (refWidth r) × Fin 5)}
    else (step r.toNat).image (castWord5 (by simp [refWidth, hneg]))
  ps.foldr (fun (a, b) acc =>
    if hw : refWidth a + refWidth b = w then
      ((refW a ×ˢ refW b).image fun p : Word5 (refWidth a) × Word5 (refWidth b) =>
        castWord5 hw (concatWord5 p.1 p.2)) ∪ acc
    else acc) ∅

/-- Leaf word-set helper taking plain `w : ℕ` so elaboration never unfolds `dagWidthsT`. -/
noncomputable def leafWordsHelper (w l : ℕ) : Finset (Word5 w) :=
  if h : l < 127 ∧ w = 1 then
    (dagLeafBlock ⟨l, h.1⟩).words.image (castWord5 h.2.symm)
  else ∅

/-- Single fuel-step helper taking plain `w : ℕ` and `spec : NodeSpec`. -/
noncomputable def dagWordsStep (w : ℕ) (spec : NodeSpec)
    (step : (j : ℕ) → Finset (Word5 (dagWidth j))) : Finset (Word5 w) :=
  match spec with
  | NodeSpec.leaf l => leafWordsHelper w l
  | NodeSpec.prod ps => prodFoldStep w step ps

/-- Structural fuel-indexed word set of DAG node `i`. -/
noncomputable def dagWordsFuel : ℕ → (i : ℕ) → Finset (Word5 (dagWidth i))
  | 0, _ => ∅
  | fuel + 1, i => dagWordsStep (dagWidth i) (dagNode i) (dagWordsFuel fuel)

/-- Canonical word set of DAG node `i` (using `fuel = i + 1`). -/
noncomputable def dagWords (i : ℕ) : Finset (Word5 (dagWidth i)) :=
  dagWordsFuel (i + 1) i

/-- Canonical word set of reference `r` (negative wildcard or node `r.toNat`). -/
noncomputable def refWords (r : Int) : Finset (Word5 (refWidth r)) :=
  if hneg : r < 0 then {emptyPW (Fin (refWidth r) × Fin 5)}
  else (dagWords r.toNat).image (castWord5 (by simp [refWidth, hneg]))

private lemma prod_node_info {i : ℕ} (hi : i < 1324) {ps : List (Int × Int)}
    (hn : dagNode i = NodeSpec.prod ps) :
    (∃ wL wR : ℕ, wL + wR = dagWidth i ∧
      ∀ p ∈ ps, -9 ≤ p.1 ∧ p.1 < (i : Int) ∧ -9 ≤ p.2 ∧ p.2 < (i : Int) ∧
        0 < refWidth p.1 ∧ 0 < refWidth p.2 ∧ refWidth p.1 = wL ∧ refWidth p.2 = wR) ∧
    dagHistAt i = ps.foldr (fun (a, b) acc => ((refHist a).conv (refHist b)).add acc) ⟨[], [], [], []⟩ ∧
    checkPairsDisjoint ps = true := by
  obtain ⟨hwh, hdisj⟩ := node_valid_at i hi
  rw [hn] at hdisj
  unfold checkNodeWidthAndHist at hwh
  dsimp only at hwh
  rw [hn] at hwh
  cases ps with
  | nil => simp at hwh
  | cons p0 rest =>
    rcases p0 with ⟨a0, b0⟩
    dsimp only at hwh
    split_ifs at hwh with hok0
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hwh
    rcases hwh with ⟨⟨⟨⟨hall, hwsum⟩, _⟩, _⟩, hheq⟩
    refine ⟨⟨refWidth a0, refWidth b0, hwsum.symm, fun p hp => ?_⟩, hheq, hdisj⟩
    rcases hall p hp with ⟨⟨⟨⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, h5⟩, h6⟩, h7⟩, h8⟩
    exact ⟨h1, h2, h3, h4, h7, h8, h5, h6⟩

/-- Stability of `dagWordsFuel`: for any valid node `i < 1324` and `f > i`, `dagWordsFuel f i = dagWords i`. -/
private lemma dagWordsFuel_stable :
    ∀ i : ℕ, i < 1324 → ∀ f : ℕ, i < f → dagWordsFuel f i = dagWords i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi f hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    unfold dagWords
    simp only [dagWordsFuel]
    cases hni : dagNode i with
    | leaf l => simp only [dagWordsStep]
    | prod ps =>
      simp only [dagWordsStep, prodFoldStep]
      obtain ⟨_, _, _, hinfo⟩ := (prod_node_info hi hni).1
      have hfold : ∀ (l : List (Int × Int)),
          (∀ p ∈ l, p.1 < (i : Int) ∧ p.2 < (i : Int)) →
          l.foldr (fun (a, b) acc =>
            if hw : refWidth a + refWidth b = dagWidth i then
              (((if hneg : a < 0 then {emptyPW (Fin (refWidth a) × Fin 5)}
                 else (dagWordsFuel f' a.toNat).image (castWord5 (by simp [refWidth, hneg]))) ×ˢ
                (if hneg : b < 0 then {emptyPW (Fin (refWidth b) × Fin 5)}
                 else (dagWordsFuel f' b.toNat).image (castWord5 (by simp [refWidth, hneg])))).image
                  fun p : Word5 (refWidth a) × Word5 (refWidth b) => castWord5 hw (concatWord5 p.1 p.2)) ∪ acc
            else acc) ∅ =
          l.foldr (fun (a, b) acc =>
            if hw : refWidth a + refWidth b = dagWidth i then
              (((if hneg : a < 0 then {emptyPW (Fin (refWidth a) × Fin 5)}
                 else (dagWordsFuel i a.toNat).image (castWord5 (by simp [refWidth, hneg]))) ×ˢ
                (if hneg : b < 0 then {emptyPW (Fin (refWidth b) × Fin 5)}
                 else (dagWordsFuel i b.toNat).image (castWord5 (by simp [refWidth, hneg])))).image
                  fun p : Word5 (refWidth a) × Word5 (refWidth b) => castWord5 hw (concatWord5 p.1 p.2)) ∪ acc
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
              (if hneg : a < 0 then {emptyPW (Fin (refWidth a) × Fin 5)}
               else (dagWordsFuel f' a.toNat).image (castWord5 (by simp [refWidth, hneg]))) =
              (if hneg : a < 0 then {emptyPW (Fin (refWidth a) × Fin 5)}
               else (dagWordsFuel i a.toNat).image (castWord5 (by simp [refWidth, hneg]))) := by
            split_ifs with hneg
            · rfl
            · have halt : a.toNat < i := by omega
              rw [ih a.toNat halt (by omega) f' (by omega), ih a.toNat halt (by omega) i halt]
          have hb_eq :
              (if hneg : b < 0 then {emptyPW (Fin (refWidth b) × Fin 5)}
               else (dagWordsFuel f' b.toNat).image (castWord5 (by simp [refWidth, hneg]))) =
              (if hneg : b < 0 then {emptyPW (Fin (refWidth b) × Fin 5)}
               else (dagWordsFuel i b.toNat).image (castWord5 (by simp [refWidth, hneg]))) := by
            split_ifs with hneg
            · rfl
            · have hblt : b.toNat < i := by omega
              rw [ih b.toNat hblt (by omega) f' (by omega), ih b.toNat hblt (by omega) i hblt]
          rw [ha_eq, hb_eq]
      exact hfold ps (fun p hp => ⟨(hinfo p hp).2.1, (hinfo p hp).2.2.2.1⟩)

/-- Clean unfolding equation of `dagWords` for valid product nodes `i < 1324`. -/
private lemma dagWords_prod_eq {i : ℕ} (hi : i < 1324) {ps : List (Int × Int)}
    (hn : dagNode i = NodeSpec.prod ps) :
    dagWords i =
      ps.foldr (fun (a, b) acc =>
        if hw : refWidth a + refWidth b = dagWidth i then
          ((refWords a ×ˢ refWords b).image fun p : Word5 (refWidth a) × Word5 (refWidth b) =>
            castWord5 hw (concatWord5 p.1 p.2)) ∪ acc
        else acc) ∅ := by
  obtain ⟨_, _, _, hinfo⟩ := (prod_node_info hi hn).1
  unfold dagWords
  simp only [dagWordsFuel, hn, dagWordsStep, prodFoldStep]
  have hfold : ∀ (l : List (Int × Int)),
      (∀ p ∈ l, p.1 < (i : Int) ∧ p.2 < (i : Int)) →
      l.foldr (fun (a, b) acc =>
        if hw : refWidth a + refWidth b = dagWidth i then
          (((if hneg : a < 0 then {emptyPW (Fin (refWidth a) × Fin 5)}
             else (dagWordsFuel i a.toNat).image (castWord5 (by simp [refWidth, hneg]))) ×ˢ
            (if hneg : b < 0 then {emptyPW (Fin (refWidth b) × Fin 5)}
             else (dagWordsFuel i b.toNat).image (castWord5 (by simp [refWidth, hneg])))).image
              fun p : Word5 (refWidth a) × Word5 (refWidth b) => castWord5 hw (concatWord5 p.1 p.2)) ∪ acc
        else acc) ∅ =
      l.foldr (fun (a, b) acc =>
        if hw : refWidth a + refWidth b = dagWidth i then
          ((refWords a ×ˢ refWords b).image fun p : Word5 (refWidth a) × Word5 (refWidth b) =>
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
      have ha : (if hneg : a < 0 then {emptyPW (Fin (refWidth a) × Fin 5)}
          else (dagWordsFuel i a.toNat).image (castWord5 (by simp [refWidth, hneg]))) = refWords a := by
        unfold refWords; split_ifs with hneg
        · rfl
        · rw [dagWordsFuel_stable a.toNat (by omega) i (by omega)]
      have hb : (if hneg : b < 0 then {emptyPW (Fin (refWidth b) × Fin 5)}
          else (dagWordsFuel i b.toNat).image (castWord5 (by simp [refWidth, hneg]))) = refWords b := by
        unfold refWords; split_ifs with hneg
        · rfl
        · rw [dagWordsFuel_stable b.toNat (by omega) i (by omega)]
      rw [ha, hb]
  exact hfold ps (fun p hp => ⟨(hinfo p hp).2.1, (hinfo p hp).2.2.2.1⟩)

private lemma mem_foldr_prod_iff {w : ℕ} (ps : List (Int × Int)) (x : Word5 w) :
    x ∈ ps.foldr (fun (a, b) acc =>
      if hw : refWidth a + refWidth b = w then
        ((refWords a ×ˢ refWords b).image fun p : Word5 (refWidth a) × Word5 (refWidth b) =>
          castWord5 hw (concatWord5 p.1 p.2)) ∪ acc
      else acc) ∅ ↔
    ∃ p ∈ ps, ∃ hw : refWidth p.1 + refWidth p.2 = w,
      ∃ u ∈ refWords p.1, ∃ v ∈ refWords p.2, x = castWord5 hw (concatWord5 u v) := by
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

/-- **Theorem 1 (DAG Separation Soundness)**: Any set bit `(i, j)` in `sepTableT` implies
    every word of `dagWords i` separates from every word of `dagWords j`! -/
theorem dagWords_sep :
    ∀ s : ℕ, ∀ i j : ℕ, i < 1324 → j < 1324 → i + j ≤ s →
      fastBit (sepTableT.get i) j = true →
      ∀ (hw : dagWidth i = dagWidth j),
      ∀ u ∈ dagWords i, ∀ v ∈ dagWords j, PWSeparated (castWord5 hw u) v := by
  intro s
  induction s with
  | zero =>
    intro i j hi hj hsum hbit _ _ _ _ _
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    exact absurd rfl (sepTable_bit_info hi hj hbit).2.2.2
  | succ s ih =>
    have hcell_sep : ∀ a b : ℕ, a < 1324 → b < 1324 → a + b ≤ s + 1 →
        fastCheckSepCell a b = true →
        ∀ (hw : dagWidth a = dagWidth b),
        ∀ u ∈ dagWords a, ∀ v ∈ dagWords b, PWSeparated (castWord5 hw u) v := by
      intro a b ha hb hsum hcell hw u hu v hv
      unfold fastCheckSepCell at hcell
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcell
      have hmatch := hcell.2
      rw [show dagNodesT.get a = dagNode a from rfl,
          show dagNodesT.get b = dagNode b from rfl] at hmatch
      cases hna : dagNode a with
      | leaf la =>
        cases hnb : dagNode b with
        | leaf lb =>
          rw [hna, hnb] at hmatch
          have hsep := leafSepBool_sound hmatch
          unfold dagWords at hu hv
          simp only [dagWordsFuel, hna, hnb, dagWordsStep, leafWordsHelper] at hu hv
          split_ifs at hu with hla
          · split_ifs at hv with hlb
            · rw [Finset.mem_image] at hu hv
              rcases hu with ⟨u0, hu0, rfl⟩
              rcases hv with ⟨v0, hv0, rfl⟩
              simp only [dagLeafBlock, codedBlockOfRot5, List.mem_toFinset, List.mem_map] at hu0 hv0
              rcases hu0 with ⟨x, hx, rfl⟩
              rcases hv0 with ⟨y, hy, rfl⟩
              rw [castWord5_trans]
              have hcast_eq : hla.2.symm.trans hw = hlb.2.symm := Subsingleton.elim _ _
              rw [hcast_eq]
              apply pwSeparated_castWord5
              rw [pwSeparated_word5Of1_iff, adj5_rot5Nat]
              exact hsep x hx y hy
            · cases hv
          · cases hu
        | prod _ => rw [hna, hnb] at hmatch; simp at hmatch
      | prod ps =>
        cases hnb : dagNode b with
        | leaf _ => rw [hna, hnb] at hmatch; simp at hmatch
        | prod qs =>
          rw [hna, hnb] at hmatch
          simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hmatch
          rcases hmatch with ⟨⟨hba, hbb⟩, hpsqs⟩
          rw [dagWords_prod_eq ha hna] at hu
          rw [dagWords_prod_eq hb hnb] at hv
          rw [mem_foldr_prod_iff] at hu hv
          rcases hu with ⟨⟨p1, p2⟩, hp, hwp, u1, hu1, u2, hu2, rfl⟩
          rcases hv with ⟨⟨q1, q2⟩, hq, hwq, v1, hv1, v2, hv2, rfl⟩
          dsimp only at hwp hwq hu1 hu2 hv1 hv2
          have hpair := hpsqs (p1, p2) hp (q1, q2) hq
          dsimp only at hpair
          rcases hpair with ⟨⟨hwpq1, hwpq2⟩, hsep_ab⟩
          rw [fastRefWidth_eq_refWidth, fastRefWidth_eq_refWidth] at hwpq1
          rw [fastRefWidth_eq_refWidth, fastRefWidth_eq_refWidth] at hwpq2
          have hbp : p1 < (a : Int) ∧ p2 < (a : Int) := by
            unfold fastPairsBounded at hba; rw [List.all_eq_true] at hba
            have h1 := hba (p1, p2) hp
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
            exact ⟨h1.1.1.2, h1.2⟩
          have hbq : q1 < (b : Int) ∧ q2 < (b : Int) := by
            unfold fastPairsBounded at hbb; rw [List.all_eq_true] at hbb
            have h1 := hbb (q1, q2) hq
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
            exact ⟨h1.1.1.2, h1.2⟩
          rw [castWord5_concat_align2 hwpq1 hwpq2 hw hwp hwq u1 u2]
          apply pwSeparated_castWord5 hwq
          rcases hsep_ab with h1 | h2
          · apply pwSeparated_concatWord5_left
            unfold fastPairSep at h1
            by_cases hneg : p1 < 0 ∨ q1 < 0
            · rcases hneg with hn | hn <;> simp [hn] at h1
            · push Not at hneg
              have hcond : (decide (p1 < 0) || decide (q1 < 0)) = false := by
                simp [not_lt.mpr hneg.1, not_lt.mpr hneg.2]
              simp only [hcond, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h1
              have hnum : numNodes = 1324 := rfl
              rw [hnum] at h1
              have hp1_nl : ¬ p1 < 0 := not_lt.mpr hneg.1
              have hq1_nl : ¬ q1 < 0 := not_lt.mpr hneg.2
              unfold refWords at hu1 hv1
              simp only [hp1_nl, hq1_nl, ↓reduceDIte, Finset.mem_image] at hu1 hv1
              rcases hu1 with ⟨u1', hu1', rfl⟩
              rcases hv1 with ⟨v1', hv1', rfl⟩
              have hw' : dagWidth p1.toNat = dagWidth q1.toNat := by
                have e1 : dagWidth p1.toNat = refWidth p1 := by simp [refWidth, hp1_nl]
                have e2 : dagWidth q1.toNat = refWidth q1 := by simp [refWidth, hq1_nl]
                omega
              have hsep1 := ih p1.toNat q1.toNat h1.1.1 h1.1.2 (by omega) h1.2 hw' u1' hu1' v1' hv1'
              rw [castWord5_trans]
              have hce : (by simp [refWidth, hp1_nl] : dagWidth p1.toNat = refWidth p1).trans hwpq1 =
                  hw'.trans (by simp [refWidth, hq1_nl] : dagWidth q1.toNat = refWidth q1) := Subsingleton.elim _ _
              rw [hce, ← castWord5_trans hw']
              exact pwSeparated_castWord5 _ hsep1
          · apply pwSeparated_concatWord5_right
            unfold fastPairSep at h2
            by_cases hneg : p2 < 0 ∨ q2 < 0
            · rcases hneg with hn | hn <;> simp [hn] at h2
            · push Not at hneg
              have hcond : (decide (p2 < 0) || decide (q2 < 0)) = false := by
                simp [not_lt.mpr hneg.1, not_lt.mpr hneg.2]
              simp only [hcond, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h2
              have hnum : numNodes = 1324 := rfl
              rw [hnum] at h2
              have hp2_nl : ¬ p2 < 0 := not_lt.mpr hneg.1
              have hq2_nl : ¬ q2 < 0 := not_lt.mpr hneg.2
              unfold refWords at hu2 hv2
              simp only [hp2_nl, hq2_nl, ↓reduceDIte, Finset.mem_image] at hu2 hv2
              rcases hu2 with ⟨u2', hu2', rfl⟩
              rcases hv2 with ⟨v2', hv2', rfl⟩
              have hw' : dagWidth p2.toNat = dagWidth q2.toNat := by
                have e1 : dagWidth p2.toNat = refWidth p2 := by simp [refWidth, hp2_nl]
                have e2 : dagWidth q2.toNat = refWidth q2 := by simp [refWidth, hq2_nl]
                omega
              have hsep2 := ih p2.toNat q2.toNat h2.1.1 h2.1.2 (by omega) h2.2 hw' u2' hu2' v2' hv2'
              rw [castWord5_trans]
              have hce : (by simp [refWidth, hp2_nl] : dagWidth p2.toNat = refWidth p2).trans hwpq2 =
                  hw'.trans (by simp [refWidth, hq2_nl] : dagWidth q2.toNat = refWidth q2) := Subsingleton.elim _ _
              rw [hce, ← castWord5_trans hw']
              exact pwSeparated_castWord5 _ hsep2
    intro i j hi hj hsum hbit hw u hu v hv
    obtain ⟨_, hlt, hgt, hne⟩ := sepTable_bit_info hi hj hbit
    rcases lt_or_gt_of_ne hne with hij | hji
    · have hsep_ji := hcell_sep j i hj hi (by omega) (hgt hij) hw.symm v hv u hu
      have hsym := pwSeparated_symm hsep_ji
      have hback : castWord5 hw (castWord5 hw.symm v) = v := by
        rw [castWord5_trans]; rfl
      have hcast := pwSeparated_castWord5 hw hsym
      rwa [hback] at hcast
    · exact hcell_sep i j hi hj hsum (hlt hji) hw u hu v hv

theorem refWords_sep {a c : Int} (hw : refWidth a = refWidth c)
    (hsep : pairSepFromTable a c = true) :
    ∀ u ∈ refWords a, ∀ v ∈ refWords c, PWSeparated (castWord5 hw u) v := by
  unfold pairSepFromTable at hsep
  by_cases ha_neg : a < 0
  · simp [ha_neg] at hsep
  · by_cases hc_neg : c < 0
    · simp [ha_neg, hc_neg] at hsep
    · simp only [ha_neg, hc_neg, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, Nat.blt_eq] at hsep
      have hnum : numNodes = 1324 := rfl
      rw [hnum] at hsep
      intro u hu v hv
      unfold refWords at hu hv
      simp only [ha_neg, hc_neg, ↓reduceDIte, Finset.mem_image] at hu hv
      rcases hu with ⟨u', hu', rfl⟩
      rcases hv with ⟨v', hv', rfl⟩
      have hw' : dagWidth a.toNat = dagWidth c.toNat := by
        have h1 : dagWidth a.toNat = refWidth a := by simp [refWidth, ha_neg]
        have h2 : dagWidth c.toNat = refWidth c := by simp [refWidth, hc_neg]
        omega
      have hs := dagWords_sep (a.toNat + c.toNat) a.toNat c.toNat hsep.1.1 hsep.1.2 le_rfl hsep.2 hw' u' hu' v' hv'
      have hgen : ∀ (h1 : dagWidth a.toNat = refWidth a) (h2 : dagWidth c.toNat = refWidth c),
          PWSeparated (castWord5 hw (castWord5 h1 u')) (castWord5 h2 v') := by
        intro h1 h2
        rw [castWord5_trans, show h1.trans hw = hw'.trans h2 from Subsingleton.elim _ _,
          ← castWord5_trans hw' h2]
        exact pwSeparated_castWord5 h2 hs
      exact hgen _ _

/-- **Theorem 2 & 3 (DAG Validity & Exact `Hist4Poly` Histogram)**:
    Every DAG node `i < 1324` yields a genuine `CodedBlock seedEven seedOdd (dagWidth i)`
    whose `words = dagWords i` and `hist = dagHistAt i`! -/
theorem dagWords_coded :
    ∀ i : ℕ, i < 1324 →
      IsPartialCode (dagWords i) ∧
      ∀ t : ℝ, 0 < t → ∀ m : Fin 4,
        (∑ u ∈ (dagWords i).filter (fun u => wordContactMask seedEven seedOdd u = m),
            (t⁻¹) ^ (specCount u)) =
        polyEval t ((dagHistAt i).get m) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    obtain ⟨hwh, hdisj⟩ := node_valid_at i hi
    cases hni : dagNode i with
    | leaf l =>
      unfold checkNodeWidthAndHist at hwh
      dsimp only at hwh
      rw [hni] at hwh
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwh
      rcases hwh with ⟨⟨hl, hw1⟩, hheq⟩
      have hl' : l < 127 := hl
      have hdw : dagWords i = (dagLeafBlock ⟨l, hl'⟩).words.image (castWord5 hw1.symm) := by
        unfold dagWords; simp [dagWordsFuel, dagWordsStep, leafWordsHelper, hni, hl', hw1]
      rw [hdw]
      refine ⟨?_, ?_⟩
      · intro u hu v hv hne
        rw [Finset.mem_image] at hu hv
        rcases hu with ⟨u0, hu0, rfl⟩
        rcases hv with ⟨v0, hv0, rfl⟩
        exact pwSeparated_castWord5 hw1.symm ((dagLeafBlock ⟨l, hl'⟩).valid u0 hu0 v0 hv0 fun heq => hne (by subst heq; rfl))
      · intro t ht m
        have hfilt :
            (((dagLeafBlock ⟨l, hl'⟩).words.image (castWord5 hw1.symm)).filter
              fun u => wordContactMask seedEven seedOdd u = m) =
            ((dagLeafBlock ⟨l, hl'⟩).words.filter
              fun u => wordContactMask seedEven seedOdd u = m).image (castWord5 hw1.symm) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨u0, hu0, rfl⟩, hm⟩
            exact ⟨u0, ⟨hu0, by rwa [wordContactMask_castWord5] at hm⟩, rfl⟩
          · rintro ⟨u0, ⟨hu0, hm⟩, rfl⟩
            exact ⟨⟨u0, hu0, rfl⟩, by rw [wordContactMask_castWord5]; exact hm⟩
        rw [hfilt, Finset.sum_image (fun a _ b _ h => castWord5_inj hw1.symm h)]
        simp_rw [specCount_castWord5]
        rw [(dagLeafBlock ⟨l, hl'⟩).hist_ok t ht m, dagLeafBlock_hist_eq, ← hheq]
    | prod ps =>
      obtain ⟨⟨wL, wR, hwLR, hinfo⟩, hheq, hpd⟩ := prod_node_info hi hni
      let hrefCoded : ∀ r : Int, r < (i : Int) → 0 < refWidth r →
          CodedBlock seedEven seedOdd (refWidth r) := fun r hr hwr =>
        if hneg : r < 0 then
          CodedBlock.wild seedEven seedOdd seedEven_nonempty seedOdd_nonempty hwr
        else
          have hlt : r.toNat < i := by omega
          have hprev := ih r.toNat hlt (by omega)
          have hweq : dagWidth r.toNat = refWidth r := by simp [refWidth, hneg]
          ⟨(dagWords r.toNat).image (castWord5 hweq),
           fun u hu v hv hne => by
             rw [Finset.mem_image] at hu hv
             rcases hu with ⟨u0, hu0, rfl⟩; rcases hv with ⟨v0, hv0, rfl⟩
             exact pwSeparated_castWord5 hweq (hprev.1 u0 hu0 v0 hv0 fun e => hne (by subst e; rfl)),
           dagHistAt r.toNat,
           fun t ht m => by
             have hfilt :
                 (((dagWords r.toNat).image (castWord5 hweq)).filter
                   fun u => wordContactMask seedEven seedOdd u = m) =
                 ((dagWords r.toNat).filter
                   fun u => wordContactMask seedEven seedOdd u = m).image (castWord5 hweq) := by
               ext x; simp only [Finset.mem_filter, Finset.mem_image]
               constructor
               · rintro ⟨⟨u0, hu0, rfl⟩, hm⟩; exact ⟨u0, ⟨hu0, by rwa [wordContactMask_castWord5] at hm⟩, rfl⟩
               · rintro ⟨u0, ⟨hu0, hm⟩, rfl⟩; exact ⟨⟨u0, hu0, rfl⟩, by rw [wordContactMask_castWord5]; exact hm⟩
             rw [hfilt, Finset.sum_image (fun a _ b _ h => castWord5_inj hweq h)]
             simp_rw [specCount_castWord5]
             exact hprev.2 t ht m⟩
      have hrefWords_eq : ∀ r hr hwr, (hrefCoded r hr hwr).words = refWords r := by
        intro r hr hwr; unfold hrefCoded refWords; split_ifs <;> rfl
      have hrefHist_eq : ∀ r hr hwr, (hrefCoded r hr hwr).hist = refHist r := by
        intro r hr hwr; unfold hrefCoded refHist; split_ifs <;> rfl
      have hbuild : ∀ l : List (Int × Int),
          (∀ p ∈ l, p.1 < (i : Int) ∧ p.2 < (i : Int) ∧ 0 < refWidth p.1 ∧ 0 < refWidth p.2 ∧
            refWidth p.1 = wL ∧ refWidth p.2 = wR) →
          checkPairsDisjoint l = true →
          ∃ cb : CodedBlock seedEven seedOdd (dagWidth i),
            cb.words = (l.foldr (fun (a, b) acc =>
              if hw : refWidth a + refWidth b = dagWidth i then
                ((refWords a ×ˢ refWords b).image fun p : Word5 (refWidth a) × Word5 (refWidth b) =>
                  castWord5 hw (concatWord5 p.1 p.2)) ∪ acc
              else acc) ∅) ∧
            cb.hist = l.foldr (fun (a, b) acc => ((refHist a).conv (refHist b)).add acc) ⟨[], [], [], []⟩ := by
        intro l
        induction l with
        | nil =>
          intro _ _
          exact ⟨CodedBlock.empty seedEven seedOdd (dagWidth i), rfl, rfl⟩
        | cons p rest ihl =>
          intro hl hdl
          rcases p with ⟨a, b⟩
          unfold checkPairsDisjoint at hdl
          simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hdl
          have hp0 := hl (a, b) List.mem_cons_self
          dsimp only at hp0
          have hp0_sum : refWidth a + refWidth b = dagWidth i := by omega
          obtain ⟨tail, htw, hth⟩ := ihl (fun q hq => hl q (List.mem_cons_of_mem _ hq)) hdl.2
          let blkA := hrefCoded a hp0.1 hp0.2.2.1
          let blkB := hrefCoded b hp0.2.1 hp0.2.2.2.1
          let prodAB := CodedBlock.prod seedEven seedOdd blkA blkB
          let head : CodedBlock seedEven seedOdd (dagWidth i) :=
            ⟨prodAB.words.image (castWord5 hp0_sum),
             fun u hu v hv hne => by
               rw [Finset.mem_image] at hu hv
               rcases hu with ⟨u0, hu0, rfl⟩; rcases hv with ⟨v0, hv0, rfl⟩
               exact pwSeparated_castWord5 hp0_sum (prodAB.valid u0 hu0 v0 hv0 fun e => hne (by subst e; rfl)),
             prodAB.hist,
             fun t ht m => by
               have hfilt :
                   ((prodAB.words.image (castWord5 hp0_sum)).filter
                     fun u => wordContactMask seedEven seedOdd u = m) =
                   (prodAB.words.filter fun u => wordContactMask seedEven seedOdd u = m).image
                     (castWord5 hp0_sum) := by
                 ext x; simp only [Finset.mem_filter, Finset.mem_image]
                 constructor
                 · rintro ⟨⟨u0, hu0, rfl⟩, hm⟩; exact ⟨u0, ⟨hu0, by rwa [wordContactMask_castWord5] at hm⟩, rfl⟩
                 · rintro ⟨u0, ⟨hu0, hm⟩, rfl⟩; exact ⟨⟨u0, hu0, rfl⟩, by rw [wordContactMask_castWord5]; exact hm⟩
               rw [hfilt, Finset.sum_image (fun x _ y _ h => castWord5_inj hp0_sum h)]
               simp_rw [specCount_castWord5]
               exact prodAB.hist_ok t ht m⟩
          have hhead_w : head.words =
              ((refWords a ×ˢ refWords b).image fun p : Word5 (refWidth a) × Word5 (refWidth b) =>
                castWord5 hp0_sum (concatWord5 p.1 p.2)) := by
            dsimp only [head, prodAB, CodedBlock.prod]
            rw [hrefWords_eq a hp0.1 hp0.2.2.1, hrefWords_eq b hp0.2.1 hp0.2.2.2.1, Finset.image_image]
            rfl
          have hsep_ht : BlockSep seedEven seedOdd head tail := by
            intro u hu v hv
            rw [hhead_w] at hu
            rw [htw, mem_foldr_prod_iff] at hv
            rw [Finset.mem_image] at hu
            rcases hu with ⟨⟨u1, u2⟩, hu12, rfl⟩
            rw [Finset.mem_product] at hu12
            rcases hv with ⟨⟨c, d⟩, hcd, hwcd, v1, hv1, v2, hv2, rfl⟩
            dsimp only at hwcd hv1 hv2
            have hq0 := hl (c, d) (List.mem_cons_of_mem _ hcd)
            dsimp only at hq0
            have hwac : refWidth a = refWidth c := by omega
            have hwbd : refWidth b = refWidth d := by omega
            rw [castWord5_concat_align hwac hwbd hp0_sum hwcd u1 u2]
            apply pwSeparated_castWord5 hwcd
            rcases hdl.1 (c, d) hcd with hac | hbd
            · exact pwSeparated_concatWord5_left (refWords_sep hwac hac u1 hu12.1 v1 hv1)
            · exact pwSeparated_concatWord5_right (refWords_sep hwbd hbd u2 hu12.2 v2 hv2)
          refine ⟨CodedBlock.union seedEven seedOdd head tail hsep_ht, ?_, ?_⟩
          · simp only [CodedBlock.union, List.foldr_cons, hp0_sum, ↓reduceDIte, hhead_w, htw]
          · simp only [CodedBlock.union, List.foldr_cons, hth]
            dsimp only [head, prodAB, CodedBlock.prod]
            rw [hrefHist_eq a hp0.1 hp0.2.2.1, hrefHist_eq b hp0.2.1 hp0.2.2.2.1]
      obtain ⟨cb, hcbw, hcbh⟩ := hbuild ps (fun p hp =>
        have h := hinfo p hp
        ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩) hpd
      rw [dagWords_prod_eq hi hni, ← hcbw, hheq, ← hcbh]
      exact ⟨cb.valid, cb.hist_ok⟩

/-- Certified `CodedBlock` for any DAG node `i < 1324`. -/
noncomputable def dagBlock (i : ℕ) (hi : i < 1324) : CodedBlock seedEven seedOdd (dagWidth i) :=
  ⟨dagWords i, (dagWords_coded i hi).1, dagHistAt i, (dagWords_coded i hi).2⟩

/-- Certified `CodedBlock` for root width `k ∈ Fin 9` (width `k.val + 1`) and label `lbl : Fin 13`. -/
noncomputable def rootBlock (k : Fin 9) (lbl : Fin 13) : CodedBlock seedEven seedOdd (k.val + 1) := by
  have hrm := all_root_maps_ok
  unfold checkRootMaps at hrm
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hrm
  have hk := hrm.2 k.val (List.mem_range.mpr k.isLt)
  have hl := hk.1.2 lbl.val (List.mem_range.mpr lbl.isLt)
  let nodeIdx := (rootMaps[k.val]!).2[lbl.val]!
  exact ⟨(dagWords nodeIdx).image (castWord5 hl.2),
    fun u hu v hv hne => by
      rw [Finset.mem_image] at hu hv
      rcases hu with ⟨u0, hu0, rfl⟩; rcases hv with ⟨v0, hv0, rfl⟩
      exact pwSeparated_castWord5 hl.2 ((dagWords_coded nodeIdx hl.1).1 u0 hu0 v0 hv0 fun e => hne (by subst e; rfl)),
    dagHistAt nodeIdx,
    fun t ht m => by
      have hfilt :
          (((dagWords nodeIdx).image (castWord5 hl.2)).filter
            fun u => wordContactMask seedEven seedOdd u = m) =
          ((dagWords nodeIdx).filter
            fun u => wordContactMask seedEven seedOdd u = m).image (castWord5 hl.2) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨u0, hu0, rfl⟩, hm⟩; exact ⟨u0, ⟨hu0, by rwa [wordContactMask_castWord5] at hm⟩, rfl⟩
        · rintro ⟨u0, ⟨hu0, hm⟩, rfl⟩; exact ⟨⟨u0, hu0, rfl⟩, by rw [wordContactMask_castWord5]; exact hm⟩
      rw [hfilt, Finset.sum_image (fun a _ b _ h => castWord5_inj hl.2 h)]
      simp_rw [specCount_castWord5]
      exact (dagWords_coded nodeIdx hl.1).2 t ht m⟩

theorem rootBlock_sep (k : Fin 9) (a b : Fin 13) (h : isRootEdge a.val b.val = true) :
    BlockSep seedEven seedOdd (rootBlock k a) (rootBlock k b) := by
  have hrm := all_root_maps_ok
  unfold checkRootMaps at hrm
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hrm
  have hk := hrm.2 k.val (List.mem_range.mpr k.isLt)
  have ha := hk.1.2 a.val (List.mem_range.mpr a.isLt)
  have hb := hk.1.2 b.val (List.mem_range.mpr b.isLt)
  let na := (rootMaps[k.val]!).2[a.val]!
  let nb := (rootMaps[k.val]!).2[b.val]!
  have hsep_ab : pairSepFromTable (na : Int) (nb : Int) = true := by
    unfold isRootEdge at h
    rw [List.any_eq_true] at h
    rcases h with ⟨⟨x, y⟩, hxy, hmatch⟩
    have hedge := hk.2 (x, y) hxy
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hedge.1.2
    · exact hedge.2
  have hdw : dagWidth na = dagWidth nb := by
    dsimp only [na, nb]; rw [ha.2, hb.2]
  unfold pairSepFromTable at hsep_ab
  have hna_nn : ¬ ((na : Int) < 0) := Int.not_lt.mpr (Int.natCast_nonneg na)
  have hnb_nn : ¬ ((nb : Int) < 0) := Int.not_lt.mpr (Int.natCast_nonneg nb)
  simp only [hna_nn, hnb_nn, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    Int.toNat_natCast, Bool.and_eq_true, Nat.blt_eq] at hsep_ab
  intro u hu v hv
  simp only [rootBlock] at hu hv
  rw [Finset.mem_image] at hu hv
  rcases hu with ⟨u0, hu0, rfl⟩
  rcases hv with ⟨v0, hv0, rfl⟩
  have hs := dagWords_sep (na + nb) na nb ha.1 hb.1 le_rfl hsep_ab.2 hdw u0 hu0 v0 hv0
  have hgen : ∀ (hA : dagWidth na = k.val + 1) (hB : dagWidth nb = k.val + 1),
      PWSeparated (castWord5 hA u0) (castWord5 hB v0) := by
    intro hA hB
    rw [show hA = hdw.trans hB from Subsingleton.elim _ _, ← castWord5_trans hdw hB]
    exact pwSeparated_castWord5 hB hs
  exact hgen _ _

end WordSemantics

end C9aShannon.RefDAG
