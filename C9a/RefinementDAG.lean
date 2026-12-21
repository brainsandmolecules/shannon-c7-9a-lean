module

public import C9a.FactorsProof
public import C9a.FastLookup

@[expose] public section

namespace C9aShannon.RefDAG

open C9aShannon C9aShannon.Factors C9aShannon.DAGData C9aShannon.FastLookup

private lemma nodeSpec_beq_eq {a b : NodeSpec} (h : (a == b) = true) : a = b := by
  cases a with
  | leaf x =>
    cases b with
    | leaf y => exact congrArg NodeSpec.leaf (beq_iff_eq.mp h)
    | prod _ => cases h
  | prod xs =>
    cases b with
    | leaf _ => cases h
    | prod ys => exact congrArg NodeSpec.prod (beq_iff_eq.mp h)

/-!
# Pillar 4a: 176-Node Refinement DAG → Certified `CodedBlock`s (`C9a/RefinementDAG.lean`)

Kernel-verifies all 176 refinement DAG nodes (`dagWidths`, `sepTable`, internal pairwise
separation, exact 4-bucket `dagHist`, and all 9 root maps across the 23 canonical separation
edges), and constructs genuine `CodedBlock seedEven seedOdd w` objects for every DAG node
and every `(width k ∈ 1..9, label ∈ 0..10)` root entry!
-/

/-- Verify all 66 separated leaf pairs grouped by left index `i ∈ 0..17` (only 18 `buildNhdMask` calls!). -/
def checkSepLeafRow (i : ℕ) : Bool :=
  let nhd := buildNhdMask (allLeaves[i]!) 0
  sepLeafPairs.all fun (a, b) =>
    if a == i then decide (b < 18) && ((nhd &&& buildMask (allLeaves[b]!) 0) == 0)
    else true

def checkAllSepLeafPairs : Bool :=
  (sepLeafPairs.all fun (a, b) => decide (a < 18) && decide (b < 18)) &&
  (List.range 18).all checkSepLeafRow

private theorem sep_leaf_pairs_ok : checkAllSepLeafPairs = true := by decide +kernel

/-- Symmetric 18×18 leaf-separation lookup backed by `sep_leaf_pairs_ok`. -/
def leafSepBool (i j : ℕ) : Bool :=
  sepLeafPairs.any fun p => (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i)

theorem leafSepBool_sound {i j : ℕ} (h : leafSepBool i j = true) :
    LeavesSeparated (allLeaves[i]!) (allLeaves[j]!) := by
  unfold leafSepBool at h
  rw [List.any_eq_true] at h
  rcases h with ⟨⟨a, b⟩, hmem, hmatch⟩
  have hchk := sep_leaf_pairs_ok
  unfold checkAllSepLeafPairs at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
  have hab := hchk.1 (a, b) hmem
  have hrow := hchk.2 a (List.mem_range.mpr hab.1)
  unfold checkSepLeafRow at hrow
  have hp := List.all_eq_true.mp hrow (a, b) hmem
  simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  have hsep : LeavesSeparated (allLeaves[a]!) (allLeaves[b]!) :=
    leavesSeparated_of_nhd_disjoint (allDagLeaves_indep ⟨b, hab.2⟩).2.1 hp.2
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmatch
  rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hsep
  · intro y hy x hx; rw [adj5_symm]; exact hsep x hx y hy

/-- Irreducible-after-verification width & node wrappers so dependent `Word5 (dagWidth i)`
    and `dagWords i` never unfold `dagWidthsT` or `dagNodes` during elaboration or linters. -/
def dagWidth (i : ℕ) : ℕ := dagWidthsT.get i
def dagNode (i : ℕ) : NodeSpec := dagNodesT.get i

/-- Reference width: positive index looks up `dagWidth`, negative `-w` has width `w`. -/
def refWidth (r : Int) : ℕ :=
  if r < 0 then (-r).toNat else dagWidth r.toNat

/-- Reference 4-bucket histogram: negative `-w` is wildcard `⟨[], [], [], [(0, 1)]⟩`. -/
def refHist (r : Int) : Hist4Poly :=
  if r < 0 then ⟨[], [], [], [(0, 1)]⟩ else dagHist[r.toNat]!

/-- Bitmask lookup in `sepTable` (returns `false` for negative wildcard references). -/
def pairSepFromTable (a c : Int) : Bool :=
  if a < 0 || c < 0 then false
  else decide (a.toNat < 176) && decide (c.toNat < 176) &&
    (((sepTable[a.toNat]! >>> c.toNat) &&& 1) == 1)

def pairsBounded (bound : ℕ) (ps : List (Int × Int)) : Bool :=
  ps.all fun (a, b) =>
    decide (-9 ≤ a) && decide (a < (bound : Int)) &&
    decide (-9 ≤ b) && decide (b < (bound : Int))

def checkNodeWidthAndHist (idx : ℕ) : Bool :=
  let w := dagWidth idx
  let h := dagHist[idx]!
  match dagNodes[idx]! with
  | NodeSpec.leaf l =>
    decide (l < 18) && (w == 1) && (h == hist4OfCounts (FactorsData.dagLeafHist4[l]!))
  | NodeSpec.prod [] => false
  | NodeSpec.prod ((a0, b0) :: rest) =>
    let okRef (r : Int) : Bool := decide (-9 ≤ r) && decide (r < (idx : Int))
    if !(okRef a0 && okRef b0) then false
    else
      let wL := refWidth a0
      let wR := refWidth b0
      let okAll := ((a0, b0) :: rest).all fun (a, b) =>
        okRef a && okRef b && (refWidth a == wL) && (refWidth b == wR) &&
        decide (0 < refWidth a) && decide (0 < refWidth b)
      let compH := ((a0, b0) :: rest).foldr (fun (a, b) acc =>
        ((refHist a).conv (refHist b)).add acc) ⟨[], [], [], []⟩
      okAll && (w == wL + wR) && decide (1 ≤ w) && decide (w ≤ 9) && (h == compH)

def checkPairsDisjoint : List (Int × Int) → Bool
  | [] => true
  | (a, b) :: rest =>
    rest.all (fun (c, d) => pairSepFromTable a c || pairSepFromTable b d) &&
    checkPairsDisjoint rest

def checkAllNodesValid : Bool :=
  (dagNodes.size == 176) && (dagWidths.size == 176) &&
  (sepTable.size == 176) && (dagHist.size == 176) &&
  (List.range 176).all fun i =>
    checkNodeWidthAndHist i &&
    match dagNodes[i]! with
    | NodeSpec.leaf _ => true
    | NodeSpec.prod ps => checkPairsDisjoint ps

def checkSepCell (i j : ℕ) : Bool :=
  if ((sepTable[i]! >>> j) &&& 1) == 0 then true
  else
    decide (i ≠ j) && (dagWidth i == dagWidth j) &&
    match dagNodes[i]!, dagNodes[j]! with
    | NodeSpec.leaf li, NodeSpec.leaf lj => leafSepBool li lj
    | NodeSpec.prod ps, NodeSpec.prod qs =>
      pairsBounded i ps && pairsBounded j qs &&
      ps.all (fun p => qs.all fun q =>
        (refWidth p.1 == refWidth q.1) && (refWidth p.2 == refWidth q.2) &&
        (pairSepFromTable p.1 q.1 || pairSepFromTable p.2 q.2))
    | _, _ => false

def checkAllSepTable : Bool :=
  (List.range 176).all fun i => (List.range 176).all fun j => checkSepCell i j

def checkRootMaps : Bool :=
  (rootMaps.size == 9) &&
  (List.range 9).all fun k =>
    let (w, mp) := rootMaps[k]!
    (w == k + 1) && (mp.size == 11) &&
    (List.range 11).all (fun lbl => decide (mp[lbl]! < 176) && (dagWidth (mp[lbl]!) == k + 1)) &&
    rootEdges.all fun (a, b) =>
      decide (a < 11) && decide (b < 11) &&
      pairSepFromTable (mp[a]! : Int) (mp[b]! : Int) &&
      pairSepFromTable (mp[b]! : Int) (mp[a]! : Int)

/-- Fast direct-primitive `T8` helpers backed by literal `DAGData.dagNodesT/dagWidthsT/sepTableT`. -/
def fastRefWidth (r : Int) : ℕ :=
  if r < 0 then (-r).toNat else dagWidthsT.get r.toNat

def fastPairSep (a c : Int) : Bool :=
  if a < 0 || c < 0 then false
  else decide (a.toNat < 176) && decide (c.toNat < 176) &&
    fastBit (sepTableT.get a.toNat) c.toNat

def fastCheckSepCell (i j : ℕ) : Bool :=
  decide (i ≠ j) && (dagWidthsT.get i == dagWidthsT.get j) &&
  match dagNodesT.get i, dagNodesT.get j with
  | NodeSpec.leaf li, NodeSpec.leaf lj => leafSepBool li lj
  | NodeSpec.prod ps, NodeSpec.prod qs =>
    pairsBounded i ps && pairsBounded j qs &&
    ps.all (fun p => qs.all fun q =>
      (fastRefWidth p.1 == fastRefWidth q.1) && (fastRefWidth p.2 == fastRefWidth q.2) &&
      (fastPairSep p.1 q.1 || fastPairSep p.2 q.2))
  | _, _ => false

def fastCheckSepTableSlice (lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all fun off =>
    let i := lo + off
    allSetBits 8 (sepTableT.get i) 0 fun j =>
      if Nat.blt j 176 then fastCheckSepCell i j else true

private theorem t8_matches_arrays :
    (List.range 176).all (fun i =>
      (dagNodesT.get i == dagNodes[i]!) &&
      (dagWidthsT.get i == dagWidths[i]!) &&
      (sepTableT.get i == sepTable[i]!)) = true := by decide +kernel

private theorem all_nodes_valid_ok : checkAllNodesValid = true := by decide +kernel
private theorem sep_table_0_ok : fastCheckSepTableSlice 0 88 = true := by decide +kernel
private theorem sep_table_1_ok : fastCheckSepTableSlice 88 176 = true := by decide +kernel
theorem all_root_maps_ok : checkRootMaps = true := by decide +kernel

private lemma dagNodesT_eq {i : ℕ} (hi : i < 176) : dagNodesT.get i = dagNodes[i]! := by
  have h := List.all_eq_true.mp t8_matches_arrays i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true] at h
  exact nodeSpec_beq_eq h.1.1

private lemma dagWidthsT_eq {i : ℕ} (hi : i < 176) : dagWidthsT.get i = dagWidths[i]! := by
  have h := List.all_eq_true.mp t8_matches_arrays i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

private lemma sepTableT_eq {i : ℕ} (hi : i < 176) : sepTableT.get i = sepTable[i]! := by
  have h := List.all_eq_true.mp t8_matches_arrays i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

private lemma fastRefWidth_eq {r : Int} (_hr : r < 176) : fastRefWidth r = refWidth r := by
  unfold fastRefWidth refWidth dagWidth
  split_ifs with h
  · rfl
  · rfl

private lemma fastPairSep_eq (a c : Int) : fastPairSep a c = pairSepFromTable a c := by
  unfold fastPairSep pairSepFromTable
  split_ifs
  · rfl
  · by_cases ha : a.toNat < 176
    · rw [sepTableT_eq ha]
      unfold fastBit
      rfl
    · simp [ha]

private theorem all_sep_table_ok : checkAllSepTable = true := by
  unfold checkAllSepTable
  rw [List.all_eq_true]; intro i hi
  rw [List.all_eq_true]; intro j hj
  have hi' : i < 176 := List.mem_range.mp hi
  have hj' : j < 176 := List.mem_range.mp hj
  have hj8 : j < 2 ^ 8 := by omega
  unfold checkSepCell
  by_cases hbit0 : ((sepTable[i]! >>> j) &&& 1) = 0
  · simp [hbit0]
  · have hbit1 : ((sepTable[i]! >>> j) &&& 1) = 1 := by
      have hle : ((sepTable[i]! >>> j) &&& 1) ≤ 1 := Nat.and_le_right
      omega
    have htb : (sepTableT.get i).testBit j = true := by
      rw [sepTableT_eq hi', ← fastBit_eq_testBit]; unfold fastBit; change Nat.beq ((sepTable[i]! >>> j) &&& 1) 1 = true; rw [hbit1]; rfl
    have hfast : fastCheckSepCell i j = true := by
      have hrow : ∀ (lo hi' : ℕ), lo ≤ i → i < hi' → fastCheckSepTableSlice lo hi' = true →
          fastCheckSepCell i j = true := by
        intro lo hi'' hlo hhi hs
        have hall := List.all_eq_true.mp hs (i - lo) (List.mem_range.mpr (by omega))
        dsimp only at hall
        rw [show lo + (i - lo) = i by omega] at hall
        have hr := allSetBits_sound 8 (sepTableT.get i) 0
          (fun w => if Nat.blt w 176 then fastCheckSepCell i w else true) hall j hj8 htb
        have hblt : Nat.blt j 176 = true := Nat.blt_eq.mpr hj'
        simpa [hblt] using hr
      by_cases h1 : i < 88
      · exact hrow 0 88 (by omega) h1 sep_table_0_ok
      · exact hrow 88 176 (by omega) hi' sep_table_1_ok
    have hneq0 : (((sepTable[i]! >>> j) &&& 1) == 0) = false := beq_false_of_ne hbit0
    simp only [hneq0, Bool.false_eq_true, ↓reduceIte]
    unfold fastCheckSepCell at hfast
    rw [dagNodesT_eq hi', dagNodesT_eq hj'] at hfast
    change (decide (i ≠ j) && (dagWidth i == dagWidth j) && _) = true at hfast
    simp only [Bool.and_eq_true] at hfast ⊢
    refine ⟨hfast.1, ?_⟩
    have hm := hfast.2
    cases hni : dagNodes[i]! <;> cases hnj : dagNodes[j]! <;> simp only [hni, hnj] at hm ⊢
    · exact hm
    · exact hm
    · exact hm
    · simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hm ⊢
      refine ⟨hm.1, fun p hp q hq => ?_⟩
      have hpq := hm.2 p hp q hq
      have hbp := List.all_eq_true.mp hm.1.1 p hp
      have hbq := List.all_eq_true.mp hm.1.2 q hq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbp hbq
      rw [fastRefWidth_eq (by omega), fastRefWidth_eq (by omega),
          fastRefWidth_eq (by omega), fastRefWidth_eq (by omega),
          fastPairSep_eq, fastPairSep_eq] at hpq
      exact hpq

/-- Canonical root-edge test on label indices `a, b : Fin 11`. -/
def isRootEdge (a b : ℕ) : Bool :=
  rootEdges.any fun p => (p.1 == a && p.2 == b) || (p.1 == b && p.2 == a)

/-! ## Explicit Fuel-Indexed Word Semantics (`dagWords`) + 3 Soundness Theorems -/

private lemma dagNode_eq {i : ℕ} (hi : i < 176) : dagNode i = dagNodes[i]! := by
  unfold dagNode; exact dagNodesT_eq hi

attribute [irreducible] dagWidth dagNode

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
      ((refW a ×ˢ refW b).image fun p : Word5 (refWidth a) × Word5 (refWidth b) => castWord5 hw (concatWord5 p.1 p.2)) ∪ acc
    else acc) ∅

/-- Leaf word-set helper taking plain `w : ℕ` so elaboration never unfolds `dagWidths`. -/
noncomputable def leafWordsHelper (w l : ℕ) : Finset (Word5 w) :=
  if h : l < 18 ∧ w = 1 then
    (dagLeafBlock ⟨l, h.1⟩).words.image (castWord5 h.2.symm)
  else ∅

/-- Single fuel-step helper taking plain `w : ℕ` and `spec : NodeSpec` so elaboration never unfolds `dagNodes` or `dagWidths`. -/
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

private lemma node_valid_at (i : ℕ) (hi : i < 176) :
    checkNodeWidthAndHist i = true ∧
    (match dagNodes[i]! with | NodeSpec.leaf _ => true | NodeSpec.prod ps => checkPairsDisjoint ps) = true := by
  have h := all_nodes_valid_ok
  unfold checkAllNodesValid at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 i (List.mem_range.mpr hi)

private lemma prod_node_info {i : ℕ} (hi : i < 176) {ps : List (Int × Int)} (hn : dagNodes[i]! = NodeSpec.prod ps) :
    (∃ wL wR : ℕ, wL + wR = dagWidth i ∧
      ∀ p ∈ ps, -9 ≤ p.1 ∧ p.1 < (i : Int) ∧ -9 ≤ p.2 ∧ p.2 < (i : Int) ∧
        0 < refWidth p.1 ∧ 0 < refWidth p.2 ∧ refWidth p.1 = wL ∧ refWidth p.2 = wR) ∧
    dagHist[i]! = ps.foldr (fun (a, b) acc => ((refHist a).conv (refHist b)).add acc) ⟨[], [], [], []⟩ ∧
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

/-- Stability of `dagWordsFuel`: for any valid node `i < 176` and `f > i`, `dagWordsFuel f i = dagWords i`. -/
private lemma dagWordsFuel_stable :
    ∀ i : ℕ, i < 176 → ∀ f : ℕ, i < f → dagWordsFuel f i = dagWords i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi f hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    unfold dagWords
    simp only [dagWordsFuel, dagNode_eq hi]
    cases hni : dagNodes[i]! with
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

/-- Clean unfolding equation of `dagWords` for valid product nodes `i < 176`. -/
private lemma dagWords_prod_eq {i : ℕ} (hi : i < 176) {ps : List (Int × Int)}
    (hn : dagNodes[i]! = NodeSpec.prod ps) :
    dagWords i =
      ps.foldr (fun (a, b) acc =>
        if hw : refWidth a + refWidth b = dagWidth i then
          ((refWords a ×ˢ refWords b).image fun p : Word5 (refWidth a) × Word5 (refWidth b) => castWord5 hw (concatWord5 p.1 p.2)) ∪ acc
        else acc) ∅ := by
  obtain ⟨_, _, _, hinfo⟩ := (prod_node_info hi hn).1
  unfold dagWords
  simp only [dagWordsFuel, dagNode_eq hi, hn, dagWordsStep, prodFoldStep]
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
          ((refWords a ×ˢ refWords b).image fun p : Word5 (refWidth a) × Word5 (refWidth b) => castWord5 hw (concatWord5 p.1 p.2)) ∪ acc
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
        ((refWords a ×ˢ refWords b).image fun p : Word5 (refWidth a) × Word5 (refWidth b) => castWord5 hw (concatWord5 p.1 p.2)) ∪ acc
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

/-- **Theorem 1 (DAG Separation Soundness)**: Any set bit `(i, j)` in `sepTable` implies
    every word of `dagWords i` separates from every word of `dagWords j`! -/
theorem dagWords_sep :
    ∀ s : ℕ, ∀ i j : ℕ, i < 176 → j < 176 → i + j ≤ s →
      ((sepTable[i]! >>> j) &&& 1) = 1 →
      ∀ (hw : dagWidth i = dagWidth j),
      ∀ u ∈ dagWords i, ∀ v ∈ dagWords j, PWSeparated (castWord5 hw u) v := by
  intro s
  induction s with
  | zero =>
    intro i j hi hj hsum hbit _ _ _ _ _
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    have hcell := List.all_eq_true.mp (List.all_eq_true.mp all_sep_table_ok 0 (List.mem_range.mpr hi)) 0 (List.mem_range.mpr hj)
    unfold checkSepCell at hcell
    rw [hbit] at hcell
    simp only [beq_iff_eq, Nat.one_ne_zero, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcell
    exact absurd rfl hcell.1.1
  | succ s ih =>
    intro i j hi hj hsum hbit hw u hu v hv
    have hcell := List.all_eq_true.mp (List.all_eq_true.mp all_sep_table_ok i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
    unfold checkSepCell at hcell
    rw [hbit] at hcell
    simp only [beq_iff_eq, Nat.one_ne_zero, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcell
    rcases hcell with ⟨⟨_, _⟩, hmatch⟩
    cases hni : dagNodes[i]! with
    | leaf li =>
      cases hnj : dagNodes[j]! with
      | leaf lj =>
        rw [hni, hnj] at hmatch
        have hsep := leafSepBool_sound hmatch
        unfold dagWords at hu hv
        simp only [dagWordsFuel, dagNode_eq hi, dagNode_eq hj, hni, hnj, dagWordsStep, leafWordsHelper] at hu hv
        split_ifs at hu with hli
        · split_ifs at hv with hlj
          · rw [Finset.mem_image] at hu hv
            rcases hu with ⟨u0, hu0, rfl⟩
            rcases hv with ⟨v0, hv0, rfl⟩
            simp only [dagLeafBlock, codedBlockOfRot5, List.mem_toFinset, List.mem_map] at hu0 hv0
            rcases hu0 with ⟨x, hx, rfl⟩
            rcases hv0 with ⟨y, hy, rfl⟩
            rw [castWord5_trans]
            have hcast_eq : hli.2.symm.trans hw = hlj.2.symm := Subsingleton.elim _ _
            rw [hcast_eq]
            apply pwSeparated_castWord5
            rw [pwSeparated_word5Of1_iff, adj5_rot5Nat]
            exact hsep x hx y hy
          · cases hv
        · cases hu
      | prod _ => rw [hni, hnj] at hmatch; simp at hmatch
    | prod ps =>
      cases hnj : dagNodes[j]! with
      | leaf _ => rw [hni, hnj] at hmatch; simp at hmatch
      | prod qs =>
        rw [hni, hnj] at hmatch
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hmatch
        rcases hmatch with ⟨⟨hbi, hbj⟩, hpsqs⟩
        rw [dagWords_prod_eq hi hni] at hu
        rw [dagWords_prod_eq hj hnj] at hv
        rw [mem_foldr_prod_iff] at hu hv
        rcases hu with ⟨⟨a, b⟩, hp, hwp, u1, hu1, u2, hu2, rfl⟩
        rcases hv with ⟨⟨c, d⟩, hq, hwq, v1, hv1, v2, hv2, rfl⟩
        dsimp only at hwp hwq hu1 hu2 hv1 hv2
        have hpair := hpsqs (a, b) hp (c, d) hq
        dsimp only at hpair
        rcases hpair with ⟨⟨hwac, hwbd⟩, hsep_ab⟩
        have hbp : a < (i : Int) ∧ b < (i : Int) := by
          unfold pairsBounded at hbi; rw [List.all_eq_true] at hbi
          have h1 := hbi (a, b) hp
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
          exact ⟨h1.1.1.2, h1.2⟩
        have hbq : c < (j : Int) ∧ d < (j : Int) := by
          unfold pairsBounded at hbj; rw [List.all_eq_true] at hbj
          have h1 := hbj (c, d) hq
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
          exact ⟨h1.1.1.2, h1.2⟩
        rw [castWord5_concat_align2 hwac hwbd hw hwp hwq u1 u2]
        apply pwSeparated_castWord5 hwq
        rcases hsep_ab with hac | hbd
        · apply pwSeparated_concatWord5_left
          unfold pairSepFromTable at hac
          by_cases hneg : a < 0 ∨ c < 0
          · rcases hneg with ha | hc
            · simp [ha] at hac
            · simp [hc] at hac
          · push Not at hneg
            have hcond : (decide (a < 0) || decide (c < 0)) = false := by
              simp [not_lt.mpr hneg.1, not_lt.mpr hneg.2]
            simp only [hcond, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
              decide_eq_true_eq, beq_iff_eq] at hac
            have ha_nl : ¬ a < 0 := not_lt.mpr hneg.1
            have hc_nl : ¬ c < 0 := not_lt.mpr hneg.2
            unfold refWords at hu1 hv1
            simp only [ha_nl, hc_nl, ↓reduceDIte, Finset.mem_image] at hu1 hv1
            rcases hu1 with ⟨u1', hu1', rfl⟩
            rcases hv1 with ⟨v1', hv1', rfl⟩
            have hw' : dagWidth a.toNat = dagWidth c.toNat := by
              have h1 : dagWidth a.toNat = refWidth a := by simp [refWidth, ha_nl]
              have h2 : dagWidth c.toNat = refWidth c := by simp [refWidth, hc_nl]
              omega
            have hsep1 := ih a.toNat c.toNat hac.1.1 hac.1.2 (by omega) hac.2 hw' u1' hu1' v1' hv1'
            rw [castWord5_trans]
            have hce : (by simp [refWidth, ha_nl] : dagWidth a.toNat = refWidth a).trans hwac =
                hw'.trans (by simp [refWidth, hc_nl] : dagWidth c.toNat = refWidth c) := Subsingleton.elim _ _
            rw [hce, ← castWord5_trans hw']
            exact pwSeparated_castWord5 _ hsep1
        · apply pwSeparated_concatWord5_right
          unfold pairSepFromTable at hbd
          by_cases hneg : b < 0 ∨ d < 0
          · rcases hneg with hb | hd
            · simp [hb] at hbd
            · simp [hd] at hbd
          · push Not at hneg
            have hcond : (decide (b < 0) || decide (d < 0)) = false := by
              simp [not_lt.mpr hneg.1, not_lt.mpr hneg.2]
            simp only [hcond, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
              decide_eq_true_eq, beq_iff_eq] at hbd
            have hb_nl : ¬ b < 0 := not_lt.mpr hneg.1
            have hd_nl : ¬ d < 0 := not_lt.mpr hneg.2
            unfold refWords at hu2 hv2
            simp only [hb_nl, hd_nl, ↓reduceDIte, Finset.mem_image] at hu2 hv2
            rcases hu2 with ⟨u2', hu2', rfl⟩
            rcases hv2 with ⟨v2', hv2', rfl⟩
            have hw' : dagWidth b.toNat = dagWidth d.toNat := by
              have h1 : dagWidth b.toNat = refWidth b := by simp [refWidth, hb_nl]
              have h2 : dagWidth d.toNat = refWidth d := by simp [refWidth, hd_nl]
              omega
            have hsep2 := ih b.toNat d.toNat hbd.1.1 hbd.1.2 (by omega) hbd.2 hw' u2' hu2' v2' hv2'
            rw [castWord5_trans]
            have hce : (by simp [refWidth, hb_nl] : dagWidth b.toNat = refWidth b).trans hwbd =
                hw'.trans (by simp [refWidth, hd_nl] : dagWidth d.toNat = refWidth d) := Subsingleton.elim _ _
            rw [hce, ← castWord5_trans hw']
            exact pwSeparated_castWord5 _ hsep2

theorem refWords_sep {a c : Int} (hw : refWidth a = refWidth c)
    (hsep : pairSepFromTable a c = true) :
    ∀ u ∈ refWords a, ∀ v ∈ refWords c, PWSeparated (castWord5 hw u) v := by
  unfold pairSepFromTable at hsep
  by_cases ha_neg : a < 0
  · simp [ha_neg] at hsep
  · by_cases hc_neg : c < 0
    · simp [ha_neg, hc_neg] at hsep
    · simp only [ha_neg, hc_neg, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsep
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
    Every DAG node `i < 176` yields a genuine `CodedBlock seedEven seedOdd (dagWidth i)`
    whose `words = dagWords i` and `hist = dagHist[i]!`! -/
theorem dagWords_coded :
    ∀ i : ℕ, i < 176 →
      IsPartialCode (dagWords i) ∧
      ∀ t : ℝ, 0 < t → ∀ m : Fin 4,
        (∑ u ∈ (dagWords i).filter (fun u => wordContactMask seedEven seedOdd u = m),
            (t⁻¹) ^ (specCount u)) =
        polyEval t (dagHist[i]!.get m) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    obtain ⟨hwh, hdisj⟩ := node_valid_at i hi
    cases hni : dagNodes[i]! with
    | leaf l =>
      unfold checkNodeWidthAndHist at hwh
      dsimp only at hwh
      rw [hni] at hwh
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwh
      rcases hwh with ⟨⟨hl, hw1⟩, hheq⟩
      have hdw : dagWords i = (dagLeafBlock ⟨l, hl⟩).words.image (castWord5 hw1.symm) := by
        unfold dagWords; simp [dagWordsFuel, dagNode_eq hi, dagWordsStep, leafWordsHelper, hni, hl, hw1]
      rw [hdw]
      refine ⟨?_, ?_⟩
      · intro u hu v hv hne
        rw [Finset.mem_image] at hu hv
        rcases hu with ⟨u0, hu0, rfl⟩
        rcases hv with ⟨v0, hv0, rfl⟩
        exact pwSeparated_castWord5 hw1.symm ((dagLeafBlock ⟨l, hl⟩).valid u0 hu0 v0 hv0 fun heq => hne (by subst heq; rfl))
      · intro t ht m
        have hfilt :
            (((dagLeafBlock ⟨l, hl⟩).words.image (castWord5 hw1.symm)).filter
              fun u => wordContactMask seedEven seedOdd u = m) =
            ((dagLeafBlock ⟨l, hl⟩).words.filter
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
        rw [(dagLeafBlock ⟨l, hl⟩).hist_ok t ht m, dagLeafBlock_hist_eq, ← hheq]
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
           dagHist[r.toNat]!,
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
                ((refWords a ×ˢ refWords b).image fun p : Word5 (refWidth a) × Word5 (refWidth b) => castWord5 hw (concatWord5 p.1 p.2)) ∪ acc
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
              ((refWords a ×ˢ refWords b).image fun p : Word5 (refWidth a) × Word5 (refWidth b) => castWord5 hp0_sum (concatWord5 p.1 p.2)) := by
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

/-- Certified `CodedBlock` for any DAG node `i < 176`. -/
noncomputable def dagBlock (i : ℕ) (hi : i < 176) : CodedBlock seedEven seedOdd (dagWidth i) :=
  ⟨dagWords i, (dagWords_coded i hi).1, dagHist[i]!, (dagWords_coded i hi).2⟩

/-- Certified `CodedBlock` for root width `k ∈ Fin 9` (width `k.val + 1`) and label `lbl : Fin 11`. -/
noncomputable def rootBlock (k : Fin 9) (lbl : Fin 11) : CodedBlock seedEven seedOdd (k.val + 1) := by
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
    dagHist[nodeIdx]!,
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

theorem rootBlock_sep (k : Fin 9) (a b : Fin 11) (h : isRootEdge a.val b.val = true) :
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
  simp only [Int.natCast_nonneg, not_lt.mpr, Bool.or_self, ↓reduceIte,
    Int.toNat_natCast, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsep_ab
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
