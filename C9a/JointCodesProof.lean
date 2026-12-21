module

public import C9a.RefinementDAG
public import C9a.Side9Proof
public import C9a.JointData

@[expose] public section

namespace C9aShannon.JointCodes

open C9aShannon C9aShannon.Factors C9aShannon.Side9 C9aShannon.RefDAG C9aShannon.JointData

/-!
# Pillar 4b: 14 Private Trees & 92 Certified Joint Codes (`C9a/JointCodesProof.lean`)

Constructs and kernel-verifies:
1. All 14 private trees (`privTrees[0..13]`, widths `≤ 13 ≤ 15`) with certified `CodedBlock`s,
   separation matrices, and total polynomials.
2. Ordinary unrotated powers `seedXPow m` (`(N ∪ (A ∪ D))^m`, widths `1, 2, 3, 4, 6`).
3. All 92 joint shapes (`15` singletons, `29` length-3, `40` length-4 `last_free`, `8` length-4
   `last_mark`) as pairwise-separated finite `ShapeWord` codes with exact role-profile polynomials.
4. Direct disjoint embeddings into `CopyCoord` (for both `closed` codes `P/Q(2), P/Q(3)`) and
   `JointWord` (for all 59 ordinary request policies + 46 coupled right policies)!
-/

/-! ## 1. Helper Lemmas for `Hist4Poly.total` & Unrotated `seedXBlock` -/

lemma polyEval_hist4_total (t : ℝ) (h : Hist4Poly) :
    polyEval t h.total =
      polyEval t h.m0 + polyEval t h.m1 + polyEval t h.m2 + polyEval t h.m3 := by
  unfold Hist4Poly.total Hist4Poly.roleP Hist4Poly.roleQ
  simp only [polyEval_add]; ring

lemma polyEval_hist4_conv_total (t : ℝ) (a b : Hist4Poly) :
    polyEval t (a.conv b).total = polyEval t a.total * polyEval t b.total := by
  rw [polyEval_hist4_total, polyEval_hist4_total, polyEval_hist4_total]
  unfold Hist4Poly.conv
  simp only [polyEval_sum, polyEval_add, polyEval_mul, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  ring

lemma polyEval_hist4_add_total (t : ℝ) (a b : Hist4Poly) :
    polyEval t (a.add b).total = polyEval t a.total + polyEval t b.total := by
  rw [polyEval_hist4_total, polyEval_hist4_total, polyEval_hist4_total]
  unfold Hist4Poly.add
  simp only [polyEval_add]; ring

/-- Unrotated width-1 `CodedBlock` from any `IsIndepSet5 pts` (for `seedX = N ∪ A ∪ D`). -/
def computeHist4Raw (pts : List ℕ) : ℕ × ℕ × ℕ × ℕ :=
  pts.foldl (fun acc x =>
    match pointMaskNat x with
    | 0 => (acc.1 + 1, acc.2.1, acc.2.2.1, acc.2.2.2)
    | 1 => (acc.1, acc.2.1 + 1, acc.2.2.1, acc.2.2.2)
    | 2 => (acc.1, acc.2.1, acc.2.2.1 + 1, acc.2.2.2)
    | _ => (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2 + 1)) (0, 0, 0, 0)

private lemma computeHist4Raw_count (pts : List ℕ) :
    let h := computeHist4Raw pts
    h.1 = pts.countP (fun x => pointMaskNat x == 0) ∧
    h.2.1 = pts.countP (fun x => pointMaskNat x == 1) ∧
    h.2.2.1 = pts.countP (fun x => pointMaskNat x == 2) ∧
    h.2.2.2 = pts.countP (fun x => pointMaskNat x == 3) := by
  have hbound : ∀ x, pointMaskNat x ≤ 3 := by intro x; unfold pointMaskNat; split_ifs <;> omega
  have hgen : ∀ (l : List ℕ) (a0 a1 a2 a3 : ℕ),
      let r := l.foldl (fun acc x =>
        match pointMaskNat x with
        | 0 => (acc.1 + 1, acc.2.1, acc.2.2.1, acc.2.2.2)
        | 1 => (acc.1, acc.2.1 + 1, acc.2.2.1, acc.2.2.2)
        | 2 => (acc.1, acc.2.1, acc.2.2.1 + 1, acc.2.2.2)
        | _ => (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2 + 1)) (a0, a1, a2, a3)
      r.1 = a0 + l.countP (fun x => pointMaskNat x == 0) ∧
      r.2.1 = a1 + l.countP (fun x => pointMaskNat x == 1) ∧
      r.2.2.1 = a2 + l.countP (fun x => pointMaskNat x == 2) ∧
      r.2.2.2 = a3 + l.countP (fun x => pointMaskNat x == 3) := by
    intro l
    induction l with
    | nil => intro a0 a1 a2 a3; simp
    | cons x xs ih =>
      intro a0 a1 a2 a3
      simp only [List.foldl_cons, List.countP_cons]
      have hx := hbound x
      rcases hm : pointMaskNat x with _ | _ | _ | _ | k
      · have := ih (a0 + 1) a1 a2 a3; simpa [hm, Nat.add_assoc, Nat.add_comm] using this
      · have := ih a0 (a1 + 1) a2 a3; simpa [hm, Nat.add_assoc, Nat.add_comm] using this
      · have := ih a0 a1 (a2 + 1) a3; simpa [hm, Nat.add_assoc, Nat.add_comm] using this
      · have := ih a0 a1 a2 (a3 + 1); simpa [hm, Nat.add_assoc, Nat.add_comm] using this
      · omega
  simpa [computeHist4Raw] using hgen pts 0 0 0 0

noncomputable def codedBlockRaw {pts : List ℕ} (h : IsIndepSet5 pts) :
    CodedBlock seedEven seedOdd 1 where
  words := (pts.map word5Of1).toFinset
  valid := by
    intro u hu v hv hne
    rw [List.mem_toFinset, List.mem_map] at hu hv
    rcases hu with ⟨x, hx, rfl⟩; rcases hv with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun heq => hne (by subst heq; rfl)
    rw [pwSeparated_word5Of1_iff]
    have hord : ∀ l : List ℕ, l.Pairwise (fun a b => a < b ∧ adj5 a b = false) →
        ∀ a ∈ l, ∀ b ∈ l, a ≠ b → adj5 a b = false := by
      intro l hl
      induction hl with
      | nil => intro _ ha; cases ha
      | @cons p ps hp _ ih =>
        intro a ha b hb hab
        cases ha with
        | head => cases hb with | head => exact absurd rfl hab | tail _ hb' => exact (hp b hb').2
        | tail _ ha' =>
          cases hb with
          | head => rw [adj5_symm]; exact (hp a ha').2
          | tail _ hb' => exact ih a ha' b hb' hab
    exact hord pts h.2.2 x hx y hy hxy
  hist := hist4OfCounts (computeHist4Raw pts)
  hist_ok := by
    open scoped Classical in
    intro t _ m
    have hnodup : pts.Nodup := by
      rw [List.nodup_iff_pairwise_ne]
      exact h.2.2.imp fun hxy => Nat.ne_of_lt hxy.1
    have hinj : ∀ x ∈ pts, ∀ y ∈ pts, word5Of1 x = word5Of1 y → x = y := by
      intro x hx y hy hEq
      apply decode5_inj (h.2.1 x hx) (h.2.1 y hy)
      funext j
      have := congrFun hEq (⟨0, by omega⟩, j)
      simpa [word5Of1] using this
    have hsum_eq :
        (∑ u ∈ ((pts.map word5Of1).toFinset.filter
            fun u => wordContactMask seedEven seedOdd u = m), (t⁻¹) ^ specCount u) =
        ((pts.countP fun x => pointMaskNat x == m.val : ℕ) : ℝ) * (t⁻¹) ^ 5 := by
      have hsc : ∀ u ∈ ((pts.map word5Of1).toFinset.filter
            fun u => wordContactMask seedEven seedOdd u = m), (t⁻¹) ^ specCount u = (t⁻¹) ^ 5 := by
        intro u hu
        rw [Finset.mem_filter, List.mem_toFinset, List.mem_map] at hu
        rcases hu.1 with ⟨x, _, rfl⟩; rw [specCount_word5Of1]
      rw [Finset.sum_congr rfl hsc, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hfilt_eq :
          ((pts.map word5Of1).toFinset.filter fun u => wordContactMask seedEven seedOdd u = m) =
          ((pts.filter fun x => pointMaskNat x == m.val).map word5Of1).toFinset := by
        ext u
        simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hm⟩
          refine ⟨x, ⟨hx, ?_⟩, rfl⟩
          rw [← wordContactMask_word5Of1 (h.2.1 x hx), hm]
        · rintro ⟨x, ⟨hx, hm⟩, rfl⟩
          refine ⟨⟨x, hx, rfl⟩, ?_⟩
          apply Fin.ext; rw [wordContactMask_word5Of1 (h.2.1 x hx), hm]
      rw [hfilt_eq]
      have hnodup_f : ((pts.filter fun x => pointMaskNat x == m.val).map word5Of1).Nodup := by
        rw [List.nodup_map_iff_inj_on (hnodup.filter _)]
        intro x hx y hy; exact hinj x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1
      rw [List.toFinset_card_of_nodup hnodup_f, List.length_map, List.countP_eq_length_filter]
    rw [hsum_eq]
    have hc := computeHist4Raw_count pts
    fin_cases m <;> simp only [hist4OfCounts, Hist4Poly.get]
    · rw [← hc.1]; split_ifs with h0
      · simp [polyEval, beq_iff_eq.mp h0]
      · simp [polyEval]
    · rw [← hc.2.1]; split_ifs with h0
      · simp [polyEval, beq_iff_eq.mp h0]
      · simp [polyEval]
    · rw [← hc.2.2.1]; split_ifs with h0
      · simp [polyEval, beq_iff_eq.mp h0]
      · simp [polyEval]
    · rw [← hc.2.2.2]; split_ifs with h0
      · simp [polyEval, beq_iff_eq.mp h0]
      · simp [polyEval]

/-- Unrotated seed block `factor_k` (`k : Fin 7`). -/
noncomputable def rawSeedBlock (k : Fin 7) : CodedBlock seedEven seedOdd 1 :=
  codedBlockRaw (allFactors_indep ⟨k.val, by omega⟩)

theorem rawSeed_123_sep :
    factorSepBool 1 2 = true ∧ factorSepBool 1 3 = true ∧ factorSepBool 2 3 = true := by
  decide +kernel

private theorem rawSeed_123_hist :
    computeHist4Raw FactorsData.factor_1 = (0, 322, 0, 0) ∧
    computeHist4Raw FactorsData.factor_2 = (0, 0, 19, 0) ∧
    computeHist4Raw FactorsData.factor_3 = (0, 0, 26, 0) := by
  decide +kernel

lemma rawSeedBlock_sep {i j : Fin 7} (h : factorSepBool i.val j.val = true) :
    BlockSep seedEven seedOdd (rawSeedBlock i) (rawSeedBlock j) := by
  have hsep := factorSepBool_sound h
  intro u hu v hv
  simp only [rawSeedBlock, codedBlockRaw, List.mem_toFinset, List.mem_map] at hu hv
  rcases hu with ⟨x, hx, rfl⟩; rcases hv with ⟨y, hy, rfl⟩
  rw [pwSeparated_word5Of1_iff]
  exact hsep x hx y hy

/-- Ordinary 5D seed `X = N ∪ (A ∪ D)` (`322` even + `45` odd = `367` words). -/
noncomputable def seedXBlock : CodedBlock seedEven seedOdd 1 :=
  CodedBlock.union seedEven seedOdd (rawSeedBlock ⟨1, by omega⟩)
    (CodedBlock.union seedEven seedOdd (rawSeedBlock ⟨2, by omega⟩) (rawSeedBlock ⟨3, by omega⟩)
      (rawSeedBlock_sep rawSeed_123_sep.2.2))
    (fun u hu v hv => by
      open scoped Classical in
      simp only [CodedBlock.union, Finset.mem_union] at hv
      rcases hv with hv2 | hv3
      · exact rawSeedBlock_sep rawSeed_123_sep.1 u hu v hv2
      · exact rawSeedBlock_sep rawSeed_123_sep.2.1 u hu v hv3)

private lemma rawSeedBlock_hist (k : Fin 7) :
    (rawSeedBlock k).hist = hist4OfCounts (computeHist4Raw FactorsData.allFactors[k.val]!) := rfl

lemma seedXBlock_hist : seedXBlock.hist = ⟨[], [(1, 322)], [(1, 45)], []⟩ := by
  change ((rawSeedBlock ⟨1, by omega⟩).hist).add
    (((rawSeedBlock ⟨2, by omega⟩).hist).add (rawSeedBlock ⟨3, by omega⟩).hist) = _
  rw [rawSeedBlock_hist, rawSeedBlock_hist, rawSeedBlock_hist]
  have hf1 : FactorsData.allFactors[1]! = FactorsData.factor_1 := by
    rw [getElem!_pos FactorsData.allFactors 1 (by decide)]; rfl
  have hf2 : FactorsData.allFactors[2]! = FactorsData.factor_2 := by
    rw [getElem!_pos FactorsData.allFactors 2 (by decide)]; rfl
  have hf3 : FactorsData.allFactors[3]! = FactorsData.factor_3 := by
    rw [getElem!_pos FactorsData.allFactors 3 (by decide)]; rfl
  rw [hf1, hf2, hf3, rawSeed_123_hist.1, rawSeed_123_hist.2.1, rawSeed_123_hist.2.2]
  decide

/-- `m`-fold Cartesian power `X^m` (`m ≥ 1`) for ordinary singleton codes `1, 11..18`. -/
noncomputable def seedXPowAux : (k : ℕ) → CodedBlock seedEven seedOdd (k + 1)
  | 0 => seedXBlock
  | k + 1 => CodedBlock.prod seedEven seedOdd (seedXPowAux k) seedXBlock

noncomputable def seedXPow : (m : ℕ) → 0 < m → CodedBlock seedEven seedOdd m
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | m + 1, _ => seedXPowAux m

def seedXPowHist : ℕ → Hist4Poly
  | 0 => ⟨[], [(0, 1)], [], []⟩
  | 1 => ⟨[], [(1, 322)], [(1, 45)], []⟩
  | m + 2 => (seedXPowHist (m + 1)).conv ⟨[], [(1, 322)], [(1, 45)], []⟩

lemma seedXPow_hist (m : ℕ) (hm : 0 < m) : (seedXPow m hm).hist = seedXPowHist m := by
  match m with
  | 0 => omega
  | 1 => exact seedXBlock_hist
  | m + 2 =>
    change ((seedXPow (m + 1) (Nat.succ_pos _)).hist).conv seedXBlock.hist = _
    rw [seedXPow_hist (m + 1) (Nat.succ_pos _), seedXBlock_hist]
    rfl

/-! ## 2. 14 Certified Private Trees (`privTrees[0..13]`, widths `≤ 13 ≤ 15`) -/

instance : Inhabited PrivTree := ⟨.a⟩

def privWidth : PrivTree → ℕ
  | .a => 1
  | .b => 1
  | .node l r => privWidth l + privWidth r

lemma privWidth_pos (t : PrivTree) : 0 < privWidth t := by
  induction t with
  | a => decide
  | b => decide
  | node l r ihl ihr => simp only [privWidth]; omega

/-- 11-row separation bitmask matrix for a `PrivTree` (`bit j` of row `i` = separated). -/
def rootEdgeMat : Array ℕ :=
  (List.range 11).foldl (fun acc i =>
    let row := (List.range 11).foldl (fun m j => if isRootEdge i j then m ||| (1 <<< j) else m) 0
    acc.push row) #[]

def flipEdgeMat : Array ℕ :=
  (List.range 11).foldl (fun acc i =>
    let fi := flipLbl[i]!
    let row := (List.range 11).foldl (fun m j =>
      if isRootEdge fi (flipLbl[j]!) then m ||| (1 <<< j) else m) 0
    acc.push row) #[]

def edgeBit (mat : Array ℕ) (i j : ℕ) : Bool :=
  ((mat[i]! >>> j) &&& 1) == 1

def pairApart (ml mr : Array ℕ) (p q : Option ℕ × ℕ) : Bool :=
  (match p.1, q.1 with | some a, some c => edgeBit ml a c | _, _ => false) ||
  edgeBit mr p.2 q.2

def privEdgeMat : PrivTree → Array ℕ
  | .a => rootEdgeMat
  | .b => flipEdgeMat
  | .node l r =>
    let ml := privEdgeMat l
    let mr := privEdgeMat r
    (List.range 11).foldl (fun acc i =>
      let row := (List.range 11).foldl (fun m j =>
        let ok := (binRules[i]!).all fun p => (binRules[j]!).all fun q => pairApart ml mr p q
        if ok then m ||| (1 <<< j) else m) 0
      acc.push row) #[]

def checkBinRuleList (ml mr : Array ℕ) : List (Option ℕ × ℕ) → Bool
  | [] => true
  | p :: rest => rest.all (fun q => pairApart ml mr p q) && checkBinRuleList ml mr rest

def checkPrivTree : PrivTree → Bool
  | .a => true
  | .b => true
  | .node l r =>
    decide (privWidth l + privWidth r ≤ 15) &&
    checkPrivTree l && checkPrivTree r &&
    let ml := privEdgeMat l
    let mr := privEdgeMat r
    (List.range 11).all fun i => checkBinRuleList ml mr (binRules[i]!)

/-- Total polynomial array (11 entries) for a `PrivTree`, matching `CodedBlock.hist.total`. -/
def root1Totals : Array Poly :=
  (List.range 11).foldl (fun acc i =>
    acc.push (DAGData.dagHist[(DAGData.rootMaps[0]!).2[i]!]!).total) #[]

def privTotals : PrivTree → Array Poly
  | .a => root1Totals
  | .b => (List.range 11).foldl (fun acc i => acc.push (root1Totals[flipLbl[i]!]!)) #[]
  | .node l r =>
    let tl := privTotals l
    let tr := privTotals r
    (List.range 11).foldl (fun acc i =>
      let p := (binRules[i]!).foldr (fun (lo, ri) cur =>
        let pl := match lo with | none => [(0, 1)] | some a => tl[a]!
        polyAdd (polyMul pl (tr[ri]!)) cur) []
      acc.push p) #[]

theorem all_14_privTrees_ok :
    (privTrees.size == 14) && ((List.range 14).all fun i => checkPrivTree (privTrees[i]!)) = true := by decide +kernel

private theorem flipLbl_bounds :
    (flipLbl.size == 11) && (List.range 11).all (fun i => decide (flipLbl[i]! < 11)) = true := by
  decide +kernel

private theorem binRules_bounds :
    (binRules.size == 11) &&
    (List.range 11).all (fun i =>
      (binRules[i]!).all fun (lo, ri) =>
        (match lo with | none => true | some a => decide (a < 11)) && decide (ri < 11)) = true := by
  decide +kernel

private theorem rootEdgeMat_spec :
    ∀ a b : Fin 11, edgeBit rootEdgeMat a.val b.val = isRootEdge a.val b.val := by decide +kernel

private theorem flipEdgeMat_spec :
    ∀ a b : Fin 11, edgeBit flipEdgeMat a.val b.val = isRootEdge (flipLbl[a.val]!) (flipLbl[b.val]!) := by
  decide +kernel

private theorem root1Totals_spec :
    ∀ a : Fin 11, root1Totals[a.val]! = (DAGData.dagHist[(DAGData.rootMaps[0]!).2[a.val]!]!).total := by
  decide +kernel

private lemma foldl_push_getElem! {α : Type*} [Inhabited α] (f : ℕ → α) (n k : ℕ) (hk : k < n) :
    ((List.range n).foldl (fun acc i => acc.push (f i)) #[])[k]! = f k := by
  induction n with
  | zero => omega
  | succ m ihm =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hsz : ((List.range m).foldl (fun acc i => acc.push (f i)) #[]).size = m := by
      clear ihm hk k
      induction m with
      | zero => rfl
      | succ m' ih' => simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Array.size_push, ih']
    by_cases hkm : k = m
    · subst hkm
      rw [getElem!_pos _ _ (by rw [Array.size_push, hsz]; omega)]
      simp
    · have hlt : k < m := by omega
      rw [getElem!_pos _ _ (by rw [Array.size_push, hsz]; omega),
          Array.getElem_push_lt (by rw [hsz]; exact hlt)]
      have hprev := ihm hlt
      rw [getElem!_pos _ _ (by rw [hsz]; exact hlt)] at hprev
      exact hprev

/-- Constructive certified `CodedBlock` for every private tree `t` and every label `lbl : Fin 11`,
    together with exact `total` polynomial valuation and `privEdgeMat` separation soundness! -/
theorem privTree_blocks :
    ∀ t : PrivTree, checkPrivTree t = true →
      ∃ blk : Fin 11 → CodedBlock seedEven seedOdd (privWidth t),
        (∀ lbl : Fin 11, ∀ r : ℝ, 0 < r →
          polyEval r (blk lbl).hist.total = polyEval r ((privTotals t)[lbl.val]!)) ∧
        (∀ a b : Fin 11, edgeBit (privEdgeMat t) a.val b.val = true →
          BlockSep seedEven seedOdd (blk a) (blk b)) := by
  intro t
  induction t with
  | a =>
    intro _
    refine ⟨fun lbl => rootBlock ⟨0, by omega⟩ lbl, ?_, ?_⟩
    · intro lbl r _
      dsimp only [privTotals]
      rw [root1Totals_spec lbl]
      rfl
    · intro a b hab
      dsimp only [privEdgeMat] at hab
      rw [rootEdgeMat_spec] at hab
      exact rootBlock_sep ⟨0, by omega⟩ a b hab
  | b =>
    intro _
    have hfl : ∀ i : Fin 11, flipLbl[i.val]! < 11 := fun i => by
      have h := flipLbl_bounds; simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
      exact h.2 i.val (List.mem_range.mpr i.isLt)
    refine ⟨fun lbl => rootBlock ⟨0, by omega⟩ ⟨flipLbl[lbl.val]!, hfl lbl⟩, ?_, ?_⟩
    · intro lbl r _
      dsimp only [privTotals]
      rw [foldl_push_getElem! (fun i => root1Totals[flipLbl[i]!]!) 11 lbl.val lbl.isLt,
          root1Totals_spec ⟨flipLbl[lbl.val]!, hfl lbl⟩]
      rfl
    · intro a b hab
      dsimp only [privEdgeMat] at hab
      rw [flipEdgeMat_spec] at hab
      exact rootBlock_sep ⟨0, by omega⟩ ⟨flipLbl[a.val]!, hfl a⟩ ⟨flipLbl[b.val]!, hfl b⟩ hab
  | node l r ihl ihr =>
    intro hchk
    unfold checkPrivTree at hchk
    simp only [Bool.and_eq_true, List.all_eq_true] at hchk
    rcases hchk with ⟨⟨⟨_, hl⟩, hr⟩, hrules⟩
    obtain ⟨blkL, htotL, hsepL⟩ := ihl hl
    obtain ⟨blkR, htotR, hsepR⟩ := ihr hr
    have hbb : ∀ i : Fin 11, ∀ p ∈ binRules[i.val]!,
        (match p.1 with | none => True | some a => a < 11) ∧ p.2 < 11 := by
      intro i p hp
      have hb := binRules_bounds
      simp only [Bool.and_eq_true] at hb
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp hb.2 i.val (List.mem_range.mpr i.isLt)) p hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      refine ⟨?_, h1.2⟩
      cases hp1 : p.1 with
      | none => trivial
      | some a => rw [hp1] at h1; exact decide_eq_true_eq.mp h1.1
    let mkPair (p : Option ℕ × ℕ) (hp : (match p.1 with | none => True | some a => a < 11) ∧ p.2 < 11) :
        CodedBlock seedEven seedOdd (privWidth l + privWidth r) :=
      let bL : CodedBlock seedEven seedOdd (privWidth l) :=
        match h1 : p.1 with
        | none => CodedBlock.wild seedEven seedOdd seedEven_nonempty seedOdd_nonempty (privWidth_pos l)
        | some a => blkL ⟨a, by rw [h1] at hp; exact hp.1⟩
      CodedBlock.prod seedEven seedOdd bL (blkR ⟨p.2, hp.2⟩)
    have hpair_sep : ∀ p q hp hq,
        pairApart (privEdgeMat l) (privEdgeMat r) p q = true →
        BlockSep seedEven seedOdd (mkPair p hp) (mkPair q hq) := by
      rintro ⟨p1, p2⟩ ⟨q1, q2⟩ hp hq hap
      unfold pairApart at hap
      simp only [Bool.or_eq_true] at hap
      intro x hx y hy
      open scoped Classical in
      simp only [mkPair, CodedBlock.prod, Finset.mem_image, Finset.mem_product] at hx hy
      rcases hx with ⟨⟨u1, v1⟩, ⟨hu1, hv1⟩, rfl⟩
      rcases hy with ⟨⟨u2, v2⟩, ⟨hu2, hv2⟩, rfl⟩
      rcases hap with hL | hR
      · cases p1 with
        | none => simp at hL
        | some a =>
          cases q1 with
          | none => simp at hL
          | some c =>
            dsimp only at hL hu1 hu2 hp hq
            exact pwSeparated_concatWord5_left
              (hsepL ⟨a, hp.1⟩ ⟨c, hq.1⟩ hL u1 hu1 u2 hu2)
      · exact pwSeparated_concatWord5_right (hsepR ⟨p2, hp.2⟩ ⟨q2, hq.2⟩ hR v1 hv1 v2 hv2)
    have hbuild : ∀ (es : List (Option ℕ × ℕ)),
        (∀ p ∈ es, (match p.1 with | none => True | some a => a < 11) ∧ p.2 < 11) →
        checkBinRuleList (privEdgeMat l) (privEdgeMat r) es = true →
        { cb : CodedBlock seedEven seedOdd (privWidth l + privWidth r) //
          (∀ x ∈ cb.words, ∃ p ∈ es, ∃ hp, x ∈ (mkPair p hp).words) ∧
          (∀ t : ℝ, 0 < t → polyEval t cb.hist.total =
            polyEval t (es.foldr (fun (lo, ri) cur =>
              let pl := match lo with | none => [(0, 1)] | some a => (privTotals l)[a]!
              polyAdd (polyMul pl ((privTotals r)[ri]!)) cur) [])) } := by
      intro es
      induction es with
      | nil =>
        intro _ _
        exact ⟨CodedBlock.empty seedEven seedOdd _, ⟨(fun _ h => by cases h), fun _ _ => rfl⟩⟩
      | cons p rest ihe =>
        intro hes hck
        unfold checkBinRuleList at hck
        simp only [Bool.and_eq_true, List.all_eq_true] at hck
        have hp0 := hes p List.mem_cons_self
        obtain ⟨tail, htmem, httot⟩ := ihe (fun q hq => hes q (List.mem_cons_of_mem _ hq)) hck.2
        have hsep_ht : BlockSep seedEven seedOdd (mkPair p hp0) tail := by
          intro x hx y hy
          rcases htmem y hy with ⟨q, hq, hqv, hyq⟩
          exact hpair_sep p q hp0 hqv (hck.1 q hq) x hx y hyq
        refine ⟨CodedBlock.union seedEven seedOdd (mkPair p hp0) tail hsep_ht, ⟨?_, ?_⟩⟩
        · intro x hx
          open scoped Classical in
          simp only [CodedBlock.union, Finset.mem_union] at hx
          rcases hx with hxp | hxt
          · exact ⟨p, List.mem_cons_self, hp0, hxp⟩
          · rcases htmem x hxt with ⟨q, hq, hqv, hxq⟩
            exact ⟨q, List.mem_cons_of_mem _ hq, hqv, hxq⟩
        · intro t ht
          dsimp only [CodedBlock.union]
          rw [polyEval_hist4_add_total, List.foldr_cons, polyEval_add, polyEval_mul, httot t ht]
          congr 1
          dsimp only [mkPair, CodedBlock.prod]
          rw [polyEval_hist4_conv_total, htotR ⟨p.2, hp0.2⟩ t ht]
          congr 1
          rcases p with ⟨p1, p2⟩
          cases p1 with
          | none =>
            dsimp only [CodedBlock.wild, Hist4Poly.total, Hist4Poly.roleP, Hist4Poly.roleQ]
            simp [polyEval, polyAdd, polyAddFuel]
          | some a =>
            exact htotL ⟨a, hp0.1⟩ t ht
    refine ⟨fun lbl => (hbuild (binRules[lbl.val]!) (hbb lbl) (hrules lbl.val (List.mem_range.mpr lbl.isLt))).1, ?_, ?_⟩
    · intro lbl s hs
      have htot_eq := (hbuild (binRules[lbl.val]!) (hbb lbl) (hrules lbl.val (List.mem_range.mpr lbl.isLt))).2.2 s hs
      rw [htot_eq]
      dsimp only [privTotals]
      rw [foldl_push_getElem! (fun i =>
        (binRules[i]!).foldr (fun (lo, ri) cur =>
          let pl := match lo with | none => [(0, 1)] | some a => (privTotals l)[a]!
          polyAdd (polyMul pl ((privTotals r)[ri]!)) cur) []) 11 lbl.val lbl.isLt]
    · intro a b hab
      -- Extract `all` predicate from `edgeBit (privEdgeMat (.node l r)) a b = true`!
      have hbit_fold : ∀ (P : ℕ → Bool) (n k : ℕ), k < n →
          (((List.range n).foldl (fun m j => if P j then m ||| (1 <<< j) else m) 0 >>> k) &&& 1) = 1 →
          P k = true := by
        intro P n
        induction n with
        | zero => intro _ hk; omega
        | succ m ihm =>
          intro k hk h1
          simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at h1
          have ht : (((List.range m).foldl (fun acc j => if P j then acc ||| (1 <<< j) else acc) 0) |>
              fun acc => (if P m then acc ||| (1 <<< m) else acc)).testBit k = true := by
            dsimp only; rw [Nat.testBit, Nat.and_comm, h1]; rfl
          dsimp only at ht
          by_cases hkm : k = m
          · subst hkm
            split_ifs at ht with hPm
            · exact hPm
            · -- Bit `k` cannot be set in `range k`!
              have hlt_pow : ∀ (r : ℕ),
                  (List.range r).foldl (fun acc j => if P j then acc ||| (1 <<< j) else acc) 0 < 2 ^ r := by
                intro r; induction r with
                | zero => simp
                | succ r' ihr' =>
                  simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
                  split_ifs
                  · apply Nat.or_lt_two_pow
                    · exact lt_of_lt_of_le ihr' (Nat.pow_le_pow_right (by omega) (by omega))
                    · rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) (by omega)
                  · exact lt_of_lt_of_le ihr' (Nat.pow_le_pow_right (by omega) (by omega))
              rw [Nat.testBit_lt_two_pow (hlt_pow k)] at ht; cases ht
          · have hlt : k < m := by omega
            split_ifs at ht with hPm
            · rw [Nat.testBit_or, Bool.or_eq_true] at ht
              rcases ht with hprev | hsh
              · apply ihm k hlt
                rw [Nat.testBit, Nat.and_comm] at hprev
                have hmod : (((List.range m).foldl (fun acc j => if P j then acc ||| (1 <<< j) else acc) 0 >>> k) &&& 1) < 2 := by
                  have : ∀ x, (x &&& 1) ≤ 1 := fun x => Nat.and_le_right
                  have := this ((List.range m).foldl (fun acc j => if P j then acc ||| (1 <<< j) else acc) 0 >>> k)
                  omega
                have hne0 : ((List.range m).foldl (fun acc j => if P j then acc ||| (1 <<< j) else acc) 0 >>> k) &&& 1 ≠ 0 := by
                  intro hz; rw [hz] at hprev; simp at hprev
                omega
              · rw [Nat.testBit_shiftLeft] at hsh
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hsh
                omega
            · apply ihm k hlt
              rw [Nat.testBit, Nat.and_comm] at ht
              have hle : (((List.range m).foldl (fun acc j => if P j then acc ||| (1 <<< j) else acc) 0 >>> k) &&& 1) ≤ 1 := Nat.and_le_right
              have hne0 : ((List.range m).foldl (fun acc j => if P j then acc ||| (1 <<< j) else acc) 0 >>> k) &&& 1 ≠ 0 := by
                intro hz; rw [hz] at ht; simp at ht
              omega
      unfold edgeBit privEdgeMat at hab
      dsimp only at hab
      rw [foldl_push_getElem! _ 11 a.val a.isLt] at hab
      have hall := hbit_fold _ 11 b.val b.isLt (beq_iff_eq.mp hab)
      simp only [List.all_eq_true] at hall
      intro x hx y hy
      rcases (hbuild (binRules[a.val]!) (hbb a) (hrules a.val (List.mem_range.mpr a.isLt))).2.1 x hx with ⟨p, hp, hpv, hxp⟩
      rcases (hbuild (binRules[b.val]!) (hbb b) (hrules b.val (List.mem_range.mpr b.isLt))).2.1 y hy with ⟨q, hq, hqv, hyq⟩
      exact hpair_sep p q hpv hqv (hall p hp q hq) x hxp y hyq

/-! ## 3. All 92 Joint Shapes (`jointShapes[0..91]`) → Certified `ShapeWord` Codes -/

/-- Physical width of a shape entry `k : Int`:
    `-9..-1` → `-k`, `1..9` → `k`, `11..18` → `k - 9`, `19..32` → `privTrees[k - 19].width`. -/
def entryWidth (k : Int) : ℕ :=
  if k < 0 then (-k).toNat
  else if k ≤ 9 then k.toNat
  else if k ≤ 18 then (k - 9).toNat
  else privWidth (privTrees[(k - 19).toNat]!)

lemma entryWidth_pos_check :
    (List.range 92).all (fun i => (jointShapes[i]!).all fun k => decide (0 < entryWidth k) && decide (entryWidth k ≤ 15)) = true := by
  decide +kernel

/-- 11-row separation bitmask matrix for a shape entry `k` (only used for `1..9` and `19..32`). -/
def entryEdgeMat (k : Int) : Array ℕ :=
  if k ≤ 9 then rootEdgeMat
  else privEdgeMat (privTrees[(k - 19).toNat]!)

/-- Check whether two rowset rows separate across a multi-entry shape `sh`. -/
def shapeRowsApart (sh : List Int) (r1 r2 : List (Option ℕ)) : Bool :=
  (sh.zip (r1.zip r2)).any fun (k, (o1, o2)) =>
    match o1, o2 with
    | some a, some b => edgeBit (entryEdgeMat k) a b
    | _, _ => false

def checkRowsetSep (sh : List Int) : List (List (Option ℕ)) → Bool
  | [] => true
  | r :: rest => rest.all (shapeRowsApart sh r) && checkRowsetSep sh rest

def rowsetForShape (sh : List Int) : List (List (Option ℕ)) :=
  if sh.length == 3 then rows3
  else if sh[3]! > 18 then rows4Free
  else rows4Mark

/-- Check ALL 92 joint shapes: valid entries, valid lengths (`1, 3, 4`), and pairwise row separation! -/
def checkAll92Shapes : Bool :=
  (jointShapes.size == 92) &&
  (List.range 92).all fun i =>
    let sh := jointShapes[i]!
    if sh.length == 1 then
      let k := sh[0]!
      decide (-9 ≤ k ∧ k < 0) || decide (k = 1) || decide (k = 9) || decide (11 ≤ k ∧ k ≤ 18)
    else
      (sh.length == 3 || sh.length == 4) &&
      sh.all (fun k => decide ((1 ≤ k ∧ k ≤ 9) ∨ (19 ≤ k ∧ k ≤ 32))) &&
      (rowsetForShape sh).all (fun r => r.length == sh.length &&
        (sh.zip r).all fun (k, o) =>
          match o with | none => decide (k > 18) | some a => decide (a < 11)) &&
      checkRowsetSep sh (rowsetForShape sh)

theorem all_92_shapes_ok : checkAll92Shapes = true := by decide +kernel

/-- Exact role-profile `(P/Q)` polynomial table computed directly in Lean for any shape `sh`!
    Returns `List (List Bool × Poly)` sorted cleanly with positive coefficients. -/
def entryRolePolys (k : Int) (o : Option ℕ) : List (Bool × Poly) :=
  if k > 18 then
    let p := match o with
      | none => [(0, 1)]
      | some a => (privTotals (privTrees[(k - 19).toNat]!))[a]!
    if p.isEmpty then [] else [(false, p)]
  else
    match o with
    | none => []
    | some a =>
      let h := DAGData.dagHist[(DAGData.rootMaps[(k - 1).toNat]!).2[a]!]!
      let p0 := h.roleP
      let p1 := h.roleQ
      (if p0.isEmpty then [] else [(false, p0)]) ++ (if p1.isEmpty then [] else [(true, p1)])

def addRolePoly (roles : List Bool) (p : Poly) : List (List Bool × Poly) → List (List Bool × Poly)
  | [] => [(roles, p)]
  | (r, q) :: rest =>
    if r == roles then (r, polyAdd q p) :: rest
    else (r, q) :: addRolePoly roles p rest

def rowRolePolys : List (Int × Option ℕ) → List (List Bool × Poly)
  | [] => [([], [(0, 1)])]
  | (k, o) :: rest =>
    let tail := rowRolePolys rest
    (entryRolePolys k o).foldr (fun (b, p) acc =>
      tail.foldr (fun (rs, q) acc2 =>
        addRolePoly (b :: rs) (polyMul p q) acc2) acc) []

def computeShapeTable (sh : List Int) : List (List Bool × Poly) :=
  if sh.length == 1 then
    let k := sh[0]!
    if k < 0 then [([false], [(0, 1)])]
    else if k == 1 then [([false], [(1, 322)]), ([true], [(1, 45)])]
    else if k == 9 then [([false], Side9Data.side9PolyP), ([true], Side9Data.side9PolyQ)]
    else
      let h := seedXPowHist (k - 9).toNat
      [([false], h.roleP), ([true], h.roleQ)]
  else
    (rowsetForShape sh).foldr (fun r acc =>
      (rowRolePolys (sh.zip r)).foldr (fun (rs, p) acc2 => addRolePoly rs p acc2) acc) []

/-- Precomputed exact role-profile tables for all 92 joint shapes! -/
def allShapeTables : Array (List (List Bool × Poly)) :=
  jointShapes.map computeShapeTable

/-- Lookup the exact polynomial of role profile `roles` in shape `sid` (empty `[]` if absent). -/
def lookupShapePoly (sid : ℕ) (roles : List Bool) : Poly :=
  match (allShapeTables[sid]!).find? (fun p => p.1 == roles) with
  | some (_, poly) => poly
  | none => []

/-- Closed internal codes `P(2), Q(2), P(3), Q(3)` polynomials directly from `allShapeTables`! -/
def closedPoly (is3 : Bool) (isQ : Bool) : Poly :=
  let sid := if is3 then closedShape3 else closedShape2
  let pos := if is3 then closedPos3 else closedPos2
  (allShapeTables[sid]!).foldr (fun (rs, p) acc =>
    if rs[pos]! == isQ then polyAdd p acc else acc) []

/-! ## 4. Constructive `ShapeWord` Codes & Exact Role-Profile Weight Theorem -/

/-- A multi-entry tuple partial word for shape `sh : List Int`. -/
abbrev ShapeWord (sh : List Int) :=
  ∀ idx : Fin sh.length, Word5 (entryWidth (sh.get idx))

/-- Two `ShapeWord`s separate iff they separate in at least one entry. -/
def ShapeSep {sh : List Int} (u v : ShapeWord sh) : Prop :=
  ∃ idx : Fin sh.length, PWSeparated (u idx) (v idx)

/-- Total specified-letter count across all entries of a `ShapeWord`. -/
def shapeSpecCount {sh : List Int} (u : ShapeWord sh) : ℕ :=
  ∑ idx : Fin sh.length, specCount (u idx)

/-- Role profile (`List Bool`) of a `ShapeWord`: private entries (`k > 18`) have dummy role `false`;
    non-private entries have role `true` (`Q`) iff their contact mask is `0` or `2`. -/
noncomputable def shapeRoles {sh : List Int} (u : ShapeWord sh) : List Bool :=
  open scoped Classical in
  (List.finRange sh.length).map fun idx =>
    if sh.get idx > 18 then false
    else decide (wordContactMask seedEven seedOdd (u idx) = ⟨0, by omega⟩ ∨
                 wordContactMask seedEven seedOdd (u idx) = ⟨2, by omega⟩)

/-- Helper: `lookup` into an `addRolePoly` association list sums polynomials with matching key. -/
def assocLookup (roles : List Bool) : List (List Bool × Poly) → Poly
  | [] => []
  | (r, p) :: rest => if r == roles then p else assocLookup roles rest

lemma assocLookup_addRolePoly (t : ℝ) (r0 roles : List Bool) (p : Poly)
    (l : List (List Bool × Poly)) (hnodup : (l.map Prod.fst).Nodup) :
    polyEval t (assocLookup roles (addRolePoly r0 p l)) =
      (if r0 = roles then polyEval t p else 0) + polyEval t (assocLookup roles l) := by
  induction l with
  | nil =>
    simp only [addRolePoly, assocLookup, beq_iff_eq]
    split_ifs <;> simp [polyEval]
  | cons hd tl ih =>
    rcases hd with ⟨r, q⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    unfold addRolePoly
    by_cases hrr : r = r0
    · subst hrr
      simp only [beq_self_eq_true, ↓reduceIte, assocLookup, beq_iff_eq]
      split_ifs with hrq
      · rw [polyEval_add]; ring
      · simp
    · have hbeq : (r == r0) = false := beq_false_of_ne hrr
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, assocLookup, beq_iff_eq]
      by_cases hrq : r = roles
      · subst hrq
        have hne : r0 ≠ r := Ne.symm hrr
        simp [hne]
      · simp only [hrq, ↓reduceIte]
        exact ih hnodup.2

lemma addRolePoly_nodup (r0 : List Bool) (p : Poly) (l : List (List Bool × Poly))
    (hnodup : (l.map Prod.fst).Nodup) :
    ((addRolePoly r0 p l).map Prod.fst).Nodup := by
  induction l with
  | nil => simp [addRolePoly]
  | cons hd tl ih =>
    rcases hd with ⟨r, q⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    unfold addRolePoly
    by_cases hrr : r = r0
    · subst hrr; simp [hnodup.1, hnodup.2]
    · have hbeq : (r == r0) = false := beq_false_of_ne hrr
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnodup.2⟩
      intro hmem
      -- Keys of `addRolePoly r0 p tl` are a subset of `{r0} ∪ keys(tl)`!
      have hsub : ∀ (m : List (List Bool × Poly)) (k : List Bool),
          k ∈ (addRolePoly r0 p m).map Prod.fst → k = r0 ∨ k ∈ m.map Prod.fst := by
        intro m
        induction m with
        | nil => intro k hk; simp [addRolePoly] at hk; exact Or.inl hk
        | cons x xs ihm =>
          intro k hk
          rcases x with ⟨rx, qx⟩
          unfold addRolePoly at hk
          split_ifs at hk with hrx
          · simp only [List.map_cons, List.mem_cons] at hk ⊢
            exact Or.inr hk
          · simp only [List.map_cons, List.mem_cons] at hk ⊢
            rcases hk with rfl | hkt
            · exact Or.inr (Or.inl rfl)
            · rcases ihm k hkt with rfl | hx
              · exact Or.inl rfl
              · exact Or.inr (Or.inr hx)
      rcases hsub tl r hmem with heq | hin
      · exact hrr heq
      · exact hnodup.1 hin

lemma assocLookup_eq_find (roles : List Bool) (l : List (List Bool × Poly)) :
    assocLookup roles l =
      match l.find? (fun p => p.1 == roles) with
      | some (_, poly) => poly
      | none => [] := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨r, q⟩
    simp only [assocLookup, List.find?]
    cases hr : (r == roles) <;> simp [ih]

/-- Certified `CodedBlock` for a multi-entry shape component `(k, o)`. -/
noncomputable def entryCodedBlock (k : Int) (o : Option ℕ)
    (hk : (1 ≤ k ∧ k ≤ 9) ∨ (19 ≤ k ∧ k ≤ 32))
    (ho : match o with | none => k > 18 | some a => a < 11) :
    CodedBlock seedEven seedOdd (entryWidth k) :=
  if hle : k ≤ 9 then
    match o, ho with
    | none, ho => False.elim (by dsimp only at ho; omega)
    | some a, ho =>
      have hk1 : 1 ≤ k := by omega
      have hweq : (k - 1).toNat + 1 = entryWidth k := by unfold entryWidth; split_ifs <;> omega
      have hrb := rootBlock ⟨(k - 1).toNat, by omega⟩ ⟨a, ho⟩
      hweq ▸ hrb
  else
    have hk19 : 19 ≤ k ∧ k ≤ 32 := by omega
    have hidx : (k - 19).toNat < 14 := by omega
    have hpriv_all := all_14_privTrees_ok
    have hchk : checkPrivTree (privTrees[(k - 19).toNat]!) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hpriv_all
      exact List.all_eq_true.mp hpriv_all.2 (k - 19).toNat (List.mem_range.mpr hidx)
    have hweq : privWidth (privTrees[(k - 19).toNat]!) = entryWidth k := by
      unfold entryWidth; split_ifs <;> omega
    match o, ho with
    | none, _ =>
      hweq ▸ CodedBlock.wild seedEven seedOdd seedEven_nonempty seedOdd_nonempty
        (privWidth_pos (privTrees[(k - 19).toNat]!))
    | some a, ho =>
      hweq ▸ ((privTree_blocks _ hchk).choose ⟨a, ho⟩)

lemma entryCodedBlock_sep {k : Int} {o1 o2 : Option ℕ}
    (hk : (1 ≤ k ∧ k ≤ 9) ∨ (19 ≤ k ∧ k ≤ 32))
    (ho1 : match o1 with | none => k > 18 | some a => a < 11)
    (ho2 : match o2 with | none => k > 18 | some a => a < 11)
    (h : (match (motive := Option ℕ → Option ℕ → Bool) o1, o2 with
          | some a, some b => edgeBit (entryEdgeMat k) a b | _, _ => false) = true) :
    BlockSep seedEven seedOdd (entryCodedBlock k o1 hk ho1) (entryCodedBlock k o2 hk ho2) := by
  cases o1 with
  | none => cases h
  | some a =>
    cases o2 with
    | none => cases h
    | some b =>
      dsimp only at h
      unfold entryEdgeMat at h
      unfold entryCodedBlock
      have hcast_sep : ∀ {w1 w2 : ℕ} (h : w1 = w2) (A B : CodedBlock seedEven seedOdd w1),
          BlockSep seedEven seedOdd A B → BlockSep seedEven seedOdd (h ▸ A) (h ▸ B) :=
        fun h _ _ hs => by subst h; exact hs
      by_cases hle : k ≤ 9
      · simp only [hle, ↓reduceIte, ↓reduceDIte] at h ⊢
        rw [rootEdgeMat_spec ⟨a, ho1⟩ ⟨b, ho2⟩] at h
        have hweq : (k - 1).toNat + 1 = entryWidth k := by unfold entryWidth; split_ifs <;> omega
        have hs := rootBlock_sep ⟨(k - 1).toNat, by omega⟩ ⟨a, ho1⟩ ⟨b, ho2⟩ h
        exact hcast_sep hweq _ _ hs
      · simp only [hle, ↓reduceIte, ↓reduceDIte] at h ⊢
        have hpriv_all := all_14_privTrees_ok
        simp only [Bool.and_eq_true, beq_iff_eq] at hpriv_all
        have hchk : checkPrivTree (privTrees[(k - 19).toNat]!) = true := by
          exact List.all_eq_true.mp hpriv_all.2 (k - 19).toNat (List.mem_range.mpr (by omega))
        have hweq : privWidth (privTrees[(k - 19).toNat]!) = entryWidth k := by
          unfold entryWidth; split_ifs <;> omega
        have hs := (privTree_blocks _ hchk).choose_spec.2 ⟨a, ho1⟩ ⟨b, ho2⟩ h
        exact hcast_sep hweq _ _ hs

lemma entryCodedBlock_roleWt (k : Int) (o : Option ℕ)
    (hk : (1 ≤ k ∧ k ≤ 9) ∨ (19 ≤ k ∧ k ≤ 32))
    (ho : match o with | none => k > 18 | some a => a < 11)
    (t : ℝ) (ht : 0 < t) (b : Bool) :
    (open scoped Classical in
      ∑ u ∈ (entryCodedBlock k o hk ho).words.filter (fun u =>
        (if k > 18 then false
         else decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                      wordContactMask seedEven seedOdd u = ⟨2, by omega⟩)) = b),
        (t⁻¹) ^ (specCount u)) =
    polyEval t (match (entryRolePolys k o).find? (fun p => p.1 == b) with
      | some (_, p) => p | none => []) := by
  open scoped Classical in
  by_cases hgt : k > 18
  · have hle : ¬ k ≤ 9 := by omega
    have hweq : privWidth (privTrees[(k - 19).toNat]!) = entryWidth k := by
      unfold entryWidth; split_ifs <;> omega
    have hpriv_all := all_14_privTrees_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hpriv_all
    have hchk : checkPrivTree (privTrees[(k - 19).toNat]!) = true :=
      List.all_eq_true.mp hpriv_all.2 (k - 19).toNat (List.mem_range.mpr (by omega))
    cases b with
    | true =>
      have hempty : ((entryCodedBlock k o hk ho).words.filter fun u =>
          (if k > 18 then false
           else decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                        wordContactMask seedEven seedOdd u = ⟨2, by omega⟩)) = true) = ∅ := by
        ext u; simp [hgt]
      rw [hempty, Finset.sum_empty]
      unfold entryRolePolys; simp only [hgt, ↓reduceIte]
      split_ifs <;> simp [polyEval]
    | false =>
      have hall_f : ((entryCodedBlock k o hk ho).words.filter fun u =>
          (if k > 18 then false
           else decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                        wordContactMask seedEven seedOdd u = ⟨2, by omega⟩)) = false) =
          (entryCodedBlock k o hk ho).words := by
        ext u; simp [hgt]
      rw [hall_f]
      change pwWeight t (entryCodedBlock k o hk ho).words = _
      rw [CodedBlock.total_weight seedEven seedOdd (entryCodedBlock k o hk ho) ht]
      unfold entryCodedBlock entryRolePolys
      simp only [hle, hgt, ↓reduceDIte, ↓reduceIte]
      cases o with
      | none =>
        have htot : (CodedBlock.wild seedEven seedOdd seedEven_nonempty seedOdd_nonempty
            (privWidth_pos (privTrees[(k - 19).toNat]!))).hist.total = [(0, 1)] := rfl
        have hcast_tot : ∀ {w1 w2 : ℕ} (h : w1 = w2) (A : CodedBlock seedEven seedOdd w1),
            (h ▸ A : CodedBlock seedEven seedOdd w2).hist = A.hist := fun h _ => by subst h; rfl
        rw [hcast_tot hweq, htot]
        simp
      | some a =>
        have hcast_tot : ∀ {w1 w2 : ℕ} (h : w1 = w2) (A : CodedBlock seedEven seedOdd w1),
            (h ▸ A : CodedBlock seedEven seedOdd w2).hist = A.hist := fun h _ => by subst h; rfl
        rw [hcast_tot hweq, (privTree_blocks _ hchk).choose_spec.1 ⟨a, ho⟩ t ht]
        set p := (privTotals (privTrees[(k - 19).toNat]!))[a]!
        cases hp : p.isEmpty with
        | true =>
          have hnil : p = [] := List.isEmpty_iff.mp hp
          simp [hnil, polyEval]
        | false => simp [p]
  · have hle : k ≤ 9 := by omega
    have hweq : (k - 1).toNat + 1 = entryWidth k := by unfold entryWidth; split_ifs <;> omega
    cases o with
    | none => exfalso; omega
    | some a =>
      let hrb := rootBlock ⟨(k - 1).toNat, by omega⟩ ⟨a, ho⟩
      have hcast_wt : ∀ {w1 w2 : ℕ} (h : w1 = w2) (A : CodedBlock seedEven seedOdd w1),
          (∑ u ∈ (h ▸ A : CodedBlock seedEven seedOdd w2).words.filter (fun u =>
              decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                      wordContactMask seedEven seedOdd u = ⟨2, by omega⟩) = b), (t⁻¹) ^ specCount u) =
          (∑ u ∈ A.words.filter (fun u =>
              decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                      wordContactMask seedEven seedOdd u = ⟨2, by omega⟩) = b), (t⁻¹) ^ specCount u) := by
        intro w1 w2 h A; subst h; rfl
      simp only [hgt, ↓reduceIte]
      dsimp only [entryCodedBlock]
      simp only [hle, ↓reduceDIte]
      rw [hcast_wt hweq hrb]
      have hhist : hrb.hist = DAGData.dagHist[(DAGData.rootMaps[(k - 1).toNat]!).2[a]!]! := rfl
      unfold entryRolePolys
      simp only [hgt, ↓reduceIte]
      set h := DAGData.dagHist[(DAGData.rootMaps[(k - 1).toNat]!).2[a]!]!
      cases b with
      | false =>
        have hfilt : (hrb.words.filter fun u => decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
            wordContactMask seedEven seedOdd u = ⟨2, by omega⟩) = false) = hrb.roleP := by
          ext u; simp only [CodedBlock.roleP, Finset.mem_filter, decide_eq_false_iff_not, not_or]
          constructor
          · rintro ⟨hu, h0, h2⟩
            refine ⟨hu, ?_⟩
            rcases hmu : wordContactMask seedEven seedOdd u with ⟨v, hv⟩
            interval_cases v
            · exact absurd (Fin.ext rfl) (hmu ▸ h0)
            · exact Or.inl rfl
            · exact absurd (Fin.ext rfl) (hmu ▸ h2)
            · exact Or.inr rfl
          · rintro ⟨hu, hm | hm⟩ <;> refine ⟨hu, ?_, ?_⟩ <;> intro heq <;> rw [hm] at heq <;> cases heq
        rw [hfilt]; change pwWeight t hrb.roleP = _
        rw [CodedBlock.roleP_weight seedEven seedOdd hrb ht, hhist]
        cases hp0 : h.roleP.isEmpty with
        | true =>
          have hnil : h.roleP = [] := List.isEmpty_iff.mp hp0
          cases hp1 : h.roleQ.isEmpty <;> simp [hnil, polyEval, List.find?]
        | false =>
          cases hp1 : h.roleQ.isEmpty <;> simp
      | true =>
        have hfilt : (hrb.words.filter fun u => decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
            wordContactMask seedEven seedOdd u = ⟨2, by omega⟩) = true) = hrb.roleQ := by
          ext u; simp [CodedBlock.roleQ]
        rw [hfilt]; change pwWeight t hrb.roleQ = _
        rw [CodedBlock.roleQ_weight seedEven seedOdd hrb ht, hhist]
        cases hp0 : h.roleP.isEmpty <;> cases hp1 : h.roleQ.isEmpty with
        | true =>
          have hnil : h.roleQ = [] := List.isEmpty_iff.mp hp1
          simp [hnil, polyEval, List.find?]
        | false => simp [List.find?]

/-- **Master Joint-Code Existence Theorem**:
    Every one of the 92 joint shapes `sid : Fin 92` admits a genuine `ShapeSep`-separated
    finite code `W : Finset (ShapeWord sh)` whose exact role-profile weight at every `t > 0`
    equals `polyEval t (lookupShapePoly sid.val roles)`! -/
theorem shape_codes_exist (sid : Fin 92) :
    let sh := jointShapes[sid.val]!
    ∃ (W : Finset (ShapeWord sh)),
      (∀ u ∈ W, ∀ v ∈ W, u ≠ v → ShapeSep u v) ∧
      (∀ t : ℝ, 0 < t → ∀ roles : List Bool,
        (open scoped Classical in
          ∑ u ∈ W.filter (fun u => shapeRoles u = roles), (t⁻¹) ^ (shapeSpecCount u)) =
        polyEval t (lookupShapePoly sid.val roles)) := by
  intro sh
  have h92 := all_92_shapes_ok
  unfold checkAll92Shapes at h92
  simp only [Bool.and_eq_true, beq_iff_eq] at h92
  have hsh := List.all_eq_true.mp h92.2 sid.val (List.mem_range.mpr sid.isLt)
  have hsh_def : jointShapes[sid.val] = sh := by
    dsimp only [sh]; rw [getElem!_pos _ _ (by omega)]
  have htbl_eq : allShapeTables[sid.val]! = computeShapeTable sh := by
    unfold allShapeTables
    rw [getElem!_pos _ _ (by simp [h92.1, sid.isLt]), Array.getElem_map, hsh_def]
  by_cases hlen1 : sh.length = 1
  · -- Singleton shapes (`-9..-1`, `1`, `9`, `11..18`)!
    set k := sh[0]!
    have hcb_ex : ∃ (cb : CodedBlock seedEven seedOdd (entryWidth k)),
        ∀ t : ℝ, 0 < t → ∀ b : Bool,
          (open scoped Classical in
            ∑ u ∈ cb.words.filter (fun u =>
              (if k > 18 then false
               else decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                            wordContactMask seedEven seedOdd u = ⟨2, by omega⟩)) = b),
              (t⁻¹) ^ specCount u) =
          polyEval t (lookupShapePoly sid.val [b]) := by
      have hk_ok : (-9 ≤ k ∧ k < 0) ∨ k = 1 ∨ k = 9 ∨ (11 ≤ k ∧ k ≤ 18) := by
        simp only [show jointShapes[sid.val]!.length = 1 from hlen1, ↓reduceIte,
          Bool.or_eq_true, decide_eq_true_eq] at hsh
        rcases hsh with ((h | h) | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      have hkn18 : ¬ k > 18 := by omega
      have hcomp : computeShapeTable sh =
          if k < 0 then [([false], [(0, 1)])]
          else if k == 1 then [([false], [(1, 322)]), ([true], [(1, 45)])]
          else if k == 9 then [([false], Side9Data.side9PolyP), ([true], Side9Data.side9PolyQ)]
          else let h := seedXPowHist (k - 9).toNat; [([false], h.roleP), ([true], h.roleQ)] := by
        unfold computeShapeTable; simp [hlen1, k]
      rcases hk_ok with ⟨h1, h2⟩ | hk1 | hk9 | ⟨h1, h2⟩
      · -- Negative wildcard `-9..-1`
        have hwpos : 0 < entryWidth k := by unfold entryWidth; simp [h2]
        refine ⟨CodedBlock.wild seedEven seedOdd seedEven_nonempty seedOdd_nonempty hwpos, ?_⟩
        open scoped Classical in
        intro t ht b
        have hmask3 : wordContactMask seedEven seedOdd (emptyPW (Fin (entryWidth k) × Fin 5)) = ⟨3, by omega⟩ := by
          have hwt := (CodedBlock.wild seedEven seedOdd seedEven_nonempty seedOdd_nonempty hwpos).hist_ok 2 (by norm_num) ⟨3, by omega⟩
          simp only [CodedBlock.wild, Hist4Poly.get, polyEval, Finset.filter_singleton] at hwt
          split_ifs at hwt with hm
          · exact hm
          · norm_num at hwt
        have hne0 : wordContactMask seedEven seedOdd (emptyPW (Fin (entryWidth k) × Fin 5)) ≠ ⟨0, by omega⟩ := by
          rw [hmask3]; intro h; cases h
        have hne2 : wordContactMask seedEven seedOdd (emptyPW (Fin (entryWidth k) × Fin 5)) ≠ ⟨2, by omega⟩ := by
          rw [hmask3]; intro h; cases h
        unfold lookupShapePoly
        rw [htbl_eq, hcomp]
        simp only [h2, ↓reduceIte, hkn18]
        cases b with
        | false =>
          have hf : ((CodedBlock.wild seedEven seedOdd seedEven_nonempty seedOdd_nonempty hwpos).words.filter
              fun u => decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                               wordContactMask seedEven seedOdd u = ⟨2, by omega⟩) = false) =
              {emptyPW (Fin (entryWidth k) × Fin 5)} := by
            ext u; simp [CodedBlock.wild]; rintro rfl; exact ⟨hne0, hne2⟩
          rw [hf]; simp [specCount_emptyPW, polyEval, List.find?]
        | true =>
          have hf : ((CodedBlock.wild seedEven seedOdd seedEven_nonempty seedOdd_nonempty hwpos).words.filter
              fun u => decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                               wordContactMask seedEven seedOdd u = ⟨2, by omega⟩) = true) = ∅ := by
            ext u; simp [CodedBlock.wild]; rintro rfl; exact ⟨hne0, hne2⟩
          rw [hf]; simp [polyEval, List.find?]
      · -- `k = 1`: `seedXBlock`
        have hweq : 1 = entryWidth k := by rw [hk1]; rfl
        refine ⟨hweq ▸ seedXBlock, ?_⟩
        open scoped Classical in
        intro t ht b
        unfold lookupShapePoly; rw [htbl_eq, hcomp]
        have hcast_wt : ∀ {w1 w2 : ℕ} (h : w1 = w2) (A : CodedBlock seedEven seedOdd w1),
            (∑ u ∈ (h ▸ A : CodedBlock seedEven seedOdd w2).words.filter (fun u =>
                decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                        wordContactMask seedEven seedOdd u = ⟨2, by omega⟩) = b), (t⁻¹) ^ specCount u) =
            (∑ u ∈ A.words.filter (fun u =>
                decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                        wordContactMask seedEven seedOdd u = ⟨2, by omega⟩) = b), (t⁻¹) ^ specCount u) := by
          intro w1 w2 h A; subst h; rfl
        simp only [hkn18, ↓reduceIte]
        rw [hcast_wt hweq, hk1]
        simp only [show ¬ ((1 : Int) < 0) by omega, beq_self_eq_true, ↓reduceIte]
        cases b with
        | false =>
          have hf : (seedXBlock.words.filter fun u => decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
              wordContactMask seedEven seedOdd u = ⟨2, by omega⟩) = false) = seedXBlock.roleP := by
            ext u; simp only [CodedBlock.roleP, Finset.mem_filter, decide_eq_false_iff_not, not_or]
            constructor
            · rintro ⟨hu, h0, h2⟩; refine ⟨hu, ?_⟩
              rcases hmu : wordContactMask seedEven seedOdd u with ⟨v, hv⟩
              interval_cases v
              · exact absurd (Fin.ext rfl) (hmu ▸ h0)
              · exact Or.inl rfl
              · exact absurd (Fin.ext rfl) (hmu ▸ h2)
              · exact Or.inr rfl
            · rintro ⟨hu, hm | hm⟩ <;> refine ⟨hu, ?_, ?_⟩ <;> intro heq <;> rw [hm] at heq <;> cases heq
          rw [hf]; change pwWeight t seedXBlock.roleP = _
          rw [CodedBlock.roleP_weight seedEven seedOdd seedXBlock ht, seedXBlock_hist]; rfl
        | true =>
          have hf : (seedXBlock.words.filter fun u => decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
              wordContactMask seedEven seedOdd u = ⟨2, by omega⟩) = true) = seedXBlock.roleQ := by
            ext u; simp [CodedBlock.roleQ]
          rw [hf]; change pwWeight t seedXBlock.roleQ = _
          rw [CodedBlock.roleQ_weight seedEven seedOdd seedXBlock ht, seedXBlock_hist]; rfl
      · -- `k = 9`: `side9Code`
        have hweq : 9 = entryWidth k := by rw [hk9]; rfl
        refine ⟨hweq ▸ side9Code, ?_⟩
        open scoped Classical in
        intro t ht b
        unfold lookupShapePoly; rw [htbl_eq, hcomp]
        have hcast_wt : ∀ {w1 w2 : ℕ} (h : w1 = w2) (A : CodedBlock seedEven seedOdd w1),
            (∑ u ∈ (h ▸ A : CodedBlock seedEven seedOdd w2).words.filter (fun u =>
                decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                        wordContactMask seedEven seedOdd u = ⟨2, by omega⟩) = b), (t⁻¹) ^ specCount u) =
            (∑ u ∈ A.words.filter (fun u =>
                decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                        wordContactMask seedEven seedOdd u = ⟨2, by omega⟩) = b), (t⁻¹) ^ specCount u) := by
          intro w1 w2 h A; subst h; rfl
        simp only [hkn18, ↓reduceIte]
        rw [hcast_wt hweq, hk9]
        simp only [show ¬ ((9 : Int) < 0) by omega, show ((9 : Int) == 1) = false by decide,
          beq_self_eq_true, ↓reduceIte]
        cases b with
        | false =>
          have hf : (side9Code.words.filter fun u => decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
              wordContactMask seedEven seedOdd u = ⟨2, by omega⟩) = false) = side9Code.roleP := by
            ext u; simp only [CodedBlock.roleP, Finset.mem_filter, decide_eq_false_iff_not, not_or]
            constructor
            · rintro ⟨hu, h0, h2⟩; refine ⟨hu, ?_⟩
              rcases hmu : wordContactMask seedEven seedOdd u with ⟨v, hv⟩
              interval_cases v
              · exact absurd (Fin.ext rfl) (hmu ▸ h0)
              · exact Or.inl rfl
              · exact absurd (Fin.ext rfl) (hmu ▸ h2)
              · exact Or.inr rfl
            · rintro ⟨hu, hm | hm⟩ <;> refine ⟨hu, ?_, ?_⟩ <;> intro heq <;> rw [hm] at heq <;> cases heq
          rw [hf]; change pwWeight t side9Code.roleP = _
          rw [CodedBlock.roleP_weight seedEven seedOdd side9Code ht, side9Code_hist_P]; rfl
        | true =>
          have hf : (side9Code.words.filter fun u => decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
              wordContactMask seedEven seedOdd u = ⟨2, by omega⟩) = true) = side9Code.roleQ := by
            ext u; simp [CodedBlock.roleQ]
          rw [hf]; change pwWeight t side9Code.roleQ = _
          rw [CodedBlock.roleQ_weight seedEven seedOdd side9Code ht, side9Code_hist_Q]; rfl
      · -- `11 ≤ k ≤ 18`: `seedXPow (k - 9).toNat`
        have hmpos : 0 < (k - 9).toNat := by omega
        have hweq : (k - 9).toNat = entryWidth k := by unfold entryWidth; split_ifs <;> omega
        refine ⟨hweq ▸ seedXPow (k - 9).toNat hmpos, ?_⟩
        open scoped Classical in
        intro t ht b
        unfold lookupShapePoly; rw [htbl_eq, hcomp]
        have hn0 : ¬ (k < 0) := by omega
        have hn1 : (k == 1) = false := by simp; omega
        have hn9 : (k == 9) = false := by simp; omega
        simp only [hn0, hn1, hn9, hkn18, Bool.false_eq_true, ↓reduceIte]
        have hcast_wt : ∀ {w1 w2 : ℕ} (h : w1 = w2) (A : CodedBlock seedEven seedOdd w1),
            (∑ u ∈ (h ▸ A : CodedBlock seedEven seedOdd w2).words.filter (fun u =>
                decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                        wordContactMask seedEven seedOdd u = ⟨2, by omega⟩) = b), (t⁻¹) ^ specCount u) =
            (∑ u ∈ A.words.filter (fun u =>
                decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                        wordContactMask seedEven seedOdd u = ⟨2, by omega⟩) = b), (t⁻¹) ^ specCount u) := by
          intro w1 w2 h A; subst h; rfl
        rw [hcast_wt hweq]
        cases b with
        | false =>
          have hf : ((seedXPow (k - 9).toNat hmpos).words.filter fun u =>
              decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                      wordContactMask seedEven seedOdd u = ⟨2, by omega⟩) = false) =
              (seedXPow (k - 9).toNat hmpos).roleP := by
            ext u; simp only [CodedBlock.roleP, Finset.mem_filter, decide_eq_false_iff_not, not_or]
            constructor
            · rintro ⟨hu, h0, h2⟩; refine ⟨hu, ?_⟩
              rcases hmu : wordContactMask seedEven seedOdd u with ⟨v, hv⟩
              interval_cases v
              · exact absurd (Fin.ext rfl) (hmu ▸ h0)
              · exact Or.inl rfl
              · exact absurd (Fin.ext rfl) (hmu ▸ h2)
              · exact Or.inr rfl
            · rintro ⟨hu, hm | hm⟩ <;> refine ⟨hu, ?_, ?_⟩ <;> intro heq <;> rw [hm] at heq <;> cases heq
          rw [hf]; change pwWeight t (seedXPow (k - 9).toNat hmpos).roleP = _
          rw [CodedBlock.roleP_weight seedEven seedOdd (seedXPow (k - 9).toNat hmpos) ht, seedXPow_hist]; rfl
        | true =>
          have hf : ((seedXPow (k - 9).toNat hmpos).words.filter fun u =>
              decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                      wordContactMask seedEven seedOdd u = ⟨2, by omega⟩) = true) =
              (seedXPow (k - 9).toNat hmpos).roleQ := by
            ext u; simp [CodedBlock.roleQ]
          rw [hf]; change pwWeight t (seedXPow (k - 9).toNat hmpos).roleQ = _
          rw [CodedBlock.roleQ_weight seedEven seedOdd (seedXPow (k - 9).toNat hmpos) ht, seedXPow_hist]; rfl
    rcases hcb_ex with ⟨cb, hcb⟩
    -- Lift `cb.words` to `ShapeWord sh` (1-element dependent tuple)!
    let toSW (u : Word5 (entryWidth k)) : ShapeWord sh := fun idx =>
      have hi0 : sh.get idx = k := by
        have h0 : idx.val = 0 := by omega
        simp only [k, List.get_eq_getElem, h0, List.getElem!_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : 0 < sh.length), Option.getD_some]
      castWord5 (congrArg entryWidth hi0.symm) u
    have htoSW_inj : Function.Injective toSW := by
      intro u v heq
      have h0 := congrFun heq ⟨0, by omega⟩
      exact castWord5_inj _ h0
    open scoped Classical in
    refine ⟨cb.words.image toSW, ?_, ?_⟩
    · intro x hx y hy hne
      rw [Finset.mem_image] at hx hy
      rcases hx with ⟨u, hu, rfl⟩; rcases hy with ⟨v, hv, rfl⟩
      refine ⟨⟨0, by omega⟩, ?_⟩
      exact pwSeparated_castWord5 _ (cb.valid u hu v hv fun e => hne (by subst e; rfl))
    · intro t ht roles
      have hsc_eq : ∀ u, shapeSpecCount (toSW u) = specCount u := by
        intro u; unfold shapeSpecCount
        have hsum1 : (∑ idx : Fin sh.length, specCount (toSW u idx)) = specCount (toSW u ⟨0, by omega⟩) := by
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · intro idx _ hne; exfalso; apply hne; ext; omega
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum1]; exact specCount_castWord5 _ u
      have hsr_eq : ∀ u, shapeRoles (toSW u) =
          [if k > 18 then false
           else decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                        wordContactMask seedEven seedOdd u = ⟨2, by omega⟩)] := by
        intro u
        unfold shapeRoles
        have hfr : List.finRange sh.length = [⟨0, by omega⟩] := by
          apply List.ext_getElem
          · simp [hlen1]
          · intro i h1 h2
            simp only [List.length_finRange] at h1
            have hi0 : i = 0 := by omega
            subst hi0; simp
        rw [hfr, List.map_singleton]
        congr 1
        have hi0 : sh.get ⟨0, by omega⟩ = k := by
          simp only [k, List.get_eq_getElem, List.getElem!_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : 0 < sh.length), Option.getD_some]
        simp only [hi0]
        dsimp only [toSW]
        rw [wordContactMask_castWord5]
      cases roles with
      | nil =>
        have hempty : ((cb.words.image toSW).filter fun x => shapeRoles x = []) = ∅ := by
          ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.notMem_empty, iff_false, not_and]
          rintro ⟨u, _, rfl⟩; rw [hsr_eq]; simp
        rw [hempty, Finset.sum_empty]
        unfold lookupShapePoly; rw [htbl_eq]
        unfold computeShapeTable; simp only [hlen1, beq_self_eq_true, ↓reduceIte]
        split_ifs <;> simp [List.find?, polyEval]
      | cons b rest =>
        cases rest with
        | cons b2 rest2 =>
          have hempty : ((cb.words.image toSW).filter fun x => shapeRoles x = b :: b2 :: rest2) = ∅ := by
            ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.notMem_empty, iff_false, not_and]
            rintro ⟨u, _, rfl⟩; rw [hsr_eq]; simp
          rw [hempty, Finset.sum_empty]
          unfold lookupShapePoly; rw [htbl_eq]
          unfold computeShapeTable; simp only [hlen1, beq_self_eq_true, ↓reduceIte]
          split_ifs <;> simp [List.find?, polyEval]
        | nil =>
          have hfilt : ((cb.words.image toSW).filter fun x => shapeRoles x = [b]) =
              (cb.words.filter fun u =>
                (if k > 18 then false
                 else decide (wordContactMask seedEven seedOdd u = ⟨0, by omega⟩ ∨
                              wordContactMask seedEven seedOdd u = ⟨2, by omega⟩)) = b).image toSW := by
            ext x; simp only [Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨u, hu, rfl⟩, hr⟩
              rw [hsr_eq] at hr; injection hr with hb
              exact ⟨u, ⟨hu, hb⟩, rfl⟩
            · rintro ⟨u, ⟨hu, hb⟩, rfl⟩
              exact ⟨⟨u, hu, rfl⟩, by rw [hsr_eq, hb]⟩
          rw [hfilt, Finset.sum_image (fun a _ b' _ h => htoSW_inj h)]
          simp_rw [hsc_eq]
          exact hcb t ht b
  · -- Multi-entry shapes (`sh.length = 3` or `sh.length = 4`)!
    simp only [show ¬ jointShapes[sid.val]!.length = 1 from hlen1, ↓reduceIte,
      Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hsh
    rcases hsh with ⟨⟨⟨_, hk_all⟩, hrows_ok⟩, hsep_rows⟩
    -- Helper: build `Finset (ShapeWord l)` for any sub-shape `l` and row `r` by induction on `l`!
    have hrow_prod : ∀ (l : List Int) (r : List (Option ℕ))
        (hrl : r.length = l.length)
        (hkl : ∀ k ∈ l, (1 ≤ k ∧ k ≤ 9) ∨ (19 ≤ k ∧ k ≤ 32))
        (hko : ∀ ko ∈ l.zip r, match ko.2 with | none => ko.1 > 18 | some a => a < 11),
        ∃ (W : Finset (ShapeWord l)),
          (∀ u ∈ W, ∀ idx : Fin l.length,
            let k := l.get idx
            let o := r.get (idx.cast hrl.symm)
            u idx ∈ (entryCodedBlock k o (hkl k (List.get_mem _ _))
              (by
                have hm : (k, o) ∈ l.zip r := by
                  rw [List.mem_iff_getElem]
                  exact ⟨idx.val, by simp [hrl], by simp [k, o]⟩
                exact hko (k, o) hm)).words) ∧
          (∀ u ∈ W, ∀ v ∈ W, u ≠ v → ShapeSep u v) ∧
          (∀ t : ℝ, 0 < t → ∀ roles : List Bool,
            (open scoped Classical in
              ∑ u ∈ W.filter (fun u => shapeRoles u = roles), (t⁻¹) ^ shapeSpecCount u) =
            polyEval t (assocLookup roles (rowRolePolys (l.zip r)))) ∧
          ((rowRolePolys (l.zip r)).map Prod.fst).Nodup := by
      intro l
      induction l with
      | nil =>
        intro r hrl _ _
        cases r with
        | cons _ _ => simp at hrl
        | nil =>
          let w0 : ShapeWord [] := fun idx => Fin.elim0 idx
          refine ⟨{w0}, fun _ _ idx => Fin.elim0 idx, ?_, ?_, by simp [rowRolePolys]⟩
          · intro u hu v hv hne
            rw [Finset.mem_singleton] at hu hv; subst hu; subst hv; exact absurd rfl hne
          · open scoped Classical in
            intro t _ roles
            have hsr : shapeRoles w0 = [] := rfl
            have hsc : shapeSpecCount w0 = 0 := rfl
            simp only [Finset.filter_singleton, hsr, List.zip_nil_left, rowRolePolys, assocLookup, beq_iff_eq]
            split_ifs with hnil
            · simp [hsc, polyEval]
            · simp [polyEval]
      | cons k ls ihl =>
        intro r hrl hkl hko
        cases r with
        | nil => simp at hrl
        | cons o rs =>
          have hrl' : rs.length = ls.length := by simpa using hrl
          have hk0 : (1 ≤ k ∧ k ≤ 9) ∨ (19 ≤ k ∧ k ≤ 32) := hkl k List.mem_cons_self
          have ho0 : match (motive := Option ℕ → Prop) o with | none => k > 18 | some a => a < 11 :=
            hko (k, o) List.mem_cons_self
          obtain ⟨Wtail, htm, htsep, htwt, htnodup⟩ := ihl rs hrl'
            (fun x hx => hkl x (List.mem_cons_of_mem _ hx))
            (fun ko hmem => hko ko (List.mem_cons_of_mem _ hmem))
          let cb0 := entryCodedBlock k o hk0 ho0
          let consSW (u0 : Word5 (entryWidth k)) (ut : ShapeWord ls) : ShapeWord (k :: ls) :=
            fun idx => Fin.cases u0 ut idx
          have hcons_inj : Function.Injective (fun p : Word5 (entryWidth k) × ShapeWord ls => consSW p.1 p.2) := by
            rintro ⟨u1, t1⟩ ⟨u2, t2⟩ hEq
            have h0 := congrFun hEq ⟨0, Nat.zero_lt_succ _⟩
            have ht : t1 = t2 := by
              funext j
              exact congrFun hEq j.succ
            subst ht
            exact Prod.ext h0 rfl
          open scoped Classical in
          let W := (cb0.words ×ˢ Wtail).image fun p => consSW p.1 p.2
          have hsc_cons : ∀ u0 ut, shapeSpecCount (consSW u0 ut) = specCount u0 + shapeSpecCount ut := by
            intro u0 ut; unfold shapeSpecCount
            change ∑ idx : Fin (ls.length + 1), specCount (consSW u0 ut idx) = _
            rw [Fin.sum_univ_succ]; rfl
          have hsr_cons : ∀ u0 ut, shapeRoles (consSW u0 ut) =
              (if k > 18 then false
               else decide (wordContactMask seedEven seedOdd u0 = ⟨0, by omega⟩ ∨
                            wordContactMask seedEven seedOdd u0 = ⟨2, by omega⟩)) :: shapeRoles ut := by
            intro u0 ut; unfold shapeRoles
            change List.map _ (List.finRange (ls.length + 1)) = _
            rw [List.finRange_succ, List.map_cons, List.map_map]; rfl
          -- Prove `rowRolePolys ((k, o) :: ls.zip rs)` is nodup and sums cleanly!
          have hfold_nodup : ∀ (es : List (Bool × Poly)) (tl : List (List Bool × Poly)),
              (es.foldr (fun (b, p) acc =>
                tl.foldr (fun (rs', q) acc2 => addRolePoly (b :: rs') (polyMul p q) acc2) acc) [] |>.map Prod.fst).Nodup := by
            intro es tl
            have hstep : ∀ (bs : List (Bool × Poly)) (acc : List (List Bool × Poly)),
                (acc.map Prod.fst).Nodup →
                ((bs.foldr (fun (b, p) a =>
                  tl.foldr (fun (rs', q) a2 => addRolePoly (b :: rs') (polyMul p q) a2) a) acc).map Prod.fst).Nodup := by
              intro bs
              induction bs with
              | nil => intro acc h; exact h
              | cons bp rest ihb =>
                intro acc hacc
                simp only [List.foldr_cons]
                have hinner : ∀ (ts : List (List Bool × Poly)) (a : List (List Bool × Poly)),
                    (a.map Prod.fst).Nodup →
                    ((ts.foldr (fun (rs', q) a2 => addRolePoly (bp.1 :: rs') (polyMul bp.2 q) a2) a).map Prod.fst).Nodup := by
                  intro ts
                  induction ts with
                  | nil => intro a ha; exact ha
                  | cons t0 ts' iht =>
                    intro a ha; simp only [List.foldr_cons]
                    exact addRolePoly_nodup _ _ _ (iht a ha)
                exact hinner tl _ (ihb acc hacc)
            exact hstep es [] List.nodup_nil
          have hfold_eval : ∀ (t : ℝ) (es : List (Bool × Poly)) (tl : List (List Bool × Poly)) (roles : List Bool),
              (es.map Prod.fst).Nodup → (tl.map Prod.fst).Nodup →
              polyEval t (assocLookup roles (es.foldr (fun (b, p) acc =>
                tl.foldr (fun (rs', q) acc2 => addRolePoly (b :: rs') (polyMul p q) acc2) acc) [])) =
              match roles with
              | [] => 0
              | b :: rs' =>
                polyEval t (assocLookup [b] (es.map fun p => ([p.1], p.2))) *
                polyEval t (assocLookup rs' tl) := by
            -- Clean double induction over `es` and `tl`!
            intro t es tl roles hes htl
            have hinner : ∀ (b : Bool) (p : Poly) (ts : List (List Bool × Poly)) (acc : List (List Bool × Poly)),
                (acc.map Prod.fst).Nodup → (ts.map Prod.fst).Nodup →
                polyEval t (assocLookup roles (ts.foldr (fun (rs', q) a2 =>
                  addRolePoly (b :: rs') (polyMul p q) a2) acc)) =
                (match roles with
                 | [] => 0
                 | b' :: rs' => if b = b' then polyEval t p * polyEval t (assocLookup rs' ts) else 0) +
                polyEval t (assocLookup roles acc) := by
              intro b p ts
              induction ts with
              | nil =>
                intro acc _ _
                cases roles with
                | nil => simp only [List.foldr_nil, zero_add]
                | cons b' rs' => simp only [List.foldr_nil, assocLookup, polyEval, mul_zero, ite_self, zero_add]
              | cons rq ts' iht =>
                intro acc hacc hts
                rcases rq with ⟨r1, q1⟩
                simp only [List.map_cons, List.nodup_cons] at hts
                have hacc' : ((ts'.foldr (fun (rs', q) a2 =>
                    addRolePoly (b :: rs') (polyMul p q) a2) acc).map Prod.fst).Nodup := by
                  clear iht hts
                  induction ts' with
                  | nil => exact hacc
                  | cons x xs ihx => simp only [List.foldr_cons]; exact addRolePoly_nodup _ _ _ ihx
                simp only [List.foldr_cons]
                rw [assocLookup_addRolePoly t (b :: r1) roles (polyMul p q1) _ hacc',
                    iht acc hacc hts.2, polyEval_mul]
                cases roles with
                | nil => simp
                | cons b' rs' =>
                  simp only [assocLookup, beq_iff_eq, List.cons.injEq]
                  by_cases hbb : b = b'
                  · subst hbb
                    by_cases hrr : r1 = rs'
                    · subst hrr
                      have hnot : assocLookup r1 ts' = [] := by
                        have hmem_f : ∀ (m : List (List Bool × Poly)), r1 ∉ m.map Prod.fst → assocLookup r1 m = [] := by
                          intro m hm; induction m with
                          | nil => rfl
                          | cons y ys ihy =>
                            simp only [List.map_cons, List.mem_cons, not_or] at hm
                            simp [assocLookup, beq_false_of_ne (Ne.symm hm.1), ihy hm.2]
                        exact hmem_f ts' hts.1
                      simp [hnot, polyEval]
                    · simp [hrr]
                  · simp [hbb]
            have houter : ∀ (bs : List (Bool × Poly)), (bs.map Prod.fst).Nodup →
                polyEval t (assocLookup roles (bs.foldr (fun (b, p) acc =>
                  tl.foldr (fun (rs', q) a2 => addRolePoly (b :: rs') (polyMul p q) a2) acc) [])) =
                match (motive := List Bool → ℝ) roles with
                | [] => 0
                | b' :: rs' =>
                  polyEval t (assocLookup [b'] (bs.map fun p => ([p.1], p.2))) *
                  polyEval t (assocLookup rs' tl) := by
              intro bs
              induction bs with
              | nil =>
                intro _
                cases roles <;> simp [assocLookup, polyEval]
              | cons bp bs' ihb =>
                intro hbs
                rcases bp with ⟨b0, p0⟩
                simp only [List.map_cons, List.nodup_cons] at hbs
                simp only [List.foldr_cons]
                rw [hinner b0 p0 tl _ (hfold_nodup bs' tl) htl, ihb hbs.2]
                cases roles with
                | nil => simp
                | cons b' rs' =>
                  simp only [List.map_cons, assocLookup, beq_iff_eq, List.cons.injEq, and_true]
                  by_cases hbb : b0 = b'
                  · subst hbb
                    have hnot : assocLookup [b0] (bs'.map fun p => ([p.1], p.2)) = [] := by
                      have haux : ∀ (m : List (Bool × Poly)), b0 ∉ m.map Prod.fst →
                          assocLookup [b0] (m.map fun p => ([p.1], p.2)) = [] := by
                        intro m hm; induction m with
                        | nil => rfl
                        | cons y ys ihy =>
                          simp only [List.map_cons, List.mem_cons, not_or] at hm
                          have hne : ([y.1] == [b0]) = false := by simp [Ne.symm hm.1]
                          simp [assocLookup, hne, ihy hm.2]
                      exact haux bs' hbs.1
                    simp [hnot, polyEval]
                  · simp [hbb]
            exact houter es hes
          refine ⟨W, ?_, ?_, ?_, ?_⟩
          · intro u hu idx
            rw [Finset.mem_image] at hu
            rcases hu with ⟨⟨u0, ut⟩, hp, rfl⟩
            rw [Finset.mem_product] at hp
            refine Fin.cases ?_ (fun j => ?_) idx
            · exact hp.1
            · exact htm ut hp.2 j
          · intro u hu v hv hne
            rw [Finset.mem_image] at hu hv
            rcases hu with ⟨⟨u0, ut⟩, hpu, rfl⟩
            rcases hv with ⟨⟨v0, vt⟩, hpv, rfl⟩
            rw [Finset.mem_product] at hpu hpv
            by_cases h0 : u0 = v0
            · subst h0
              have htne : ut ≠ vt := fun e => hne (by subst e; rfl)
              rcases htsep ut hpu.2 vt hpv.2 htne with ⟨j, hsepj⟩
              exact ⟨j.succ, hsepj⟩
            · exact ⟨⟨0, Nat.zero_lt_succ _⟩, cb0.valid u0 hpu.1 v0 hpv.1 h0⟩
          · intro t ht roles
            have herp_nd : ((entryRolePolys k o).map Prod.fst).Nodup := by
              unfold entryRolePolys
              split_ifs <;> (cases o <;> simp)
              all_goals (split_ifs <;> simp)
            simp only [List.zip_cons_cons, rowRolePolys]
            rw [hfold_eval t (entryRolePolys k o) (rowRolePolys (ls.zip rs)) roles herp_nd htnodup]
            cases roles with
            | nil =>
              have hempty : (W.filter fun x => shapeRoles x = []) = ∅ := by
                ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                intro hx; rw [Finset.mem_image] at hx; rcases hx with ⟨⟨u0, ut⟩, _, rfl⟩
                rw [hsr_cons]; simp
              rw [hempty, Finset.sum_empty]
            | cons b rs' =>
              have hfilt : (W.filter fun x => shapeRoles x = b :: rs') =
                  ((cb0.words.filter fun u0 =>
                      (if k > 18 then false
                       else decide (wordContactMask seedEven seedOdd u0 = ⟨0, by omega⟩ ∨
                                    wordContactMask seedEven seedOdd u0 = ⟨2, by omega⟩)) = b) ×ˢ
                   (Wtail.filter fun ut => shapeRoles ut = rs')).image fun p => consSW p.1 p.2 := by
                ext x; simp only [W, Finset.mem_filter, Finset.mem_image, Finset.mem_product]
                constructor
                · rintro ⟨⟨⟨u0, ut⟩, ⟨hu0, hut⟩, rfl⟩, hr⟩
                  rw [hsr_cons, List.cons.injEq] at hr
                  exact ⟨(u0, ut), ⟨⟨hu0, hr.1⟩, ⟨hut, hr.2⟩⟩, rfl⟩
                · rintro ⟨⟨u0, ut⟩, ⟨⟨hu0, hb⟩, ⟨hut, hrs'⟩⟩, rfl⟩
                  exact ⟨⟨(u0, ut), ⟨hu0, hut⟩, rfl⟩, by rw [hsr_cons, hb, hrs']⟩
              rw [hfilt, Finset.sum_image (fun a _ b' _ h => hcons_inj h)]
              simp_rw [hsc_cons, pow_add]
              rw [Finset.sum_product]
              dsimp only
              rw [← Finset.sum_mul_sum, htwt t ht rs']
              congr 1
              rw [entryCodedBlock_roleWt k o hk0 ho0 t ht b]
              congr 1
              rw [assocLookup_eq_find]
              have hfind_map : ((entryRolePolys k o).map fun p => ([p.1], p.2)).find? (fun p => p.1 == [b]) =
                  ((entryRolePolys k o).find? (fun p => p.1 == b)).map (fun p => ([p.1], p.2)) := by
                induction (entryRolePolys k o) with
                | nil => rfl
                | cons x xs ihx =>
                  simp only [List.map_cons, List.find?]
                  cases hxb : (x.1 == b)
                  · have : ([x.1] == [b]) = false := by simp at hxb ⊢; exact hxb
                    simp [this, ihx]
                  · have : ([x.1] == [b]) = true := by simp [beq_iff_eq] at hxb ⊢; exact hxb
                    simp [this]
              rw [hfind_map]
              cases (entryRolePolys k o).find? (fun p => p.1 == b) <;> rfl
          · simp only [List.zip_cons_cons, rowRolePolys]
            exact hfold_nodup _ _
    -- Now fold over all rows in `rowsetForShape sh` using `hsep_rows`!
    have hfold_rows : ∀ (rs_list : List (List (Option ℕ)))
        (hrs_ok : ∀ r ∈ rs_list, r.length = sh.length ∧
          ∀ ko ∈ sh.zip r, match ko.2 with | none => ko.1 > 18 | some a => a < 11),
        checkRowsetSep sh rs_list = true →
        ∃ (W : Finset (ShapeWord sh)),
          (∀ u ∈ W, ∃ (r : List (Option ℕ)) (hr : r ∈ rs_list), ∀ idx : Fin sh.length,
            let k := sh.get idx
            let o := r.get (idx.cast (hrs_ok r hr).1.symm)
            u idx ∈ (entryCodedBlock k o (hk_all k (List.get_mem _ _))
              (by
                have hrm := (hrs_ok r hr).2
                have hm : (k, o) ∈ sh.zip r := by
                  rw [List.mem_iff_getElem]
                  exact ⟨idx.val, by simp [(hrs_ok r hr).1], by simp [k, o]⟩
                exact hrm (k, o) hm)).words) ∧
          (∀ u ∈ W, ∀ v ∈ W, u ≠ v → ShapeSep u v) ∧
          (∀ t : ℝ, 0 < t → ∀ roles : List Bool,
            (open scoped Classical in
              ∑ u ∈ W.filter (fun u => shapeRoles u = roles), (t⁻¹) ^ shapeSpecCount u) =
            polyEval t (assocLookup roles
              (rs_list.foldr (fun r acc =>
                (rowRolePolys (sh.zip r)).foldr (fun (rs', p) acc2 => addRolePoly rs' p acc2) acc) []))) ∧
          ((rs_list.foldr (fun r acc =>
            (rowRolePolys (sh.zip r)).foldr (fun (rs', p) acc2 => addRolePoly rs' p acc2) acc) []).map Prod.fst).Nodup := by
      intro rs_list
      induction rs_list with
      | nil =>
        intro _ _
        refine ⟨∅, fun _ h => absurd h (Finset.notMem_empty _),
          fun _ h _ _ _ => absurd h (Finset.notMem_empty _), ?_, List.nodup_nil⟩
        intro _ _ _; simp [assocLookup, polyEval]
      | cons r rest ihr =>
        intro hok hsp
        unfold checkRowsetSep at hsp
        simp only [Bool.and_eq_true, List.all_eq_true] at hsp
        have hr0 := hok r List.mem_cons_self
        obtain ⟨W0, h0mem, h0sep, h0wt, h0nd⟩ := hrow_prod sh r hr0.1 hk_all hr0.2
        obtain ⟨Wt, htmem, htsep, htwt, htnd⟩ := ihr (fun q hq => hok q (List.mem_cons_of_mem _ hq)) hsp.2
        -- Prove `W0` and `Wt` are `ShapeSep`!
        have hsep0t : ∀ u ∈ W0, ∀ v ∈ Wt, ShapeSep u v := by
          intro u hu v hv
          rcases htmem v hv with ⟨r2, hr2, h2mem⟩
          have hap := hsp.1 r2 hr2
          unfold shapeRowsApart at hap
          rw [List.any_eq_true] at hap
          rcases hap with ⟨⟨k, ⟨o1, o2⟩⟩, hzip, hedge⟩
          rw [List.mem_iff_getElem] at hzip
          rcases hzip with ⟨i_d, hi_d, hget_d⟩
          have hr2len := (hok r2 (List.mem_cons_of_mem _ hr2)).1
          have hi_sh : i_d < sh.length := by simp [hr0.1, hr2len] at hi_d; exact hi_d
          let idx : Fin sh.length := ⟨i_d, hi_sh⟩
          have hk_eq : sh.get idx = k := by
            have := congrArg Prod.fst hget_d; simpa [idx, List.get_eq_getElem, List.getElem_zip] using this
          have ho1_eq : r.get (idx.cast hr0.1.symm) = o1 := by
            have := congrArg (fun x => x.2.1) hget_d; simpa [idx, List.get_eq_getElem, List.getElem_zip] using this
          have ho2_eq : r2.get (idx.cast hr2len.symm) = o2 := by
            have := congrArg (fun x => x.2.2) hget_d; simpa [idx, List.get_eq_getElem, List.getElem_zip] using this
          refine ⟨idx, ?_⟩
          have hu_i := h0mem u hu idx
          have hv_i := h2mem idx
          subst hk_eq; subst ho1_eq; subst ho2_eq
          dsimp only at hedge
          exact entryCodedBlock_sep (hk_all (sh.get idx) (List.get_mem _ _)) _ _ hedge (u idx) hu_i (v idx) hv_i
        open scoped Classical in
        have hdisj : Disjoint W0 Wt := by
          rw [Finset.disjoint_left]
          intro u hu0 hut
          rcases hsep0t u hu0 u hut with ⟨idx, hs⟩
          exact pwSeparated_ne hs rfl
        have hadd_list_nd : ∀ (l : List (List Bool × Poly)) (acc : List (List Bool × Poly)),
            (acc.map Prod.fst).Nodup →
            ((l.foldr (fun (rs', p) a => addRolePoly rs' p a) acc).map Prod.fst).Nodup := by
          intro l; induction l with
          | nil => intro acc h; exact h
          | cons x xs ihx => intro acc h; simp only [List.foldr_cons]; exact addRolePoly_nodup _ _ _ (ihx acc h)
        have hadd_list_ev : ∀ (t : ℝ) (roles : List Bool) (l : List (List Bool × Poly))
            (acc : List (List Bool × Poly)),
            (l.map Prod.fst).Nodup → (acc.map Prod.fst).Nodup →
            polyEval t (assocLookup roles (l.foldr (fun (rs', p) a => addRolePoly rs' p a) acc)) =
            polyEval t (assocLookup roles l) + polyEval t (assocLookup roles acc) := by
          intro t roles l
          induction l with
          | nil => intro acc _ _; simp [assocLookup, polyEval]
          | cons x xs ihx =>
            intro acc hl hacc
            rcases x with ⟨rx, px⟩
            simp only [List.map_cons, List.nodup_cons] at hl
            simp only [List.foldr_cons]
            rw [assocLookup_addRolePoly t rx roles px _ (hadd_list_nd xs acc hacc),
                ihx acc hl.2 hacc]
            simp only [assocLookup, beq_iff_eq]
            by_cases hrx : rx = roles
            · subst hrx
              have hnot : assocLookup rx xs = [] := by
                have haux : ∀ (m : List (List Bool × Poly)), rx ∉ m.map Prod.fst → assocLookup rx m = [] := by
                  intro m hm; induction m with
                  | nil => rfl
                  | cons y ys ihy =>
                    simp only [List.map_cons, List.mem_cons, not_or] at hm
                    simp [assocLookup, beq_false_of_ne (Ne.symm hm.1), ihy hm.2]
                exact haux xs hl.1
              simp [hnot, polyEval]
            · simp [hrx]
        refine ⟨W0 ∪ Wt, ?_, ?_, ?_, ?_⟩
        · intro u hu
          rw [Finset.mem_union] at hu
          rcases hu with hu0 | hut
          · exact ⟨r, List.mem_cons_self, h0mem u hu0⟩
          · rcases htmem u hut with ⟨r2, hr2, h2m⟩
            exact ⟨r2, List.mem_cons_of_mem _ hr2, h2m⟩
        · intro u hu v hv hne
          rw [Finset.mem_union] at hu hv
          rcases hu with hu0 | hut <;> rcases hv with hv0 | hvt
          · exact h0sep u hu0 v hv0 hne
          · exact hsep0t u hu0 v hvt
          · rcases hsep0t v hv0 u hut with ⟨idx, hs⟩; exact ⟨idx, pwSeparated_symm hs⟩
          · exact htsep u hut v hvt hne
        · intro t ht roles
          rw [Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj),
              h0wt t ht roles, htwt t ht roles]
          simp only [List.foldr_cons]
          rw [hadd_list_ev t roles (rowRolePolys (sh.zip r)) _ h0nd htnd]
        · simp only [List.foldr_cons]
          exact hadd_list_nd _ _ htnd
    have hrows_ok' : ∀ r ∈ rowsetForShape sh, r.length = sh.length ∧
        ∀ ko ∈ sh.zip r, match ko.2 with | none => ko.1 > 18 | some a => a < 11 := by
      intro r hr
      refine ⟨(hrows_ok r hr).1, fun ko hko => ?_⟩
      have h := (hrows_ok r hr).2 ko hko
      cases hm : ko.2 with
      | none => rw [hm] at h; exact of_decide_eq_true h
      | some a => rw [hm] at h; exact of_decide_eq_true h
    obtain ⟨W, _, hWsep, hWwt, _⟩ := hfold_rows (rowsetForShape sh) hrows_ok' hsep_rows
    refine ⟨W, hWsep, fun t ht roles => ?_⟩
    rw [hWwt t ht roles]
    unfold lookupShapePoly
    rw [htbl_eq, ← assocLookup_eq_find]
    unfold computeShapeTable
    have hneq1 : (sh.length == 1) = false := beq_false_of_ne hlen1
    simp only [hneq1, Bool.false_eq_true, ↓reduceIte]

end C9aShannon.JointCodes

