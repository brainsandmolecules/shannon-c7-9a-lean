# Constant 9a v2 — Unconditional Lean 4.37.1 Formalization: $\Theta(C_7) > 3.258852557788651$

Palomar Registry formalization repository (`brainsandmolecules/shannon-c7-9a-lean`) proving the unconditional lower bound for **Constant 9a** (`teorth/optimizationproblems`, PR #1403):

$$
\Theta(C_7) \;>\; \frac{3258852557788651}{10^{15}} \;=\; 3.258852557788651
$$

together with the existence of a finite dimension $n > 0$ and an ordinary independent set $S \subseteq (\mathrm{Fin}\;n \to \mathrm{Fin}\;7)$ in the $n$-fold strong product $C_7^{\boxtimes n}$ satisfying

$$
3258852557788651^n \;<\; |S| \cdot 10^{15n}.
$$

- **Companion certificate & interactive explainer repository:** `brainsandmolecules/shannon-c7-9a` Release `v2.0.0` ([DOI: 10.5281/zenodo.25523023](https://doi.org/10.5281/zenodo.25523023))
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Axioms:** `[propext, Classical.choice, Quot.sound]` only (zero `sorry` in `Solution.lean` and its import closure, zero `admit`, zero `axiom`, zero `native_decide` / `Lean.ofReduceBool`)

## Statement & Architecture

- [`Challenge.lean`](Challenge.lean): Self-contained Mathlib-only problem statement defining `adjC7`, `StrongAdj`, `IsIndepSet`, `maxIndepSet`, `shannonCapacityC7`, `recordBound := 3258852557788651 / 10^15`, and `theorem C9aShannon.c9a_shannon_lower_bound`.
- [`Solution.lean`](Solution.lean): Proves `C9aShannon.c9a_shannon_lower_bound` without importing `Challenge.lean`.
- [`AxiomAudit.lean`](AxiomAudit.lean): `#guard_msgs` asserting `#print axioms C9aShannon.c9a_shannon_lower_bound` depends solely on `[propext, Classical.choice, Quot.sound]`.
- [`C9a/`](C9a/): End-to-end unconditional proof organized in three layers:
  1. **Core partial-code & extended bilateral matching theory** (`Defs`, `PartialCode`, `Combinatorics`, `FiveCycle5D`, `BilateralSpec`, `BilateralCopy`, `BilateralCount`, `BilateralStep`, `BilateralTree`, `BilateralMain`): proves unconditionally that any `CertifiedBilateralSystem` — including 24 correlated free-prefix switching mode classes (`ModeCond`), `*`-omission conditional request variants (`Option Role`), and 72 `(pool, role)` types across 36 pools — with gain floor $\rho > 1$ produces an ordinary independent set in $C_7^{\boxtimes n}$ strictly exceeding $t^n$, hence $t < \Theta(C_7)$.
  2. **Pure-kernel certificate & geometry verification** (`FastLookup`, `PolyData`, `PolyEval`, `FactorsData`/`FactorsProof`, `Side9Data`/`Side9Proof`, `DAGData`/`RefDAGCheck0..1`/`RefinementDAG`, `PrivDAGData`/`PrivDAGSepDefs`/`PrivDAGCheck0..4`/`PrivateDAGProof`, `JointData`/`JointCodesProof`/`JointEmbed`, `GrammarData`/`GrammarProof`, `BlocksData`/`BlockTrieDataLeft`/`BlockTrieDataRight`/`BlocksKernelLeft`/`BlocksKernelRight`/`BlocksProof`): kernel-verifies all 5D factors, the 2,067-node side-9 code, the 1,270-node compressed refinement DAG with recursive `J/K` labels, all 30 private trees via a 3,308-node compressed binary-trie DAG (compressing 153,531 ternary rows), all 384 joint shapes (`345` base + `39` `*`-omission variants), all 107 ordinary policies (44 randomized supply offers, 59 `*`-omission variants) + 43 coupled policies + 24 mode classes, the 803-state post-edit slot grammar (612 right-row parity edits), and all 6,809 left & 6,155 right block rows via `decide +kernel`.
  3. **Exact 1,045-signature equilibrium & top-level assembly** (`BilateralParams`, `ListingShard0..23`, `BilateralBalance`, `AggDataTypes`, `AggShapeData0..3`, `AggDataBlock0..4`, `AggIndexData`, `AggKernelCommon`, `AggKernelShapes0..3`, `AggKernelBlocks0..4`, `AggKernelReq`, `AggKernelList0..7`, `AggregateProof`, `Proof`): proves bit-for-bit agreement between all 6,809 left / 6,155 right block rows (via Kronecker polynomial substitution at $2^{544}$) and all 1,045 listing signatures (via bilinear 73-vector bucket aggregation), exact 72-type balance, and strict gain floor $\rho = 1 + 10^{-12} > 1$ across every active signature.

## Verification

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
LEAN_ABORT_ON_PANIC=1 lake build Challenge Solution AxiomAudit
LEAN_ABORT_ON_PANIC=1 lake env lean AxiomAudit.lean
./scripts/verify-comparator.sh
```

`scripts/verify-comparator.sh` runs the Palomar-equivalent verification pipeline: `leanexport`, `lake comparator` (Lean kernel), mandatory second kernel `con-ron --jobs=2 --verified`, and advisory kernel `nanoda_bin`.

## Authorship, Attribution & License

Formalization directed, reviewed, and maintained by **Felix Kamieth** (`@brainsandmolecules`), with AI assistance (Google Antigravity / Gemini). Built on Nazeeh Abdul-Hadi's bilateral matching framework (`nazeeh111/open-mathematics`), Jason Champagne's `v8`/`v14` extensions (`champagnej/c7-matching-9a`), and Rethna Pulikkoonattu & Pavan Shivaram's ternary cover refinements (`geekymode/shannon_capacity_graph_c7`) — see [`NOTICE.md`](NOTICE.md) and [`formalization.yaml`](formalization.yaml). Released under the [MIT License](LICENSE).
