# Constant 9a — Unconditional Lean 4.37.1 Formalization: $\Theta(C_7) > 3.25885212667413311$

Palomar Registry formalization repository (`brainsandmolecules/shannon-c7-9a-lean`) proving the unconditional lower bound for **Constant 9a** (`teorth/optimizationproblems`, `[Kamieth2026-9a]`):

$$
\Theta(C_7) \;>\; \frac{325885212667413311}{10^{17}} \;=\; 3.25885212667413311
$$

together with the existence of a finite dimension $n > 0$ and an ordinary independent set $S \subseteq (\mathrm{Fin}\;n \to \mathrm{Fin}\;7)$ in the $n$-fold strong product $C_7^{\boxtimes n}$ satisfying

$$
325885212667413311^n \;<\; |S| \cdot 10^{17n}.
$$

- **Companion certificate & interactive explainer repository:** `brainsandmolecules/shannon-c7-9a` ([DOI: 10.5281/zenodo.25462244](https://doi.org/10.5281/zenodo.25462244))
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Axioms:** `[propext, Classical.choice, Quot.sound]` only (zero `sorry` in `Solution.lean` and its import closure, zero `admit`, zero `axiom`, zero `native_decide` / `Lean.ofReduceBool`)

## Statement & Architecture

- [`Challenge.lean`](Challenge.lean): Self-contained Mathlib-only problem statement defining `adjC7`, `StrongAdj`, `IsIndepSet`, `maxIndepSet`, `shannonCapacityC7`, `recordBound := 325885212667413311 / 10^17`, and `theorem C9aShannon.c9a_shannon_lower_bound`.
- [`Solution.lean`](Solution.lean): Proves `C9aShannon.c9a_shannon_lower_bound` without importing `Challenge.lean`.
- [`AxiomAudit.lean`](AxiomAudit.lean): `#guard_msgs` asserting `#print axioms C9aShannon.c9a_shannon_lower_bound` depends solely on `[propext, Classical.choice, Quot.sound]`.
- [`C9a/`](C9a/): End-to-end unconditional proof organized in three layers:
  1. **Core partial-code & bilateral matching theory** (`Defs`, `PartialCode`, `Combinatorics`, `FiveCycle5D`, `BilateralSpec`, `BilateralCopy`, `BilateralCount`, `BilateralStep`, `BilateralTree`, `BilateralMain`): proves unconditionally that any `CertifiedBilateralSystem` with gain floor $\rho > 1$ produces an ordinary independent set in $C_7^{\boxtimes n}$ strictly exceeding $t^n$, hence $t < \Theta(C_7)$.
  2. **Pure-kernel certificate & geometry verification** (`FastLookup`, `PolyEval`, `FactorsData`/`FactorsProof`, `Side9Data`/`Side9Proof`, `DAGData`/`RefinementDAG`, `JointData`/`JointCodesProof`/`JointEmbed`, `GrammarData`/`GrammarProof`, `BlocksData`/`BlockTrieData`/`BlocksKernel`/`BlocksProof`): kernel-verifies all 5D factors, the 2,067-node side-9 code, the 176-node refinement DAG, all 14 private trees, all 92 joint shapes, all 77 ordinary + 46 coupled policies, the 778-state slot grammar, and the full 5-block matching table with pairwise comparison witnesses via `decide +kernel`.
  3. **Exact 295-signature equilibrium & top-level assembly** (`BilateralParams`, `ListingShard0..5`, `BilateralBalance`, `AggregateData`/`AggIndexData`/`AggKernel`/`AggregateProof`, `Proof`): proves bit-for-bit agreement between all 6,329 block rows (via Kronecker polynomial substitution) and all 295 listing signatures (via bilinear bucket aggregation), exact 36-type balance, and strict gain floor $\rho = 1 + 10^{-12} > 1$ across every active signature.

## Verification

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build Challenge Solution AxiomAudit
lake env lean AxiomAudit.lean
./scripts/verify-comparator.sh
```

`scripts/verify-comparator.sh` runs the Palomar-equivalent verification pipeline: `leanexport`, `lake comparator` (Lean kernel), mandatory second kernel `con-ron --jobs=2 --verified`, and advisory kernel `nanoda_bin`.

## Authorship, Attribution & License

Formalization directed, reviewed, and maintained by **Felix Kamieth** (`@brainsandmolecules`), with AI assistance (Google Antigravity / Gemini). Built on Nazeeh Abdul-Hadi's bilateral matching framework (`nazeeh111/open-mathematics`) and the Constant 9a lineage on `teorth/optimizationproblems` — see [`NOTICE.md`](NOTICE.md) and [`formalization.yaml`](formalization.yaml). Released under the [MIT License](LICENSE).
