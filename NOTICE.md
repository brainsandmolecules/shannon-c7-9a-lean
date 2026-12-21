# Attribution & Third-Party Notices

This repository (`brainsandmolecules/shannon-c7-9a-lean`) contains a from-scratch
Lean 4.37.1 + Mathlib formalization by Felix Kamieth proving the unconditional
lower bound $\Theta(C_7) > 325885212667413311 / 10^{17} = 3.25885212667413311$
for `teorth/optimizationproblems` Constant 9a (`[Kamieth2026-9a]`, Zenodo DOI
`10.5281/zenodo.25462244`).

## Mathematical & Certificate Framework Lineage

- **Nazeeh Abdul-Hadi** (`nazeeh111/open-mathematics`, `problems/40-shannon-capacity-c7`,
  commit `0a939e165ae0679b2c36bb6efc2550636bdbe60f`): introduced the bilateral
  matching framework, recursive partial-code tree lifting, 5-block matching
  geometry, 5D seed factors and grammar, coupled 2-slot right request
  formulation, and exact integer certificate verification design whose
  mathematics is formalized in Lean 4 here.
- **Sven C. Polak & Alexander Schrijver** (`[PS2018]`, *Information Processing
  Letters* 145, 2019): established $\alpha(C_7^{\boxtimes 5}) \ge 367$.
- **Collaborative Constant 9a lineage** on `teorth/optimizationproblems`
  (`constants/9a.md`): `[IRCR2026]`, `[Gao2026]`, `[BPZ2026]`, `[Tan2026]`,
  `[AH2026C7b]`, `[RP2026-9a]` (Rajeev Pulikkoonattu), and open PR #1339
  (`geekymode`).
- **Lean 4 & Mathlib4** (`leanprover/lean4:v4.37.1`, `mathlib4` `v4.37.1`,
  Apache-2.0): theorem prover, standard library, and mathematical library.
