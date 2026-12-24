# Uniform whole-space Riesz Poincaré inequalities — sub-Coulomb and Coulomb

Matias Delgadino, Rishabh Gvalani, Matthew Rosenzweig.

Particle-number-uniform whole-space Riesz Poincaré inequalities in dimensions d≥3 for 0<s≤d−2. The three principal endpoints treat two-sided Hessian bounds and general growth-class assumptions, bounded positive measurable multipliers, bounded nonnegative coupling intervals, positive cutoffs and the singular zero-cutoff limit. The growth-class statements retain all three class-uniform, individual-potential, and standard Gaussian clauses. The inequalities hold on the closed physical gradient graph. Two further proved declarations identify constants in that graph and equality with the closure of the collision-free smooth core. This project makes no whole-space logarithmic Sobolev inequality claim.

## Exact theorem scope

- `BoundedHessianAllCutoffsClosedPI` — Bounded Hessian, all nonnegative cutoffs: uniform closed-gradient Poincaré inequality
- `GrowthClassPositiveCutoffClosedPI` — Growth class, positive cutoff: fixed growth class, individual potential, and Gaussian clauses
- `GrowthClassZeroCutoffClosedPI` — Growth class, zero cutoff: fixed growth class, individual potential, and Gaussian clauses
- `GibbsClosedConstants` — Constant function belongs to the closed gradient graph with gradient zero
- `GibbsClosedCoreEquality` — Closure of the collision-free core equals the full closed gradient graph

Source: [exact public snapshot](https://github.com/matthewrosenzweigwork-max/DGR-Singular-LSI-Lean-Public/tree/61f22c57f231fe22baafd8a807df45dd05dbe05f/trials/whole-space/project). Only the authorized whole-space proof source and packaging are licensed here under Apache-2.0; no manuscript or other historical trial component is included. `docs/SOURCE-MIGRATION.json` and `docs/DONOR-API-DIFF.txt` identify the historical source and separately reviewed October compatibility changes. `docs/donor/` preserves relevant donor documentation; old compiler and pipeline pins in those historical notes are not the current pin. The original source reports successful historical verification; the candidate is an independently staged port requiring fresh proof-bearing verification.

## Build and check

```sh
lake exe cache get
lake build
lake build Solution Challenge
```

`Challenge` contains only five intentional theorem proof holes and the exact physical definitions; `Solution` imports the original proved library independently. The exact intake configuration is `comparator-poincare-euclid-subcoulomb.json`; it is a byte-identical copy of the previously verified `comparator.json`, retained for historical receipts. The distinct path identifies this mathematical project separately in the Registry. The pinned Palomar preflight workflow must pass on the exact public candidate commit before [registry submission](https://submit.palomar-registry.org/).

The [Lean 4.35 compatibility follow-up](docs/PREFLIGHT-R1-PORT.md) records the first preflight failure and the API/import adjustments made for the retry. No selected theorem statement was changed; the revised proof-bearing build is not yet certified.
