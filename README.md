# Uniform whole-space Riesz Poincaré inequalities — sub-Coulomb and Coulomb

Matias Delgadino, Rishabh Gvalani, Matthew Rosenzweig.

Particle-number-uniform whole-space Riesz Poincaré inequalities on the closed physical gradient graph for d≥3, 0<s≤d−2, N≥2, and 0≤coupling≤B. The bounded-Hessian theorem assumes a C² confining potential with κI≤Hess V≤KI, 0<κ≤K, and a measurable multiplier b with 0<bmin≤b(x)≤bmax everywhere and bmax/bmin≤L, L≥1; it covers every cutoff ε≥0. The positive-cutoff and zero-cutoff growth-class theorems separately treat ε>0 and ε=0. Each contains three clauses: uniform over a fixed class of C² potentials with Hessian≥κI, a global minimizer m and centered bound V(x+m)−V(m)≤M(R) for |x|≤R, R>0, and ΔV≤a|∇V|^(2/(s+1))+C(a) for every a>0; an individual C² potential with the same Hessian lower and growth conditions, where the constants may depend on the potential; and the standard Gaussian reference. The first two clauses allow the bounded multiplier described above. Two supporting statements hold for s>0 without the upper bound s≤d−2: the constant one with zero gradient belongs to the closed gradient graph (d>0), and the closure of the collision-free smooth core equals that graph (d≥3), for C² potentials with Hessian≥κI, κ>0, bounded positive measurable multipliers, and nonnegative coupling and cutoff. No logarithmic endpoint or whole-space logarithmic Sobolev inequality is claimed.

## Exact theorem scope

- `BoundedHessianAllCutoffsClosedPI` — Bounded Hessian, all nonnegative cutoffs: uniform closed-gradient Poincaré inequality
- `GrowthClassPositiveCutoffClosedPI` — Growth class, positive cutoff: fixed growth class, individual potential, and Gaussian clauses
- `GrowthClassZeroCutoffClosedPI` — Growth class, zero cutoff: fixed growth class, individual potential, and Gaussian clauses
- `GibbsClosedConstants` — Constant function belongs to the closed gradient graph with gradient zero
- `GibbsClosedCoreEquality` — Closure of the collision-free core equals the full closed gradient graph

Source: [exact public snapshot](https://github.com/matthewrosenzweigwork-max/DGR-Singular-LSI-Lean-Public/tree/61f22c57f231fe22baafd8a807df45dd05dbe05f/trials/whole-space/project). Only the authorized whole-space proof source and packaging are licensed here under Apache-2.0; no manuscript or other historical trial component is included. `docs/SOURCE-MIGRATION.json` and `docs/DONOR-API-DIFF.txt` identify the historical source and separately reviewed October compatibility changes. `docs/donor/` preserves relevant donor documentation; old compiler and pipeline pins in those historical notes are not the current pin. The original source reports successful historical verification; the exact migrated proof-bearing candidate passed [official preflight 51657956292](https://github.com/matthewrosenzweigwork-max/DGR-Singular-LSI-Lean-Public/actions/runs/51657956292). This metadata-only revision requires an official intake check.

## Build and check

```sh
lake exe cache get
lake build
lake build Solution Challenge
```

`Challenge` contains only five intentional theorem proof holes and the exact physical definitions; `Solution` imports the original proved library independently. The exact intake configuration is `comparator-poincare-euclid-subcoulomb.json`; it is a byte-identical copy of the previously verified `comparator.json`, retained for historical receipts. The distinct path identifies this mathematical project separately in the Registry. The pinned Palomar preflight workflow must pass on the exact public candidate commit before [registry submission](https://submit.palomar-registry.org/).

The [Lean 4.35 compatibility follow-up](docs/PREFLIGHT-R1-PORT.md) records the first preflight failure and the API/import adjustments made for the retry. No selected theorem statement was changed; the revised proof-bearing build passed the official preflight cited above.
