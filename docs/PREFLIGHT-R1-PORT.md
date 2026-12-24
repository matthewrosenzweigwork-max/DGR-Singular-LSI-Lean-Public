# Lean 4.35 compatibility follow-up

Official preflight [run 51627209977](https://github.com/matthewrosenzweigwork-max/DGR-Singular-LSI-Lean-Public/actions/runs/51627209977) stopped in Solution compilation before Comparator. The reported failures are port API/import changes rather than a change to the original mathematical target. This repair changes no theorem statement, physical law, hypotheses, proof dependency goal or selected Comparator declaration.

Indicator MemLp now takes NullMeasurableSet; coordinate smoothness uses the dependent-family argument of contDiff_apply; pair-relative smoothness uses the exact coordinatewise PiLp differentiability theorem with the same projection and differences.

The exact preflight input remains recorded in source history; `SOURCE-MIGRATION.json` records old and revised hashes. A fresh full proof-bearing preflight is required.

Changed Lean sources:
- `Tablet/CriticalNormControls.lean`
- `Tablet/EuclideanCubeNeumann.lean`
- `Tablet/FinitePairLocalCutoffEnergy.lean`
