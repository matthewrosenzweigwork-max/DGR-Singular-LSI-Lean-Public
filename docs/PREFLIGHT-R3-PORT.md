# Lean 4.35 compatibility follow-up, round 3

[Official preflight run 51634516602](https://github.com/matthewrosenzweigwork-max/DGR-Singular-LSI-Lean-Public/actions/runs/51634516602) failed at Solution compilation. The three failing modules require four exact compatibility repairs: eLpNorm_one_eq_lintegral_enorm takes the available AEStronglyMeasurable witness; MemLp.indicator takes NullMeasurableSet supplied by hA.nullMeasurableSet; the parametric-integral differentiation theorem is restored with its explicit canonical Mathlib import; the Euclidean single-coordinate norm lemma is now PiLp.norm_single. All four APIs and the unit-coordinate norm lemma were checked on Lean 4.35.0, rc=0.

No theorem statement, physical definition, or selected target is changed. Source hashes are recorded in `SOURCE-MIGRATION.json`; fresh official proof-bearing verification remains required.

Changed Lean files:
- `RieszPoincare/Providers/EuclidLimFirst/Extend.lean`
- `RieszPoincare/Providers/MarkLog/Harnack.lean`
- `RieszPoincare/Providers/MarkRep/Represent.lean`
