# Lean 4.35 compatibility follow-up, round 2

[Official preflight run 51630818369](https://github.com/matthewrosenzweigwork-max/DGR-Singular-LSI-Lean-Public/actions/runs/51630818369) failed at Solution compilation. The remaining two reports come from the MeasurableSet to NullMeasurableSet API change in memLp_indicator_const. The same exact repair was also applied to the next downstream occurrence in FixedNGibbsAmplitudeClipping. Its hypothesis is unchanged: a measurable set supplies its null-measurability directly. The identical API correction was checked in the round-1 Lean snippet and succeeded.

No theorem statement, physical definition, or selected target is changed. Source hashes are recorded in `SOURCE-MIGRATION.json`; fresh official proof-bearing verification remains required.

Changed Lean files:
- `Tablet/AtomicTestClipping.lean`
- `Tablet/FixedNGibbsAmplitudeClipping.lean`
