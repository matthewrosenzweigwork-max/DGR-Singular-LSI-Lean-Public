# Lean 4.35 compatibility follow-up

Official preflight [run 51627146077](https://github.com/matthewrosenzweigwork-max/DGR-Singular-LSI-Lean-Public/actions/runs/51627146077) stopped in Solution compilation before Comparator. The reported failures are port API/import changes rather than a change to the original mathematical target. This repair changes no theorem statement, physical law, hypotheses, proof dependency goal or selected Comparator declaration.

Measurability API (`Measurable.of_eval`), `PiLp.single_apply`, finite-Lp predicate and quasi-measure-preserving namespace, current map-probability instance, Radon–Nikodym lemma namespace, and explicit Haar/derivative imports for the oscillation lemma.

The exact preflight input remains recorded in source history; `SOURCE-MIGRATION.json` records old and revised hashes. A fresh full proof-bearing preflight is required.

Changed Lean sources:
- `RieszPoincare/Providers/BPCompact/Main.lean`
- `RieszPoincare/Providers/EuclidBulkCore/Assembly.lean`
- `RieszPoincare/Providers/EuclidBulkCore/Basic.lean`
- `RieszPoincare/Providers/EuclidBulkCore/GibbsForm.lean`
- `RieszPoincare/Providers/EuclidBulkCore/Upstream/BulkCube/Kernel.lean`
- `RieszPoincare/Providers/EuclidFourier/ShearFinite.lean`
- `RieszPoincare/Providers/EuclidKernelPSD/Oscillation.lean`
- `RieszPoincare/Providers/EuclidMobile/BlockAlg.lean`
- `RieszPoincare/Providers/EuclidMobile/BlockPoincare.lean`
- `RieszPoincare/Providers/EuclidPosCore/ForceDesym.lean`
- `RieszPoincare/Providers/EuclidPosCore/PlancherelStep.lean`
- `RieszPoincare/Providers/EuclidPosCore/Steps.lean`
- `RieszPoincare/Providers/EuclidReplGap/Setup.lean`
- `RieszPoincare/Providers/EuclidReplGap/Upstream/PeriodicBulk/Disintegration.lean`
- `RieszPoincare/Providers/EuclidReplGap/Upstream/PeriodicBulk/Pullback.lean`
- `RieszPoincare/Providers/EuclidStationary/BetaZero.lean`
- `RieszPoincare/Providers/FixedNTens/Basic.lean`
- `RieszPoincare/Providers/FixedNTens/Main.lean`
- `RieszPoincare/Providers/LD1M/Annulus.lean`
- `RieszPoincare/Providers/LD2/Cyl.lean`
- `RieszPoincare/Providers/LD4L/Cyl.lean`
- `RieszPoincare/Providers/LD4Loc/Localize.lean`
- `RieszPoincare/Providers/MarkLog/Harnack.lean`
- `RieszPoincare/Providers/MarkLog/PosCore.lean`
- `RieszPoincare/Providers/MarkLog/ZeroCore.lean`
- `RieszPoincare/Providers/Norm/Normalization.lean`
- `RieszPoincare/Providers/PAnnular/ShearPert.lean`
- `RieszPoincare/Providers/TagEuclid/Main.lean`
- `RieszPoincare/Providers/WSGrid/Basic.lean`
- `RieszPoincare/Providers/WSLarge/Assembly.lean`
- `RieszPoincare/Providers/WSLarge/JComparison.lean`
- `RieszPoincare/Providers/WSLarge/ReplGap.lean`
- `RieszPoincare/Providers/WholeMicro/Dilute.lean`
- `RieszPoincare/Providers/WholeMicro/Upstream/Chamber/Poincare.lean`
- `RieszPoincare/Providers/WholeMicro/Upstream/Micro/DiluteFlow.lean`
- `RieszPoincare/Providers/WholeMicroLevel/Geometry.lean`
- `RieszPoincare/Providers/WholeRmesoDrift/Fields.lean`
- `RieszPoincare/Providers/WholeTail/Kraichnan/FieldDerivatives.lean`
- `RieszPoincare/Providers/WholeTail/Kraichnan/PairSecond.lean`
- `Tablet/ProbabilityMapCompat.lean`
