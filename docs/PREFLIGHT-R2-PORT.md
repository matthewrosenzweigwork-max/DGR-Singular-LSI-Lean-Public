# Lean 4.35 compatibility follow-up, round 2

[Official preflight run 51630826039](https://github.com/matthewrosenzweigwork-max/DGR-Singular-LSI-Lean-Public/actions/runs/51630826039) failed at Solution compilation. The remaining reported product inequalities and map_smul side condition were the same API drift as the torus. Corrected all matching two-premise nonnegative-product API calls. ProbabilityMeasure.map now takes the map rather than a measurability witness, toMeasure_map takes only the probability-measure argument, and the empirical measure definition is namespace-qualified to avoid collision with the other imported empirical definition. Radon–Nikodym integral equality now imported from the exact canonical file and namespace-qualified correctly. The former integral_diff lemma is now setIntegral_sdiff, with exactly the same arguments and conclusion. Matching downstream occurrences also corrected. Product and derivative aliases tested in the round-2 Lean snippets; current ProbabilityMeasure and Radon–Nikodym/sdiff APIs were checked directly against Lean.

No theorem statement, physical definition, or selected target is changed. Source hashes are recorded in `SOURCE-MIGRATION.json`; fresh official proof-bearing verification remains required.

Changed Lean files:
- `RieszPoincare/Providers/BoundedProfile/MollifyReference.lean`
- `RieszPoincare/Providers/EuclidBulkCore/SmallN.lean`
- `RieszPoincare/Providers/EuclidCondVar/WeightedGrid.lean`
- `RieszPoincare/Providers/EuclidLimFirst/Basic.lean`
- `RieszPoincare/Providers/EuclidMacroCore/Tightness.lean`
- `RieszPoincare/Providers/EuclidMobile/BlockMeasure.lean`
- `RieszPoincare/Providers/EuclidMobile/BlockPoincare.lean`
- `RieszPoincare/Providers/EuclidPosCore/ForceDesym.lean`
- `RieszPoincare/Providers/EuclidPosCore/PlancherelStep.lean`
- `RieszPoincare/Providers/EuclidPosCore/Steps.lean`
- `RieszPoincare/Providers/EuclidStationary/BetaZero.lean`
- `RieszPoincare/Providers/MarkLog/Harnack.lean`
- `RieszPoincare/Providers/MarkLog/PosCore.lean`
- `RieszPoincare/Providers/MarkLog/ZeroCore.lean`
- `RieszPoincare/Providers/PFTR/CubeUniform.lean`
- `RieszPoincare/Providers/PFTR/LocalBox.lean`
- `RieszPoincare/Providers/WholeFTR/CubeUniform.lean`
- `RieszPoincare/Providers/WholeFTR/LocalBox.lean`
- `RieszPoincare/Providers/WholeMain/SmoothToRough.lean`
- `RieszPoincare/Providers/WholeMicro/Upstream/Micro/DiluteFlow.lean`
