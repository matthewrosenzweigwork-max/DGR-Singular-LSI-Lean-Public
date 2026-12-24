# Uniform Poincaré inequalities for Riesz gases — whole-space diffusive extension

Matias Delgadino, Rishabh Gvalani, and Matthew Rosenzweig.

This formalization establishes uniform Poincaré inequalities for labeled interacting Riesz particles in Euclidean space, with constants independent of N≥2 and inverse temperature β in a prescribed bounded nonnegative range. The verified statements treat d≥2 and d−2<s<d, with positive kernel coefficient. They cover the specified confining potentials and their regular perturbations, the bounded logarithmic profile criterion with a one-particle gap and its converse, tagged marginal transfer, prescribed-temperature modulated laws, and agreement of expanded and literal Gibbs-law definitions.

## Exact scope

Exactly the eight sealed Euclidean declarations in the December release, not periodic or LSI theorems. Smooth compactly supported tests, exact dimension/exponent ranges, confining and profile hypotheses, forward and converse directions, quantifier order, temperature cap and Gibbs-law definitions are reproduced verbatim.

- `RieszPoincareDraft.cor_Rperturb_DRAFT` — Uniform whole-space Poincaré inequality for a regular perturbation of a confining potential
- `RieszPoincareDraft.cor_prescribed_gap_DRAFT` — Prescribed-temperature whole-space modulated law, uniform inequality and failure in the absence of a one-particle gap
- `RieszPoincareDraft.cor_prescribed_well_DRAFT` — Prescribed-temperature modulated law under a confining potential
- `RieszPoincareDraft.euclidModulatedLaw_agree_gap_DRAFT` — Agreement of the expanded and literal Euclidean modulated laws under Corollary 3.2(2)
- `RieszPoincareDraft.euclidModulatedLaw_agree_well_DRAFT` — Agreement of the expanded and literal Euclidean modulated laws under Corollary 3.2(3)
- `RieszPoincareDraft.pr_tag_euclid_DRAFT` — Tagged-particle marginal bounds and transfer of the many-particle inequality to the reference law
- `RieszPoincareDraft.th_whole_DRAFT` — Uniform Poincaré inequality for the canonical whole-space Gibbs law under the confining potential hypothesis
- `RieszPoincareDraft.thm_boundedprofile_DRAFT` — Whole-space sufficiency of the one-particle gap and converse when it is absent

The historical `DRAFT` suffix of each theorem is retained because these are the original *sealed* declarations, not unproved drafts. The mathematical definitions (including the interaction, Gibbs laws, and differentiation domain) are reproduced in `Challenge.lean`. Only the named theorem proof holes occur in Challenge; `Solution.lean` imports the original substantive proofs independently of Challenge. The proof source files are the original Apache-2.0 development with module-system wrappers for Palomar and the compiler pin migrated from Lean 4.33.0 to Lean 4.35.0 (Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`).

## Verification

Original release: see [verification](docs/release/VERIFICATION.md), [exact source](https://github.com/matthewrosenzweigwork-max/DGR-Singular-LSI-Lean-Public/tree/61f22c57f231fe22baafd8a807df45dd05dbe05f/Poincare/Diffusive/euclid), and [source migration inventory](docs/SOURCE-MIGRATION.json). The original release's successful verification does **not** certify this compiler migration. This candidate must pass a new clean build, axiom audit, and official Comparator preflight. No Palomar registration is claimed.

```sh
lake exe cache get
lake build
lake build Solution Challenge
lake env lean Audit.lean
```

The `Challenge` build emits intentional warnings for the 8 comparison theorem holes only; no such holes are permitted in the proof closure. The exact intake configuration is `comparator-poincare-euclid-diffusive.json`; it is a byte-identical copy of the previously verified `comparator.json`, retained for historical receipts. The distinct path identifies this mathematical project separately in the Registry. Run the pinned `Palomar preflight` workflow on the proposed public commit and inspect its full mechanical report before [registry submission](https://submit.palomar-registry.org/). The opposite-domain package is deliberately a distinct Lean project because the model modules share names.

## Licence and provenance

Apache-2.0 for the copied December Poincaré release and packaging only. No licence is assigned here to any excluded trials or manuscript. The predecessor Tablet modules retain their original attribution; see [source attribution](docs/release/SOURCE-ATTRIBUTION.md) and [file origins](docs/TABLET-PROVENANCE.tsv). Third-party dependencies retain their own licences. See [citation](CITATION.bib).

The [Lean 4.35 compatibility follow-up](docs/PREFLIGHT-R1-PORT.md) records the first preflight failure and the API/import adjustments made for the retry. No selected theorem statement was changed; the revised proof-bearing build is not yet certified.
