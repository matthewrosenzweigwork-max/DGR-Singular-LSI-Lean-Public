# Uniform Poincaré inequalities for Riesz gases — whole-space diffusive extension

Matias Delgadino, Rishabh Gvalani, and Matthew Rosenzweig.

Uniform Poincaré inequalities for labeled Euclidean Riesz gases, with d≥2, d−2<s<d, positive Riesz coefficient bds, N≥2, 0≤β≤B and smooth compactly supported test functions. For the canonical Gibbs law and the prescribed-temperature modulated law, the confining potential V is locally Lipschitz, has distributional Hessian bounded above by ΛI, and satisfies ⟨x−x₀,∇V(x)⟩≥λ|x−x₀|²−C₀ almost everywhere, with λ,Λ>0 and C₀≥0. The canonical perturbation V₀−w additionally allows an L-Lipschitz w with α∈[0,1], s+1−α<d, and, if α>0, differentiability and L-Hölder derivative of exponent α for distances below one. For a normalized exponential density exp(m), m is L-Lipschitz and either has distributional Hessian bounded below by −κI or has α∈[0,1], s+1−α<d and, for α>0, a globally L-Hölder derivative of exponent α. Under either profile regularity alternative a one-particle Poincaré inequality implies a uniform many-particle inequality for both laws; absence of the one-particle inequality implies absence for every N≥2 and β≥0. The expanded and literal modulated laws agree in the confining and profile classes for every N≥2, β≥0, without assuming a one-particle gap. For a measurable nonnegative normalized reference density q with Riesz convolution at most K almost everywhere, each tagged marginal is bounded below and above by exp(−BK exp(BK)) and exp(BK) times the reference law; a many-particle inequality with constant C transfers to the reference law with constant exp(BK(1+exp(BK))) C.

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

Original release: see [verification](docs/release/VERIFICATION.md), [exact source](https://github.com/matthewrosenzweigwork-max/DGR-Singular-LSI-Lean-Public/tree/61f22c57f231fe22baafd8a807df45dd05dbe05f/Poincare/Diffusive/euclid), and [source migration inventory](docs/SOURCE-MIGRATION.json). The original release's successful verification does **not** certify this compiler migration. This candidate must pass a new clean build, axiom audit, and official Comparator preflight. The exact preceding proof-bearing candidate passed [official preflight 51657948425](https://github.com/matthewrosenzweigwork-max/DGR-Singular-LSI-Lean-Public/actions/runs/51657948425). This metadata-only revision still requires its official intake check. No Palomar registration is claimed.

```sh
lake exe cache get
lake build
lake build Solution Challenge
lake env lean Audit.lean
```

The `Challenge` build emits intentional warnings for the 8 comparison theorem holes only; no such holes are permitted in the proof closure. The exact intake configuration is `comparator-poincare-euclid-diffusive.json`; it is a byte-identical copy of the previously verified `comparator.json`, retained for historical receipts. The distinct path identifies this mathematical project separately in the Registry. Run the pinned `Palomar preflight` workflow on the proposed public commit and inspect its full mechanical report before [registry submission](https://submit.palomar-registry.org/). The opposite-domain package is deliberately a distinct Lean project because the model modules share names.

## Licence and provenance

Apache-2.0 for the copied December Poincaré release and packaging only. No licence is assigned here to any excluded trials or manuscript. The predecessor Tablet modules retain their original attribution; see [source attribution](docs/release/SOURCE-ATTRIBUTION.md) and [file origins](docs/TABLET-PROVENANCE.tsv). Third-party dependencies retain their own licences. See [citation](CITATION.bib).

The [Lean 4.35 compatibility follow-up](docs/PREFLIGHT-R1-PORT.md) records the first preflight failure and the API/import adjustments made for the retry. No selected theorem statement was changed; the revised proof-bearing build passed the official preflight cited above.
