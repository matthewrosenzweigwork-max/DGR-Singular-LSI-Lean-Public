module

public import Tablet.GibbsLaw
public import Tablet.ReferenceLaw
public import Tablet.LawVariance
public import Tablet.PhysicalEnergy

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

/-- NEW (literal): `∬_{x≠y} g(x-y) dρ(x) dσ(y)` with `g(z) = b_{d,s}|z|^{-s}`. -/
noncomputable def euclidOffDiagPairing {d : ℕ} (s bds : ℝ)
    (ρ σ : Measure (OneParticle d)) : ℝ :=
  ∫ p in {p : OneParticle d × OneParticle d | p.1 ≠ p.2},
    bds * ‖p.1 - p.2‖ ^ (-s) ∂(ρ.prod σ)

end RieszPoincareDraft
