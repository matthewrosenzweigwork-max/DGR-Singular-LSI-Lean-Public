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

/-- NEW (literal, main L1700–1702): the empirical measure `μ_N = N⁻¹ Σ_i δ_{x_i}` on `ℝ^d`. -/
noncomputable def euclidEmpirical {d N : ℕ} (X : ParticleConfig d N) :
    Measure (OneParticle d) :=
  ((N : ENNReal)⁻¹) • ∑ i : Fin N, Measure.dirac (ParticlePosition X i)

end RieszPoincareDraft
