module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Order.Compact
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Lean.Elab.Command
public import Lean.Meta.Basic

/-! The standalone statement closure of the sealed Riesz Poincaré release. Definitions are reproduced from the original source; only the named theorem proofs are omitted here. -/
@[expose] public section
set_option autoImplicit false

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- The d-dimensional real Euclidean one-particle position space. -/
-- [TABLET NODE: OneParticle]
abbrev OneParticle (d : ℕ) :=
-- BODY
  EuclideanSpace ℝ (Fin d)
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- The dN-dimensional real Euclidean space of N labeled positions, with coordinates indexed by the particle label and spatial coordinate. -/
-- [TABLET NODE: ParticleConfig]
abbrev ParticleConfig (d N : ℕ) :=
-- BODY
  EuclideanSpace ℝ (Fin N × Fin d)
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- The integral of the reference weight b(x) exp(−V(x)) with respect to Lebesgue measure. -/
-- [TABLET NODE: ReferencePartition]
noncomputable def ReferencePartition {d : ℕ} (V b : OneParticle d → ℝ) : ℝ :=
-- BODY
  ∫ x, b x * Real.exp (-V x)
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- The normalized reference measure with density proportional to b(x) exp(−V(x)) with respect to Lebesgue measure, using the displayed partition function. -/
-- [TABLET NODE: ReferenceLaw]
noncomputable def ReferenceLaw {d : ℕ} (V b : OneParticle d → ℝ) :
    MeasureTheory.Measure (OneParticle d) :=
-- BODY
  MeasureTheory.volume.withDensity (fun x =>
    ENNReal.ofReal ((ReferencePartition V b)⁻¹ * (b x * Real.exp (-V x))))
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- The pushforward of the N-fold labeled product of the reference measure to the Euclidean configuration space. -/
-- [TABLET NODE: ConfigurationReference]
noncomputable def ConfigurationReference (d N : ℕ)
    (μ : MeasureTheory.Measure (OneParticle d)) :
    MeasureTheory.Measure (ParticleConfig d N) :=
-- BODY
  MeasureTheory.Measure.map
    (fun Y : Fin N → OneParticle d => WithLp.toLp 2 (fun ik : Fin N × Fin d =>
      Y ik.1 ik.2)) (MeasureTheory.Measure.pi (fun _ : Fin N => μ))
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- The Euclidean Riesz kernel |x|^(−s)/s when ε=0 and (|x|²+ε²)^(−s/2)/s otherwise, with the totalized real power and division conventions. -/
-- [TABLET NODE: RieszKernel]
noncomputable def RieszKernel {d : ℕ} (s ε : ℝ) (x : OneParticle d) : ℝ :=
-- BODY
  if ε = 0 then ‖x‖ ^ (-s) / s else (‖x‖ ^ 2 + ε ^ 2) ^ (-s / 2) / s
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- The Euclidean d-dimensional position of the indicated particle, extracted from the flattened dN configuration. -/
-- [TABLET NODE: ParticlePosition]
noncomputable def ParticlePosition {d N : ℕ} (X : ParticleConfig d N)
    (i : Fin N) : OneParticle d :=
-- BODY
  WithLp.toLp 2 (fun k => X (i, k))
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- The mean-field interaction energy, coupling/N times the sum over unordered pairs of the Riesz kernel evaluated at their position differences. -/
-- [TABLET NODE: PairInteraction]
noncomputable def PairInteraction {d N : ℕ} (s coupling ε : ℝ)
    (X : ParticleConfig d N) : ℝ :=
-- BODY
  (coupling / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
    if i < j then RieszKernel s ε (ParticlePosition X i - ParticlePosition X j) else 0
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- Configurations in which two distinct labeled particles occupy the same position. -/
-- [TABLET NODE: CollisionSet]
def CollisionSet (d N : ℕ) : Set (ParticleConfig d N) :=
-- BODY
  {X | ∃ i j : Fin N, i < j ∧ ParticlePosition X i = ParticlePosition X j}
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- The Gibbs interaction weight: one at zero coupling, zero on collisions when the cutoff vanishes and coupling is nonzero, and exp(−pair energy) otherwise. -/
-- [TABLET NODE: InteractionWeight]
noncomputable def InteractionWeight {d N : ℕ} (s coupling ε : ℝ)
    (X : ParticleConfig d N) : ℝ := by
-- BODY
  classical
  exact if coupling = 0 then 1 else
    if ε = 0 ∧ X ∈ CollisionSet d N then 0 else Real.exp (-PairInteraction s coupling ε X)
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- The integral of the interaction weight against the product reference law. -/
-- [TABLET NODE: GibbsPartition]
noncomputable def GibbsPartition {d N : ℕ}
    (μ : MeasureTheory.Measure (OneParticle d)) (s coupling ε : ℝ) : ℝ :=
-- BODY
  ∫ X, InteractionWeight s coupling ε X ∂ConfigurationReference d N μ
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- The product reference law tilted and normalized by the interaction weight and its partition function. -/
-- [TABLET NODE: GibbsLaw]
noncomputable def GibbsLaw {d N : ℕ}
    (μ : MeasureTheory.Measure (OneParticle d)) (s coupling ε : ℝ) :
    MeasureTheory.Measure (ParticleConfig d N) :=
-- BODY
  (ConfigurationReference d N μ).withDensity (fun X =>
    ENNReal.ofReal ((GibbsPartition (N := N) μ s coupling ε)⁻¹ * InteractionWeight s coupling ε X))
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- The probability-measure variance of the given real observable under the indicated law. -/
-- [TABLET NODE: LawVariance]
noncomputable def LawVariance {α : Type*} [MeasurableSpace α]
    (P : MeasureTheory.Measure α) (f : α → ℝ) : ℝ :=
-- BODY
  ProbabilityTheory.variance f P
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- The Euclidean gradient of a real function on the indicated Euclidean coordinate space. -/
-- [TABLET NODE: EuclideanGradient]
noncomputable def EuclideanGradient {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
-- BODY
  gradient f x
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- The integral of the squared Euclidean configuration gradient of the observable against the given law. -/
-- [TABLET NODE: PhysicalEnergy]
noncomputable def PhysicalEnergy {d N : ℕ}
    (P : MeasureTheory.Measure (ParticleConfig d N)) (f : ParticleConfig d N → ℝ) : ℝ :=
-- BODY
  ∫ X, ‖EuclideanGradient f X‖ ^ 2 ∂P
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

theorem cor_Rperturb_DRAFT (d : ℕ) (hd : 2 ≤ d) (s bds B lam Lam C0 L α : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (hb : 0 < bds)
    (hlam : 0 < lam) (hLam : 0 < Lam) (hC0 : 0 ≤ C0) (hL : 0 ≤ L)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hsα : s + 1 - α < (d : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ V₀ w : OneParticle d → ℝ, LocallyLipschitz V₀ →
      ∀ x₀ : OneParticle d,
        (∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
          ∀ ξ : OneParticle d,
          ∫ x, V₀ x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ ≤ Lam * ‖ξ‖ ^ 2 * ∫ x, φ x) →
        (∀ᵐ x, lam * ‖x - x₀‖ ^ 2 - C0 ≤ inner ℝ (x - x₀) (gradient V₀ x)) →
        LipschitzWith L.toNNReal w →
        (0 < α → Differentiable ℝ w ∧
          ∀ x y, dist x y < 1 → ‖fderiv ℝ w x - fderiv ℝ w y‖ ≤ L * ‖x - y‖ ^ α) →
        let P := GibbsLaw (N := N) (ReferenceLaw (fun x => V₀ x - w x) (fun _ => 1))
          s (s * bds * β) 0
        ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          LawVariance P f ≤ C * PhysicalEnergy P f := by sorry

end RieszPoincareDraft
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

/-- NEW (expanded form (3.6) of (3.5)–(3.7), main L1704–1745): the Euclidean modulated law
`ℚ_{N,β}(μ) ∝ e^{-βN F_N(X,μ)} μ^{⊗N}`, written on distinct configurations as
`e^{-β H_N} e^{β Σ_i (g*μ)(x_i)} e^{-β N/2 ∫ μ (g*μ)} Π μ(x_i)`, collisions given weight 0.
Agrees with (3.5)–(3.7) where `g*μ` and `∫ μ (g*μ)` are finite (source L1745). -/
noncomputable def EuclidModulatedLaw {d N : ℕ} (μ : OneParticle d → ℝ) (s bds β : ℝ) :
    Measure (ParticleConfig d N) :=
  let h : OneParticle d → ℝ := fun x => ∫ y, bds * ‖x - y‖ ^ (-s) * μ y
  let J : ℝ := ∫ x, h x * μ x
  let R := ConfigurationReference d N (volume.withDensity (fun x => ENNReal.ofReal (μ x)))
  let w : ParticleConfig d N → ℝ := fun X =>
    InteractionWeight s (s * bds * β) 0 X *
      Real.exp (β * ∑ i, h (ParticlePosition X i) - β * (N : ℝ) * J / 2)
  R.withDensity (fun X => ENNReal.ofReal (w X / ∫ Y, w Y ∂R))

end RieszPoincareDraft
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

theorem cor_prescribed_gap_DRAFT (d : ℕ) (hd : 2 ≤ d) (s bds : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (hb : 0 < bds) :
    (∀ B L C₁ κ α : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ m : OneParticle d → ℝ, 0 ≤ L → LipschitzWith L.toNNReal m → ∫ x, Real.exp (m x) = 1 →
        ((∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
            ∀ ξ : OneParticle d,
            -κ * ‖ξ‖ ^ 2 * ∫ x, φ x ≤ ∫ x, m x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ) ∨
         (0 ≤ α ∧ α ≤ 1 ∧ s + 1 - α < (d : ℝ) ∧
            (0 < α → Differentiable ℝ m ∧
              ∀ x y, ‖fderiv ℝ m x - fderiv ℝ m y‖ ≤ L * ‖x - y‖ ^ α))) →
        let ρ := ReferenceLaw (fun x => -m x) (fun _ => 1)
        (∀ h : OneParticle d → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
          LawVariance ρ h ≤ C₁ * ∫ x, ‖gradient h x‖ ^ 2 ∂ρ) →
        let Q := EuclidModulatedLaw (N := N) (fun x => Real.exp (m x)) s bds β
        ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          LawVariance Q f ≤ C * PhysicalEnergy Q f) ∧
    (∀ L κ α : ℝ, ∀ m : OneParticle d → ℝ, 0 ≤ L → LipschitzWith L.toNNReal m →
        ∫ x, Real.exp (m x) = 1 →
        ((∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
            ∀ ξ : OneParticle d,
            -κ * ‖ξ‖ ^ 2 * ∫ x, φ x ≤ ∫ x, m x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ) ∨
         (0 ≤ α ∧ α ≤ 1 ∧ s + 1 - α < (d : ℝ) ∧
            (0 < α → Differentiable ℝ m ∧
              ∀ x y, ‖fderiv ℝ m x - fderiv ℝ m y‖ ≤ L * ‖x - y‖ ^ α))) →
        let ρ := ReferenceLaw (fun x => -m x) (fun _ => 1)
        (¬ ∃ C₁ : ℝ, ∀ h : OneParticle d → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
          LawVariance ρ h ≤ C₁ * ∫ x, ‖gradient h x‖ ^ 2 ∂ρ) →
        ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β →
          ¬ ∃ C : ℝ, ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
            LawVariance (EuclidModulatedLaw (N := N) (fun x => Real.exp (m x)) s bds β) f ≤
              C * PhysicalEnergy (EuclidModulatedLaw (N := N) (fun x => Real.exp (m x)) s bds β) f) := by sorry

end RieszPoincareDraft
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

theorem cor_prescribed_well_DRAFT (d : ℕ) (hd : 2 ≤ d) (s bds B lam Lam C0 : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (hb : 0 < bds)
    (hlam : 0 < lam) (hLam : 0 < Lam) (hC0 : 0 ≤ C0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ V : OneParticle d → ℝ, LocallyLipschitz V →
      ∀ x₀ : OneParticle d,
        (∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
          ∀ ξ : OneParticle d,
          ∫ x, V x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ ≤ Lam * ‖ξ‖ ^ 2 * ∫ x, φ x) →
        (∀ᵐ x, lam * ‖x - x₀‖ ^ 2 - C0 ≤ inner ℝ (x - x₀) (gradient V x)) →
        let Q := EuclidModulatedLaw (N := N)
          (fun x => (ReferencePartition V (fun _ => 1))⁻¹ * Real.exp (-V x)) s bds β
        ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          LawVariance Q f ≤ C * PhysicalEnergy Q f := by sorry

end RieszPoincareDraft
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

/-- NEW (literal, main L1700–1702): the empirical measure `μ_N = N⁻¹ Σ_i δ_{x_i}` on `ℝ^d`. -/
noncomputable def euclidEmpirical {d N : ℕ} (X : ParticleConfig d N) :
    Measure (OneParticle d) :=
  ((N : ENNReal)⁻¹) • ∑ i : Fin N, Measure.dirac (ParticlePosition X i)

end RieszPoincareDraft
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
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
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

/-- NEW (literal (3.5), main L1704–1707): `F_N(X,μ) = ½ ∬_{x≠y} g(x-y) d(μ_N-μ)^{⊗2}`, the
signed product expanded bilinearly into its four positive-measure pieces; `μ` is the Lebesgue
density of the prescribed measure. -/
noncomputable def EuclidModulatedEnergy {d N : ℕ} (μ : OneParticle d → ℝ) (s bds : ℝ)
    (X : ParticleConfig d N) : ℝ :=
  let μN := euclidEmpirical X
  let ν := (volume : Measure (OneParticle d)).withDensity (fun x => ENNReal.ofReal (μ x))
  (1 / 2) * (euclidOffDiagPairing s bds μN μN - euclidOffDiagPairing s bds μN ν
    - euclidOffDiagPairing s bds ν μN + euclidOffDiagPairing s bds ν ν)

end RieszPoincareDraft
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

open Classical in
/-- NEW (literal (3.6)–(3.7), main L1708–1715): `𝕂_{N,β}(μ) = 𝔼_{μ^{⊗N}} e^{-βN F_N}` and
`dℚ_{N,β}(μ) = e^{-βN F_N} 𝕂⁻¹ dμ^{⊗N}`; distinct configurations, infinite-energy convention at
collisions (weight `0` for `β ≠ 0`; at `β = 0` the law is `μ^{⊗N}`). -/
noncomputable def EuclidLiteralModulatedLaw {d N : ℕ} (μ : OneParticle d → ℝ) (s bds β : ℝ) :
    Measure (ParticleConfig d N) :=
  let R := ConfigurationReference d N (volume.withDensity (fun x => ENNReal.ofReal (μ x)))
  let w : ParticleConfig d N → ℝ := fun X =>
    if β = 0 then 1 else
      if X ∈ CollisionSet d N then 0 else
        Real.exp (-β * (N : ℝ) * EuclidModulatedEnergy μ s bds X)
  R.withDensity (fun X => ENNReal.ofReal (w X / ∫ Y, w Y ∂R))

end RieszPoincareDraft
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

/-- Agreement under the hypotheses of Corollary 3.2(2) (main L1771–1772): `μ = e^m`, `m`
globally Lipschitz, with either regularity alternative of Theorem 1.6; the one-particle
inequality is not needed (the zero-gap converse uses the same law). Every `N ≥ 2`, `β ≥ 0`. -/
theorem euclidModulatedLaw_agree_gap_DRAFT (d : ℕ) (hd : 2 ≤ d) (s bds : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (hb : 0 < bds) :
    ∀ L κ α : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β →
    ∀ m : OneParticle d → ℝ, 0 ≤ L → LipschitzWith L.toNNReal m → ∫ x, Real.exp (m x) = 1 →
      ((∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
          ∀ ξ : OneParticle d,
          -κ * ‖ξ‖ ^ 2 * ∫ x, φ x ≤ ∫ x, m x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ) ∨
       (0 ≤ α ∧ α ≤ 1 ∧ s + 1 - α < (d : ℝ) ∧
          (0 < α → Differentiable ℝ m ∧
            ∀ x y, ‖fderiv ℝ m x - fderiv ℝ m y‖ ≤ L * ‖x - y‖ ^ α))) →
      EuclidModulatedLaw (N := N) (fun x => Real.exp (m x)) s bds β =
        EuclidLiteralModulatedLaw (N := N) (fun x => Real.exp (m x)) s bds β := by sorry

end RieszPoincareDraft
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

/-- Agreement under the hypotheses of Corollary 3.2(3) (main L1773–1774): `μ = Z_V⁻¹e^{-V}`
with `V` satisfying (1.10). Every `N ≥ 2`, `β ≥ 0`. -/
theorem euclidModulatedLaw_agree_well_DRAFT (d : ℕ) (hd : 2 ≤ d) (s bds lam Lam C0 : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (hb : 0 < bds)
    (hlam : 0 < lam) (hLam : 0 < Lam) (hC0 : 0 ≤ C0) :
    ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β →
    ∀ V : OneParticle d → ℝ, LocallyLipschitz V →
    ∀ x₀ : OneParticle d,
      (∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
        ∀ ξ : OneParticle d,
        ∫ x, V x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ ≤ Lam * ‖ξ‖ ^ 2 * ∫ x, φ x) →
      (∀ᵐ x, lam * ‖x - x₀‖ ^ 2 - C0 ≤ inner ℝ (x - x₀) (gradient V x)) →
      EuclidModulatedLaw (N := N)
          (fun x => (ReferencePartition V (fun _ => 1))⁻¹ * Real.exp (-V x)) s bds β =
        EuclidLiteralModulatedLaw (N := N)
          (fun x => (ReferencePartition V (fun _ => 1))⁻¹ * Real.exp (-V x)) s bds β := by sorry

end RieszPoincareDraft
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

theorem pr_tag_euclid_DRAFT (d : ℕ) (hd : 2 ≤ d) (s bds B K : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (hb : 0 < bds) :
    ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
    ∀ q : OneParticle d → ℝ, Measurable q → (∀ x, 0 ≤ q x) → ∫ x, q x = 1 →
      (∀ᵐ x, ∫ y, bds * ‖x - y‖ ^ (-s) * q y ≤ K) →
      let ν := ReferenceLaw (fun _ => 0) q
      let P := GibbsLaw (N := N) ν s (s * bds * β) 0
      (∀ i : Fin N,
        ENNReal.ofReal (Real.exp (-B * K * Real.exp (B * K))) • ν ≤
          P.map (fun X => ParticlePosition X i) ∧
        P.map (fun X => ParticlePosition X i) ≤ ENNReal.ofReal (Real.exp (B * K)) • ν) ∧
      (∀ C : ℝ, 0 ≤ C →
        (∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          LawVariance P f ≤ C * PhysicalEnergy P f) →
        ∀ h : OneParticle d → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
          LawVariance ν h ≤ Real.exp (B * K * (1 + Real.exp (B * K))) * C * ∫ x, ‖gradient h x‖ ^ 2 ∂ν) := by sorry

end RieszPoincareDraft
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

theorem th_whole_DRAFT (d : ℕ) (hd : 2 ≤ d) (s bds B lam Lam C0 : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (hb : 0 < bds)
    (hlam : 0 < lam) (hLam : 0 < Lam) (hC0 : 0 ≤ C0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ V : OneParticle d → ℝ, LocallyLipschitz V →
      ∀ x₀ : OneParticle d,
        (∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
          ∀ ξ : OneParticle d,
          ∫ x, V x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ ≤ Lam * ‖ξ‖ ^ 2 * ∫ x, φ x) →
        (∀ᵐ x, lam * ‖x - x₀‖ ^ 2 - C0 ≤ inner ℝ (x - x₀) (gradient V x)) →
        let P := GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s (s * bds * β) 0
        ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          LawVariance P f ≤ C * PhysicalEnergy P f := by sorry

end RieszPoincareDraft
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

theorem thm_boundedprofile_DRAFT (d : ℕ) (hd : 2 ≤ d) (s bds : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (hb : 0 < bds) :
    -- sufficiency: `C_P(q dx) ≤ C₁` gives a uniform labeled inequality
    (∀ B L C₁ κ α : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ b : OneParticle d → ℝ, 0 ≤ L → LipschitzWith L.toNNReal b → ∫ x, Real.exp (b x) = 1 →
        ((∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
            ∀ ξ : OneParticle d,
            -κ * ‖ξ‖ ^ 2 * ∫ x, φ x ≤ ∫ x, b x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ) ∨
         (0 ≤ α ∧ α ≤ 1 ∧ s + 1 - α < (d : ℝ) ∧
            (0 < α → Differentiable ℝ b ∧
              ∀ x y, ‖fderiv ℝ b x - fderiv ℝ b y‖ ≤ L * ‖x - y‖ ^ α))) →
        let q := ReferenceLaw (fun x => -b x) (fun _ => 1)
        (∀ h : OneParticle d → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
          LawVariance q h ≤ C₁ * ∫ x, ‖gradient h x‖ ^ 2 ∂q) →
        let P := GibbsLaw (N := N) q s (s * bds * β) 0
        ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          LawVariance P f ≤ C * PhysicalEnergy P f) ∧
    -- converse: `C_P(q dx) = ∞` gives `C_P(ℙ) = ∞` for each `N ≥ 2` and finite `β ≥ 0`
    (∀ L κ α : ℝ, ∀ b : OneParticle d → ℝ, 0 ≤ L → LipschitzWith L.toNNReal b →
        ∫ x, Real.exp (b x) = 1 →
        ((∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
            ∀ ξ : OneParticle d,
            -κ * ‖ξ‖ ^ 2 * ∫ x, φ x ≤ ∫ x, b x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ) ∨
         (0 ≤ α ∧ α ≤ 1 ∧ s + 1 - α < (d : ℝ) ∧
            (0 < α → Differentiable ℝ b ∧
              ∀ x y, ‖fderiv ℝ b x - fderiv ℝ b y‖ ≤ L * ‖x - y‖ ^ α))) →
        let q := ReferenceLaw (fun x => -b x) (fun _ => 1)
        (¬ ∃ C₁ : ℝ, ∀ h : OneParticle d → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
          LawVariance q h ≤ C₁ * ∫ x, ‖gradient h x‖ ^ 2 ∂q) →
        ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β →
          ¬ ∃ C : ℝ, ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
            LawVariance (GibbsLaw (N := N) q s (s * bds * β) 0) f ≤
              C * PhysicalEnergy (GibbsLaw (N := N) q s (s * bds * β) 0) f) := by sorry

end RieszPoincareDraft
end

