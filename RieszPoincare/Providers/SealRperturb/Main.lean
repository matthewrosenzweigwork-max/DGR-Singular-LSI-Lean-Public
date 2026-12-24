module

public import RieszPoincare.Providers.Rperturb.Main
public import RieszPoincare.Providers.RperturbWire.Main
public import RieszPoincare.Providers.PFTR.Main
public import RieszPoincare.Providers.PConfining.Main
public import RieszPoincare.Providers.PShear.Main
public import RieszPoincare.Providers.PAnnular.Main
public import RieszPoincare.Providers.PFixedScale.Assembly
public import RieszPoincare.Providers.PFixedScale.DensityBound
public import RieszPoincare.Providers.PLimLog.Assembly
public import RieszPoincare.Providers.MarkRep.Represent
public import RieszPoincare.Providers.MarkLog.Assembly

@[expose] public section

set_option autoImplicit false

/-! Seal area for `cor:Rperturb` (orchestrator wiring, term-only): the four open nodes of
`Rperturb.cor_Rperturb_of_nodes`, each from audited integrated providers. -/

namespace RieszPoincare.Providers.SealRperturb

open RieszPoincare.Providers

/-- Formal statement. -/
theorem limitLog : PFixedScale.PLimitLogEquationStmt :=
  PLimLog.pLimitLogEquation_of_detSteps MarkRep.markRepresentStep MarkLog.markedLogDensityStep

/-- Formal statement. -/
theorem fixedScale : Rperturb.PFixedScaleExclusionStmt :=
  PFixedScale.pFixedScale_of_lanes PShear.pGlobalShearMoment PAnnular.pAnnularRegularity limitLog
    PFixedScale.pUniformDensityBound

/-- Formal statement. -/
theorem failingTest : EuclidBulk.EuclideanBulkStmt → Rperturb.PFailingTestReductionStmt :=
  PFTR.pFailingTestReduction PConfining.pConfiningEstimate

end RieszPoincare.Providers.SealRperturb
