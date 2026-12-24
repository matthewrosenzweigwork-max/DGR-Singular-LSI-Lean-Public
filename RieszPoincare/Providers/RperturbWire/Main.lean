module

public import RieszPoincare.Providers.BgIbp.Parts
public import RieszPoincare.Providers.BgZone.Parts
public import RieszPoincare.Providers.BgZone.Zone
public import RieszPoincare.Providers.BgTest.Main
public import RieszPoincare.Providers.BgOne.Main
public import RieszPoincare.Providers.PGainWire.Main

@[expose] public section

set_option autoImplicit false

/-! Formal statement. -/

namespace RieszPoincare.Providers.RperturbWire

open RieszPoincare.Providers

/-- `BgIbp.PBgLocalStep` (cor:Rperturb#local-background-terms). -/
theorem pBgLocal : BgIbp.PBgLocalStep :=
  BgZone.pBgLocal_of_parts BgZone.pBgZoneStep BgTest.pBgTestStep BgOne.pBgOneBodyStep

/-- `Rperturb.PRmesoStmt` (eq:Rmeso for V₀ − b). -/
theorem pRmeso : Rperturb.PRmesoStmt :=
  BgIbp.pRmeso_of_parts PGainWire.pDriftGain pBgLocal

end RieszPoincare.Providers.RperturbWire
