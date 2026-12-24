module

public import RieszPoincare.Providers.EuclidMacroCore.Main
public import RieszPoincare.Providers.EuclidKernelPSD.Riesz
public import RieszPoincare.Providers.EuclidFourier.ShearFinite
public import RieszPoincare.Providers.EuclidLimFirst.BetaZero
public import RieszPoincare.Providers.EuclidPosCore.Main

@[expose] public section

set_option autoImplicit false

/-!
# pr:macroeu wiring (orchestrator)




-/

namespace RieszPoincare.Providers.MacroEuWire

open RieszPoincare.EuclidMacroCore RieszPoincare.EuclidMacro

/-- `KernelRange d s b → RieszKernelPSD d s b`. -/
theorem kernelPSD : ∀ (d : ℕ) (s b : ℝ), KernelRange d s b → RieszKernelPSD d s b := by
  intro d s b ⟨hd, hs, hsd, hb⟩
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact RieszPoincare.EuclidKernelPSD.riesz_kernel_psd_bounded hd1 (by linarith) hsd hb.le

/-- Formal statement. -/
theorem macroEu : MacroEuStmt :=
  macroEu_of_limitNodes RieszPoincare.EuclidFourier.limitRegularity
    RieszPoincare.EuclidLimFirst.limitFirstOrder
    RieszPoincare.EuclidPosCore.stationarySolution kernelPSD

end RieszPoincare.Providers.MacroEuWire
