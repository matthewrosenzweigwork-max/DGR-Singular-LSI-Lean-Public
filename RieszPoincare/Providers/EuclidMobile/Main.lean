module

public import RieszPoincare.Providers.EuclidMobile.Assembly
public import RieszPoincare.Providers.EuclidMobile.Slot
public import RieszPoincare.Providers.EuclidMobile.BlockPoincare

@[expose] public section

/-!
# `pr:euclidean-bulk#mobile-block-poincare` and `#conditional-variance-sum` (E-22)


and `mobileBlock_of_parts`; with E-19's `condVarSum_of_mobileBlock` this gives
`condVarSum : CondVarSumStmt`.
-/

set_option autoImplicit false

namespace RieszPoincare.Providers.EuclidMobile

open RieszPoincare.Providers.EuclidBulkCore

/-- **`pr:euclidean-bulk#mobile-block-poincare`** (L2491–L2499). -/
theorem mobileBlock : MobileBlockStmt := mobileBlock_of_parts slot blockPoincare

/-- **`pr:euclidean-bulk#conditional-variance-sum`** (L2499–L2503). -/
theorem condVarSum : CondVarSumStmt :=
  RieszPoincare.Providers.EuclidCondVar.condVarSum_of_mobileBlock mobileBlock

end RieszPoincare.Providers.EuclidMobile
