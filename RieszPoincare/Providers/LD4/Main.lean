module

public import RieszPoincare.Providers.LD4.Assembly
public import RieszPoincare.Providers.LD4.CylIdentity

@[expose] public section

/-!
# LD-4 (E-64): entry point

* `LD4.taggedCylIdentity` (N1, proved);
* `LD4.bpLimitEquation_of_steps : LD4ThetaEnergyStep → LD4FiniteNStep → LD4LimitPassStep →
  LD4LocalizeStep → LD4DenseStep → BPLimit.BPLimitEquationStep` (conditional assembly).
-/
