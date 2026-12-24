import Lake
open Lake DSL

package «rieszPoincare_euclid» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "56a005855ea17e0b0958f73ec801ae140b0a1679"

/-- Imported Tablet library; see docs/TABLET-PROVENANCE.tsv. -/
lean_lib «Tablet» where
  srcDir := "."
  globs := #[.submodules `Tablet]

/-- Frozen, sorry-free definitions (FROZEN_DEFINITION). -/
lean_lib «RieszPoincareDefs» where
  srcDir := "."
  globs := #[.submodules `RieszPoincare.Defs]

/-- Provider modules: ordinary proofs below the frozen anchors, audited before sealing.
They must never import a DRAFT (FROZEN_UNPROVED) statement module. -/
lean_lib «RieszPoincareProviders» where
  srcDir := "."
  globs := #[.submodules `RieszPoincare.Providers]

@[default_target]
lean_lib PoincareResults

lean_lib RieszPoincareStatements where
  srcDir := "."
  globs := #[.submodules `RieszPoincare.Statements]

lean_lib Challenge where
  srcDir := "."

lean_lib Solution where
  srcDir := "."
