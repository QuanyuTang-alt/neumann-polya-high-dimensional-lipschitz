import Lake

open Lake DSL

package «high-dimensional-neumann-polya» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

lean_lib NeumannProduct where
  globs := #[.submodules `NeumannProduct]

@[default_target]
lean_lib HighDimensionalNeumannPolya

@[default_target]
lean_lib Solution

lean_lib Challenge
