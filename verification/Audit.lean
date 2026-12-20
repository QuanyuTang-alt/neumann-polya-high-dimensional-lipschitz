module

import all Solution
import all HighDimensionalNeumannPolya.MainTheorems
import Lean

/-!
# Audit the proof environment

Import the two modules defining the targets in full so that the kernel
sees their proof terms even when this file runs on its own. The audit
checks declarations by their defining modules, covering all namespaces.
The full audit adds `import all` for each owned proof module in a
temporary copy, including private compiler-generated declarations.
-/

open Lean Elab Command

#print axioms HighDimensionalNeumannPolya.sharpIndices
#print axioms HighDimensionalNeumannPolya.sharpGoal
#print axioms NeumannPolya.sharpIndices
#print axioms NeumannPolya.sharpGoal
#print axioms NeumannPolya.spectrum

#print axioms HighDimensionalNeumannPolya.ComplexNeumann.neumannOperator_selfAdjoint
#print axioms HighDimensionalNeumannPolya.LipschitzDomain.mu_eq_zero_iff
#print axioms HighDimensionalNeumannPolya.LipschitzDomain.multiplicity
#print axioms HighDimensionalNeumannPolya.LipschitzDomain.N_eq_formIndex
#print axioms HighDimensionalNeumannPolya.LipschitzDomain.variationalLevel_eq_mu
#print axioms HighDimensionalNeumannPolya.LipschitzDomain.scale
#print axioms HighDimensionalNeumannPolya.smoothFrameComparison
#print axioms HighDimensionalNeumannPolya.approximateCommutator
#print axioms HighDimensionalNeumannPolya.smallVarianceTail
#print axioms HighDimensionalNeumannPolya.sharpIndices_of_sharpGoal
#print axioms NeumannPolya.Bridge.ball
#print axioms NeumannPolya.Bridge.count_at_first_positive
#print axioms NeumannPolya.Bridge.W_gamma
#print axioms NeumannPolya.Bridge.alpha_inner
#print axioms NeumannPolya.Bridge.alpha_bounds

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  if (env.getModuleIdx? `Challenge).isSome then
    throwError "The statement-only Challenge entered the proof environment"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let targets := #[`HighDimensionalNeumannPolya.sharpIndices, `HighDimensionalNeumannPolya.sharpGoal,
    `NeumannPolya.sharpIndices, `NeumannPolya.sharpGoal, `NeumannPolya.spectrum]
  for name in targets do
    unless (env.find? name).any (·.isTheorem) do
      throwError "Missing theorem {name}"
    let axioms ← collectAxioms name
    unless axioms.size == allowed.size && allowed.all (axioms.contains ·) do
      throwError "Unexpected axiom list for {name} = {axioms}"
  let mut count : Nat := 0
  let mut privateCount : Nat := 0
  let mut modules : Nat := 0
  for entry in env.header.modules, data in env.header.moduleData do
    if entry.module == `Solution || (`HighDimensionalNeumannPolya).isPrefixOf entry.module ||
        (`NeumannProduct).isPrefixOf entry.module then
      modules := modules + 1
      for name in data.constNames do
        let axs ← collectAxioms name
        unless axs.all (allowed.contains ·) do
          throwError "Unexpected axioms for {name} from {entry.module} = {axs}"
        if isPrivateName name then
          privateCount := privateCount + 1
        count := count + 1
  if count == 0 || modules == 0 then
    throwError "Empty proof audit"
  logInfo m!"Audited {count} declarations in {modules} project modules, {privateCount} private names"
