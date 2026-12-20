module

public import HighDimensionalNeumannPolya.NuclearFiniteCoordinates
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-!
The constructed nuclear series proves actual compactness. Consequently
every nonzero spectral value of a trace-class operator is an eigenvalue.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace HighDimensionalNeumannPolya

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem IsTraceClass.isCompactOperator {A : H →L[ℂ] K} (hA : IsTraceClass A) :
    IsCompactOperator A := by
  have ht : Tendsto hA.choose.partialOperator atTop (𝓝 A) := by
    simpa only [hA.choose_spec] using hA.choose.tendsto_partialOperator
  apply isCompactOperator_of_tendsto ht
  exact Eventually.of_forall fun n => by
    rw [← hA.choose.finiteTarget_comp_finiteSource n]
    exact (isCompactOperator_of_locallyCompactSpace_rng (hA.choose.finiteTarget n)).comp_clm
      (hA.choose.finiteSource n)

variable [CompleteSpace H]

theorem IsTraceClass.hasEigenvalue_iff_mem_spectrum {A : H →L[ℂ] H}
    (hA : IsTraceClass A) {z : ℂ} (hz : z ≠ 0) :
    Module.End.HasEigenvalue A.toLinearMap z ↔ z ∈ spectrum ℂ A :=
  hA.isCompactOperator.hasEigenvalue_iff_mem_spectrum hz

end HighDimensionalNeumannPolya
