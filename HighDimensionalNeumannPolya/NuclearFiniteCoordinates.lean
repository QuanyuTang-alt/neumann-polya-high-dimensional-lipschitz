module

public import HighDimensionalNeumannPolya.TraceApproximation
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
Finite partial sums of a nuclear expansion factor through actual finite
coordinate spaces. Every trace-class operator has such a factorization
within any prescribed positive operator-norm error.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace BigOperators Topology
open Filter

namespace HighDimensionalNeumannPolya

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

namespace NuclearSeries

def finiteTarget (s : NuclearSeries ℕ H K) (n : ℕ) : (Fin n → ℂ) →L[ℂ] K :=
  ∑ i : Fin n, (ContinuousLinearMap.proj i).smulRight (s.target i)

def finiteSource (s : NuclearSeries ℕ H K) (n : ℕ) : H →L[ℂ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi (fun i => innerSL ℂ (s.source i))

omit [CompleteSpace K] in
theorem finiteTarget_comp_finiteSource (s : NuclearSeries ℕ H K) (n : ℕ) :
    (s.finiteTarget n).comp (s.finiteSource n) = s.partialOperator n := by
  ext x
  simp only [finiteTarget, finiteSource, ContinuousLinearMap.comp_apply,
    sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.pi_apply, innerSL_apply_apply, partialOperator,
    InnerProductSpace.rankOne_apply]
  exact Fin.sum_univ_eq_sum_range (fun i => ⟪s.source i, x⟫_ℂ • s.target i) n

end NuclearSeries

theorem IsTraceClass.exists_finite_coordinates {A : H →L[ℂ] K} (hA : IsTraceClass A)
    {η : ℝ} (hη : 0 < η) :
    ∃ (n : ℕ) (U : (Fin n → ℂ) →L[ℂ] K) (V : H →L[ℂ] (Fin n → ℂ)),
      ‖A - U.comp V‖ < η := by
  have ht : Tendsto hA.choose.partialOperator atTop (𝓝 A) := by
    simpa only [hA.choose_spec] using hA.choose.tendsto_partialOperator
  have hn : ∀ᶠ n in atTop, dist (hA.choose.partialOperator n) A < η :=
    ht (Metric.ball_mem_nhds A hη)
  obtain ⟨n, hn⟩ := hn.exists
  refine ⟨n, hA.choose.finiteTarget n, hA.choose.finiteSource n, ?_⟩
  rw [hA.choose.finiteTarget_comp_finiteSource, ← dist_eq_norm, dist_comm]
  exact hn

end HighDimensionalNeumannPolya
