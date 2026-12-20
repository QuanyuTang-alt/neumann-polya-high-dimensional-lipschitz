module

public import HighDimensionalNeumannPolya.DiagonalChannel
public import HighDimensionalNeumannPolya.AverageCapProduct

/-! The two outer factors in the inverse expansion have weak tails
coming from the original row alone. -/

@[expose] public noncomputable section
open MeasureTheory Filter
namespace HighDimensionalNeumannPolya
namespace DiagonalChannel

variable {P H G W K : Type} [MeasurableSpace P] {μ : Measure P} [IsFiniteMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] [FiniteDimensional ℂ W]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [FiniteDimensional ℂ K]

def outerCost (D : DiagonalChannel P H G W) (C : K →L[ℂ] H) (u T : ℝ) :=
  2*u*T⁻¹*(hilbertSchmidtNorm C^2 + hilbertSchmidtNorm D.X^2)

theorem outside_cut (D : DiagonalChannel P H G W) {A : P → H →L[ℂ] H}
    (C : K →L[ℂ] H) {u T v : ℝ} (h : WeakCompression μ A u)
    (ht : 0 < T) (hv : ∀ᵐ x ∂μ, ‖D.V x‖ ≤ v) :
    AverageCut μ (D.outside A C) (1 + T*v) (D.outerCost C u T) := by
  have hf : AverageCut μ (fun _ => WithLp.fstL 2 ℂ K W) 1 0 :=
    AverageCut.bound (Eventually.of_forall fun _ => fstL_contraction)
  have hs : AverageCut μ (fun x => (D.V x).comp (WithLp.sndL 2 ℂ K W)) v 0 := by
    refine AverageCut.bound ?_
    filter_upwards [hv] with x hx
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) sndL_contraction).trans hx)
  have hh := hf.add ((h.average_block C D.X ht).comp hs)
  rw [add_zero,zero_add] at hh
  exact hh

end DiagonalChannel
end HighDimensionalNeumannPolya
