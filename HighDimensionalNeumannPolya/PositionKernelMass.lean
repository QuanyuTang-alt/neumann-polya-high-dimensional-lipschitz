module

public import HighDimensionalNeumannPolya.WeightedDoubleTrace

/-! The exact diagonal mass of the genuine Fourier position kernel. -/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem freeL2_norm_sq_integral (f : FreeL2 d) :
    (∫ ξ, ‖f ξ‖ ^ 2) = ‖f‖ ^ 2 := by
  have hinner := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) f
  rw [L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)] at hinner
  apply (integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)).trans hinner.symm
  change ‖f ξ‖ ^ 2 = (⟪f ξ, f ξ⟫_ℂ).re
  exact InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (f ξ)

theorem positionKernel_norm_sq_integral (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ξ : Point d) :
    (∫ η, ‖positionKernel Ω ξ η‖ ^ 2) = domainVolume (Ω : Set (Point d)) := by
  calc
    _ = ∫ η, ‖positionRow Ω hfinite ξ η‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [positionRow_conj_kernel Ω hfinite ξ] with η hη
      rw [hη, Complex.norm_conj]
    _ = ‖positionRow Ω hfinite ξ‖ ^ 2 := freeL2_norm_sq_integral _
    _ = _ := norm_positionRow_sq Ω hfinite ξ

end HighDimensionalNeumannPolya
