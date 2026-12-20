module

public import HighDimensionalNeumannPolya.DiluteCoefficients

/-! Pointwise bounds for the Fourier kernels. The dot product in
the gradient term is estimated before integration. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {D : ℝ}
namespace Dilute
variable {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}
  (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)

def factor (D : ℝ) := 2 + (D+1)^2

theorem two_le_factor (D : ℝ) : 2 ≤ factor D := le_add_of_nonneg_right (sq_nonneg _)

theorem factor_pos (D : ℝ) : 0 < factor D := lt_of_lt_of_le (by norm_num) (two_le_factor _)

theorem momentum_flip (ξ η : Point d) : momentumLength (η-ξ) = momentumLength (ξ-η) := by
  rw [momentumLength,momentumLength,norm_sub_rev]

theorem gradient_kernel_le (ξ η : Point d) :
    ‖spatialCutoffGradientKernel hf hL ξ η‖^2 ≤
      poly (ξ-η) * (2 * spectrum hf hL (ξ-η)) := by
  let a := 𝓕 (spatialCutoffQ0Symbol hf hL).symbol (ξ-η)
  let b := fun i => 𝓕 (spatialCutoffQ1Symbol hf hL i).symbol (ξ-η)
  let r := fun i => momentumSymbol i ξ - momentumSymbol i η
  have hc : ‖∑ i, r i * b i‖^2 ≤ momentumLength (ξ-η)^2 * ∑ i, ‖b i‖^2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simp_rw [norm_mul]
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖r i‖) (fun i => ‖b i‖)
    unfold r at h
    rwa [sum_momentumSymbol_norm_sub_sq,momentum_flip] at h
  have hp : momentumLength (ξ-η)^2 ≤ poly (ξ-η) := by
    unfold poly
    nlinarith [sq_nonneg (momentumLength (ξ-η)^2 - 1)]
  have ht : ‖a‖^2 + ∑ i, ‖b i‖^2 ≤ spectrum hf hL (ξ-η) := by
    rw [spectrum_eq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  change ‖-a + Complex.I * ∑ i, r i * b i‖^2 ≤ _
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  rw [norm_neg,norm_mul,Complex.norm_I,one_mul]
  have h₀ := mul_le_mul_of_nonneg_right (poly_ge (ξ-η)) (sq_nonneg ‖a‖)
  have h₁ := hc.trans (mul_le_mul_of_nonneg_right hp (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have h₂ := mul_le_mul_of_nonneg_left ht (poly_pos (ξ-η)).le
  linarith only [h₀,h₁,h₂,sq_nonneg (‖a‖ - ‖∑ i, r i * b i‖)]

variable {K : Point d → Point d → ℂ}

theorem kernel_le (hD : 1 ≤ D) (h₁ : ∀ ξ η, ξ ∉ diluteBand d D → K ξ η = 0)
    (h₂ : ∀ ξ η, η ∉ diluteBand d D → K ξ η = 0)
    (h₃ : ∀ ξ η, ξ ∈ diluteBand d D → η ∈ diluteBand d D →
      ‖K ξ η‖^2 ≤ poly (ξ-η) * (factor D * spectrum hf hL (ξ-η))) (ξ η : Point d) :
    ‖K ξ η‖^2 ≤ envelope (coeff hf hL) (factor D) ξ η := by
  have h (x : Point d) (hx : x ∈ diluteBand d D) : 1 ≤ positiveShell d 0 x :=
    (hD.trans (mem_diluteBand.mp hx).1.le).trans (le_max_left _ _)
  have hp : 0 ≤ poly (ξ-η) * (factor D * spectrum hf hL (ξ-η)) :=
    mul_nonneg (poly_pos _).le (mul_nonneg (factor_pos _).le (densitySpectrum_nonneg _ _))
  have hn : 0 ≤ envelope (coeff hf hL) (factor D) ξ η :=
    mul_nonneg (mul_nonneg (positiveShell_nonneg _ _) (positiveShell_nonneg _ _)) hp
  by_cases hx : ξ ∈ diluteBand d D
  · by_cases hy : η ∈ diluteBand d D
    · exact (h₃ ξ η hx hy).trans (le_mul_of_one_le_left hp (one_le_mul_of_one_le_of_one_le
        (h η hy) (h ξ hx)))
    simpa [h₂ ξ η hy] using hn
  simpa [h₁ ξ η hx] using hn

end Dilute
end HighDimensionalNeumannPolya
