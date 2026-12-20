module

public import HighDimensionalNeumannPolya.CountableHilbertBasis

/-!
The exact Hilbert--Schmidt formula for the genuine Fourier restriction.
Parseval and Tonelli justify the integral of the diagonal; the formula
is not imposed as a definition of trace.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace FourierTransform
open scoped FourierTransform ENNReal NNReal InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point)

variable {d : ℕ}

theorem restriction_hilbertSchmidtSq_eq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0) :
    hilbertSchmidtSq (coefficientRestriction Ω R) =
      ENNReal.ofReal (volume.real (Ω : Set (Point d)) *
        volume.real (Metric.closedBall (0 : Point d) R)) := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ (frequencySpace (d := d) R)
  let := frequency_hilbertBasis_countable R b
  rw [hilbertSchmidtSq_eq_hilbertBasis_tsum _ b]
  have hi (i : ι) : ENNReal.ofReal (‖coefficientRestriction Ω R (b i)‖ ^ 2) =
      ∫⁻ x in (Ω : Set (Point d)),
        ENNReal.ofReal (‖𝓕⁻ ((b i).val : Point d → ℂ) x‖ ^ 2) := by
    rw [norm_restriction_sq]
    exact ofReal_integral_eq_lintegral_ofReal
      (integrable_restriction_sq Ω R (b i))
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  simp_rw [hi]
  rw [← lintegral_tsum]
  · have hp (x : Point d) :
        ∑' i, ENNReal.ofReal (‖𝓕⁻ ((b i).val : Point d → ℂ) x‖ ^ 2) =
          ENNReal.ofReal (volume.real (Metric.closedBall (0 : Point d) R)) := by
      simp_rw [← inner_frequencyPlane]
      calc
        _ = ∑' i, ENNReal.ofReal (‖⟪b i, frequencyPlane R x⟫_ℂ‖ ^ 2) := by
          apply tsum_congr
          intro i
          rw [norm_inner_symm]
        _ = _ := by
          rw [hilbertBasis_tsum_ofReal_norm_inner_sq, norm_frequencyPlane_sq]
    simp_rw [hp]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_const hfinite.ne)
      (Filter.Eventually.of_forall fun _ => measureReal_nonneg)]
    simp [mul_comm]
  · intro i
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      ((continuous_inverseFourierIntegral (frequency_integrable
        (frequencySpace_hasSupport (b i)))).norm.pow 2).aemeasurable

end HighDimensionalNeumannPolya.ComplexNeumann
