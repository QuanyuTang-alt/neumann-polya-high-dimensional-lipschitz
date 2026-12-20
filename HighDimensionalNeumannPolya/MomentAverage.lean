module

public import HighDimensionalNeumannPolya.TraceDistributionFubini

/-! Averaging scalar relative errors over probability laws. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter

namespace HighDimensionalNeumannPolya

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f g : α → ℝ} {a K : ℝ}

theorem abs_probability_integral_sub_le (hf : Integrable f μ) (hg : Integrable g μ)
    (he : ∀ᵐ x ∂μ, |f x - a| ≤ g x) :
    |(∫ x, f x ∂μ) - a| ≤ ∫ x, g x ∂μ := by
  have hi := hf.sub (integrable_const a)
  have hb := (norm_integral_le_integral_norm (μ := μ) (fun x => f x - a)).trans
    (integral_mono_ae hi.norm hg (he.mono fun _ hx => by simpa only [Real.norm_eq_abs] using hx))
  rwa [integral_sub hf (integrable_const _), integral_const, probReal_univ, one_smul,
    Real.norm_eq_abs] at hb

theorem abs_probability_integral_sub_le_const (hf : Integrable f μ)
    (he : ∀ᵐ x ∂μ, |f x - a| ≤ K) :
    |(∫ x, f x ∂μ) - a| ≤ K := by
  have hb := abs_probability_integral_sub_le hf (integrable_const K) he
  rwa [integral_const, probReal_univ, one_smul] at hb

end HighDimensionalNeumannPolya
