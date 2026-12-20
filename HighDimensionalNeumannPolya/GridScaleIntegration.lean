module

public import HighDimensionalNeumannPolya.GridScaleSummable

/-! Tonelli for an almost-everywhere finite selection. Only the
individual level charges need to be measurable. -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace HighDimensionalNeumannPolya

theorem integral_le_gridScaleTotal {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {f : P → ℝ} (hfi : Integrable f μ) (hf : ∀ x, 0 ≤ f x)
    {F : GridLevel → P → ℝ} (hi : ∀ e, Integrable (F e) μ) (hp : ∀ e x, 0 ≤ F e x)
    (hcut : ∀ᵐ x ∂μ, ∃ u : Finset GridLevel, f x ≤ ∑ e ∈ u, F e x)
    {B : ℝ} (hb : 0 ≤ B) (h : ∀ e, (∫ x, F e x ∂μ) ≤ e.scale * B) :
    (∫ x, f x ∂μ) ≤ gridScaleTotal * B := by
  have hm : ∀ e, AEMeasurable (fun x => ENNReal.ofReal (F e x)) μ :=
    fun e => (hi e).aemeasurable.ennreal_ofReal
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg gridScaleTotal_pos.le hb)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall hf)]
  calc
    _ ≤ (∫⁻ x, ∑' e, ENNReal.ofReal (F e x) ∂μ) := by
      apply lintegral_mono_ae
      filter_upwards [hcut] with x hx
      obtain ⟨u,hu⟩ := hx
      refine (ENNReal.ofReal_le_ofReal hu).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun e _ => hp e x)]
      exact sum_le_tsum _
    _ = ∑' e, ∫⁻ x, ENNReal.ofReal (F e x) ∂μ := lintegral_tsum hm
    _ ≤ ∑' e : GridLevel, ENNReal.ofReal (e.scale * B) := by
      refine tsum_le_tsum fun e => ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hi e) (Eventually.of_forall (hp e))]
      exact ENNReal.ofReal_le_ofReal (h e)
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun e => mul_nonneg e.scale_pos.le hb)
        (GridLevel.scale_summable.mul_right B), tsum_mul_right]
      rfl

end HighDimensionalNeumannPolya
