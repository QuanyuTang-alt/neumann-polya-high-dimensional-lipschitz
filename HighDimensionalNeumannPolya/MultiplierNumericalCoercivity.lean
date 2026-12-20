module

public import HighDimensionalNeumannPolya.L2Multiplier
public import HighDimensionalNeumannPolya.ImaginaryCoerciveInverse
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
A lower bound on the imaginary part of a genuine measurable multiplier
gives the same lower bound on its L² numerical range. The measure can
be a restriction to an angular support. Self-adjoint perturbations
therefore have genuine bounded inverses.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

variable {α : Type*} [MeasurableSpace α]

theorem l2_norm_sq_integral (μ : Measure α) (f : Lp ℂ 2 μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  have hinner := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) f
  rw [L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)] at hinner
  apply (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)).trans hinner.symm
  exact InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (f x)

theorem BoundedSymbol.inner_operator_im_lower (m : BoundedSymbol α) (μ : Measure α)
    {c : ℝ} (hm : ∀ᵐ x ∂μ, c ≤ (m.symbol x).im) (f : Lp ℂ 2 μ) :
    c * ‖f‖ ^ 2 ≤ (⟪f, m.operator μ f⟫_ℂ).im := by
  have hi := L2.integrable_inner (𝕜 := ℂ) f (m.operator μ f)
  have hi₀ := L2.integrable_inner (𝕜 := ℂ) f f
  have he₀ : Integrable (fun x => ‖f x‖ ^ 2) μ := by
    convert hi₀.re using 1
    funext x
    exact InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (f x)
  have he : (⟪f, m.operator μ f⟫_ℂ).im =
      ∫ x, (⟪f x, m.operator μ f x⟫_ℂ).im ∂μ := by
    rw [L2.inner_def]
    exact (integral_im hi).symm
  rw [he, ← l2_norm_sq_integral μ f, ← integral_const_mul]
  apply integral_mono_ae (he₀.const_mul c) hi.im
  filter_upwards [hm, m.operator_coeFn μ f] with x hx hf
  rw [hf]
  have hscalar : RCLike.im (⟪f x, m.symbol x * f x⟫_ℂ) =
      RCLike.im (m.symbol x) * ‖f x‖ ^ 2 := by
    change RCLike.im (⟪f x, m.symbol x • f x⟫_ℂ) = _
    simp only [inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.mul_im,
      RCLike.re_ofReal_pow, RCLike.im_ofReal_pow, mul_zero, zero_add]
  rw [hscalar]
  exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

theorem BoundedSymbol.selfAdjoint_perturbation_inverse (m : BoundedSymbol α)
    (μ : Measure α) (Z : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hZ : IsSelfAdjoint Z)
    {c : ℝ≥0} (hc : 0 < c) (hm : ∀ᵐ x ∂μ, (c : ℝ) ≤ (m.symbol x).im) :
    IsUnit (m.operator μ - Z) ∧
      ‖Ring.inverse (m.operator μ - Z)‖ ≤ (c : ℝ)⁻¹ :=
  imaginaryCoercivity_selfAdjoint_perturbation_inverse (m.operator μ) Z hZ hc
    (m.inner_operator_im_lower μ hm)

end HighDimensionalNeumannPolya
