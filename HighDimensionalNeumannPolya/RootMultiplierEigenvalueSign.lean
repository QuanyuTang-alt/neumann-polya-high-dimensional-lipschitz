module

public import HighDimensionalNeumannPolya.DenominatorEigenvalueSign
public import HighDimensionalNeumannPolya.PatchedDenominatorResolvent

/-!
The eigenvalue sign for genuine L² denominator-root multipliers, including
the original localization by a real angular symbol. Patching the
denominator off that fixed support preserves the literal sandwich.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace NNReal Classical

namespace HighDimensionalNeumannPolya

variable {α : Type*} [MeasurableSpace α]

theorem BoundedSymbol.inner_operator_re_lower (m : BoundedSymbol α) (μ : Measure α)
    {c : ℝ} (hm : ∀ᵐ x ∂μ, c ≤ (m.symbol x).re) (f : Lp ℂ 2 μ) :
    c * ‖f‖ ^ 2 ≤ (⟪f, m.operator μ f⟫_ℂ).re := by
  have hi := L2.integrable_inner (𝕜 := ℂ) f (m.operator μ f)
  have hi₀ := L2.integrable_inner (𝕜 := ℂ) f f
  have he₀ : Integrable (fun x => ‖f x‖ ^ 2) μ := by
    convert hi₀.re using 1
    funext x
    exact InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (f x)
  have he : (⟪f, m.operator μ f⟫_ℂ).re =
      ∫ x, (⟪f x, m.operator μ f x⟫_ℂ).re ∂μ := by
    rw [L2.inner_def]
    exact (integral_re hi).symm
  rw [he, ← l2_norm_sq_integral μ f, ← integral_const_mul]
  apply integral_mono_ae (he₀.const_mul c) hi.re
  filter_upwards [hm, m.operator_coeFn μ f] with x hx hf
  rw [hf]
  have hscalar : RCLike.re (⟪f x, m.symbol x * f x⟫_ℂ) =
      RCLike.re (m.symbol x) * ‖f x‖ ^ 2 := by
    change RCLike.re (⟪f x, m.symbol x • f x⟫_ℂ) = _
    simp only [inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.mul_re,
      RCLike.re_ofReal_pow, RCLike.im_ofReal_pow, mul_zero, sub_zero]
  rw [hscalar]
  exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

theorem rootMultiplier_eigenvalue_im_neg (μ : Measure α) (m : BoundedSymbol α)
    {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    (hm : ∀ x, δ ^ 2 ≤ (m.symbol x).re)
    (him : ∀ᵐ x ∂μ, c ≤ (m.symbol x).im)
    (Z : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hZ : IsSelfAdjoint Z)
    {z : ℂ} {f : Lp ℂ 2 μ} (hf : f ≠ 0)
    (heigen : (Ring.inverse ((boundedSymbolComplexRoot m).operator μ) * Z *
      Ring.inverse ((boundedSymbolComplexRoot m).operator μ)) f = z • f)
    (hz : 0 < z.re) : z.im < 0 := by
  refine denominatorSandwich_eigenvalue_im_neg _ Z
    (boundedSymbolComplexRoot_isUnit μ m hδ hm) hZ ?_ ?_ hf heigen hz
  · intro w hw
    rw [boundedSymbolComplexRoot_operator_square]
    exact (mul_pos (sq_pos_of_pos hδ) (sq_pos_of_pos (norm_pos_iff.mpr hw))).trans_le
      (m.inner_operator_re_lower μ (Filter.Eventually.of_forall hm) w)
  · intro w hw
    rw [boundedSymbolComplexRoot_operator_square]
    exact (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hw))).trans_le
      (m.inner_operator_im_lower μ him w)

theorem patchedDenominator_localized_eigenvalue_im_neg (μ : Measure α)
    (s : Set α) (hs : MeasurableSet s) (q : α → ℂ) (hq : Measurable q)
    (q₀ : ℂ) (K : ℝ≥0) (hK : ∀ x ∈ s, ‖q x‖ ≤ K)
    {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    (hfre : ∀ x ∈ s, δ ^ 2 ≤ (q x).re) (hqre : δ ^ 2 ≤ q₀.re)
    (hfim : ∀ x ∈ s, c ≤ (q x).im) (hqim : c ≤ q₀.im)
    (b J : BoundedSymbol α) (hb : ∀ x ∉ s, b.symbol x = 0)
    (hbreal : ∀ x, (starRingEnd ℂ) (b.symbol x) = b.symbol x)
    (hJ : ∀ x ∈ s, J.symbol x = (Complex.sqrt (q x))⁻¹)
    (Z : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hZ : IsSelfAdjoint Z)
    {z : ℂ} {f : Lp ℂ 2 μ} (hf : f ≠ 0)
    (heigen : (J.operator μ * b.operator μ * Z * b.operator μ * J.operator μ) f = z • f)
    (hz : 0 < z.re) : z.im < 0 := by
  let m := patchedDenominatorSymbol s hs q hq q₀ K hK
  have hm := patchedDenominator_re_lower s hs q hq q₀ K hK hfre hqre
  have hi := patchedDenominator_im_lower s hs q hq q₀ K hK hfim hqim
  have hbself := b.operator_selfAdjoint μ hbreal
  have hmid : IsSelfAdjoint (b.operator μ * Z * b.operator μ) := by
    simp only [isSelfAdjoint_iff, star_mul, hbself.star_eq, hZ.star_eq, mul_assoc]
  have hleft := patchedDenominator_localized_inverse_eq μ s hs q hq q₀ K hK hδ hm b J hb hJ
  have hright : b.operator μ * Ring.inverse ((boundedSymbolComplexRoot m).operator μ) =
      b.operator μ * J.operator μ := by
    rw [boundedSymbolComplexRoot_inverse_eq μ m hδ hm,
      boundedSymbol_operator_mul_comm μ, ← boundedSymbolComplexRoot_inverse_eq μ m hδ hm,
      hleft, boundedSymbol_operator_mul_comm μ J b]
  apply rootMultiplier_eigenvalue_im_neg μ m hδ hc hm
    (Filter.Eventually.of_forall hi) _ hmid hf _ hz
  simpa only [mul_assoc, ← hleft, ← hright] using heigen

end HighDimensionalNeumannPolya
