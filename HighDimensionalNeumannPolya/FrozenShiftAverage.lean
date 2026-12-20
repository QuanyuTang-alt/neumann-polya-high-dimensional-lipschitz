module

public import HighDimensionalNeumannPolya.FrozenShiftMajorant

/-! Averaging a translated majorant. An estimate on all the small
slices implies a bound for the fixed primary product law. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
namespace HighDimensionalNeumannPolya

theorem frozenProduct_average_via_shift {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (I : Finset ι)
    {P : Type*} [MeasurableSpace P] (μ : Measure P) [IsProbabilityMeasure μ]
    {t : P → EuclideanSpace ℝ ι} (ht : Measurable t)
    (hsmall : ∀ᵐ x ∂μ, ∀ i, |t x i| ≤ w i/8) (hz : ∀ x i, i ∉ I → t x i = 0)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : Measurable f) (hp : ∀ x, 0 ≤ f x)
    {M : ℝ} (hm : ∀ x, f x ≤ M) {B : ℝ}
    (hb : ∀ y : EuclideanSpace ℝ ι, (∀ i, |y i| ≤ widerWidths w I i / 2) →
      (∫ x, f (y + t x) ∂μ) ≤ B) :
    (∫ y, f y ∂frozenProductLaw w) ≤ 2^I.card * B := by
  let ν := frozenProductLaw (widerWidths w I)
  let hν : IsProbabilityMeasure ν := frozenProduct_probability (widerWidths_pos hw I)
  have hi : Integrable (fun p : P × EuclideanSpace ℝ ι => f (p.2 + t p.1)) (μ.prod ν) := by
    refine (integrable_const M).mono'
      ((hf.comp (measurable_snd.add (ht.comp measurable_fst))).aestronglyMeasurable)
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (hp _)]
    exact hm _
  have hpt : ∀ᵐ x ∂μ, (∫ y, f y ∂frozenProductLaw w) ≤
      2^I.card * ∫ y, f (y + t x) ∂ν := by
    filter_upwards [hsmall] with x hx
    exact integral_frozenProduct_shift_le hw I (t x) hx (hz x) hf hp hm
  have hh := integral_mono_ae (integrable_const _) (hi.integral_prod_left.const_mul _) hpt
  simp only [integral_const, probReal_univ, one_smul] at hh
  rw [integral_const_mul, integral_integral_swap hi] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hy : ∀ᵐ y ∂ν, (∫ x, f (y + t x) ∂μ) ≤ B :=
    (frozenProduct_ae (widerWidths_pos hw I)).mono hb
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono_ae hi.integral_prod_right (integrable_const _) hy

end HighDimensionalNeumannPolya
