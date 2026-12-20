module

public import HighDimensionalNeumannPolya.FrozenProductLaw

/-! Comparison under small translations on selected coordinates only.
The cost is exponential in the number of selected coordinates, which
will always be bounded by 24. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped NNReal
namespace HighDimensionalNeumannPolya

theorem frozenDensity_shift_bound {w t : ℝ} (hw : 0 < w) (ht : |t| ≤ w/8) (x : ℝ) :
    frozenDensity w 0 (x+t) ≤ 2 * frozenDensity (2*w) 0 x := by
  by_cases h : frozenDensity w 0 (x+t) = 0
  · rw [h]
    exact mul_nonneg (by norm_num) (frozenDensity_nonneg (by positivity) _ _)
  have hxt := frozenDensity_abs hw 0 h
  have hx : |x| ≤ 5*w/8 := by
    have hh := abs_sub (x+t) t
    rw [add_sub_cancel_right] at hh
    rw [sub_zero] at hxt
    linarith only [hxt,ht,hh]
  have hd : |x/(2*w)| ≤ 5/16 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2*w), div_le_iff₀ (by positivity)]
    linarith
  have he : frozenBump (x/(2*w)) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    have hs := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs] at hs
    linarith
  simp only [frozenDensity, frozenProfile, sub_zero, he, mul_one]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
    (inv_nonneg.mpr frozenBump_mass.le) (Real.smoothTransition.le_one _)) (inv_pos.mpr hw).le)
  exact le_of_eq (by field_simp)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → ℝ}

def widerWidths (w : ι → ℝ) (I : Finset ι) (i : ι) := if i ∈ I then 2*w i else w i

omit [Fintype ι] in
theorem widerWidths_pos (hw : ∀ i, 0 < w i) (I : Finset ι) (i : ι) :
    0 < widerWidths w I i := by
  unfold widerWidths
  split
  · exact mul_pos (by norm_num) (hw i)
  · exact hw i

theorem frozenProduct_shift_bound (hw : ∀ i, 0 < w i) (I : Finset ι)
    (t : EuclideanSpace ℝ ι) (ht : ∀ i, |t i| ≤ w i/8) (hz : ∀ i ∉ I, t i = 0)
    (x : EuclideanSpace ℝ ι) :
    frozenProductDensity w (x+t) ≤
      2^I.card * frozenProductDensity (widerWidths w I) x := by
  have he : (2:ℝ)^I.card = ∏ i : ι, (if i ∈ I then (2:ℝ) else 1) := by
    rw [← Finset.prod_filter]
    simp
  rw [he, frozenProductDensity, frozenProductDensity, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀ (fun i _ => frozenDensity_nonneg (hw i) _ _)
  intro i _
  by_cases h : i ∈ I
  · simp only [PiLp.add_apply, widerWidths, h, ite_true]
    exact frozenDensity_shift_bound (hw i) (ht i) _
  · simp [widerWidths,h,hz i h]

omit [DecidableEq ι] in
theorem integral_frozenProductLaw (hw : ∀ i, 0 < w i) (f : EuclideanSpace ℝ ι → ℝ) :
    (∫ x, f x ∂frozenProductLaw w) = ∫ x, frozenProductDensity w x * f x := by
  rw [frozenProductLaw, integral_withDensity_eq_integral_toReal_smul₀
    (frozenProduct_smooth w).continuous.measurable.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (frozenProduct_nonneg hw _), smul_eq_mul]

theorem integral_frozenProduct_shift_le (hw : ∀ i, 0 < w i) (I : Finset ι)
    (t : EuclideanSpace ℝ ι) (ht : ∀ i, |t i| ≤ w i/8) (hz : ∀ i ∉ I, t i = 0)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : Measurable f) (hp : ∀ x, 0 ≤ f x)
    {M : ℝ} (hm : ∀ x, f x ≤ M) :
    (∫ x, f x ∂frozenProductLaw w) ≤
      2^I.card * ∫ x, f (x+t) ∂frozenProductLaw (widerWidths w I) := by
  have hwi := widerWidths_pos hw I
  have hi : Integrable (fun x => frozenProductDensity (widerWidths w I) x * f (x+t)) := by
    refine ((frozenProduct_integrable hwi).norm.mul_const M).mono'
      (((frozenProduct_smooth _).continuous.measurable.mul
        (hf.comp (measurable_id.add measurable_const))).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hp _)]
    exact mul_le_mul_of_nonneg_left (hm _) (norm_nonneg _)
  rw [integral_frozenProductLaw hw, integral_frozenProductLaw hwi,
    ← integral_const_mul, ← integral_add_right_eq_self (μ := volume)
      (fun x => frozenProductDensity w x * f x) t]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x =>
    mul_nonneg (frozenProduct_nonneg hw _) (hp _)) (hi.const_mul _) ?_
  exact Eventually.of_forall fun x => by
    dsimp only
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (frozenProduct_shift_bound hw I t ht hz x) (hp _)

end HighDimensionalNeumannPolya
