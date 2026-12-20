module

public import HighDimensionalNeumannPolya.GaussianAngularCoupling

/-!
The source's smooth joint angular insertion has a squared Haar edge
bound of order |x-y|^2/d, with one and the same orthogonal frame at
both endpoints. The modulation-box specialization is uniform in r.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

theorem angularProfile_sub_sq_le (ε : ℝ≥0) (r x y : Point d)
    {a : ℝ × ℝ → ℝ} {K : ℝ≥0} (ha : LipschitzWith K a) :
    (angularProfile ε r a x - angularProfile ε r a y) ^ 2 ≤
      2 * (K : ℝ) ^ 2 *
        ((ComplexNeumann.regularization ε (momentumToFrequency x) -
          ComplexNeumann.regularization ε (momentumToFrequency y)) ^ 2 +
          ⟪x - y, r⟫_ℝ ^ 2) := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (angularProfile_sub_le ε r x y ha) 2
  rw [sq_abs, mul_pow] at h
  have he (u v : ℝ) : (|u| + |v|) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by
    nlinarith only [sq_nonneg (|u| - |v|), sq_abs u, sq_abs v]
  exact h.trans ((mul_le_mul_of_nonneg_left (he _ _) (sq_nonneg (K : ℝ))).trans_eq
    (by ring))

theorem integral_frame_angularProfile_sub_sq_le (hd : 0 < d)
    (ε : ℝ≥0) (r x y : Point d) {a : ℝ × ℝ → ℝ} {K : ℝ≥0}
    (ha : LipschitzWith K a) :
    (∫ U, (angularProfile ε r a (frameIsometry U x) -
      angularProfile ε r a (frameIsometry U y)) ^ 2 ∂frameAverage d) ≤
      2 * (K : ℝ) ^ 2 * (1600 * (ε : ℝ) ^ 2 + ‖r‖ ^ 2) * ‖x - y‖ ^ 2 / d := by
  have hi₁ : Integrable (fun U : OrthogonalFrame d =>
      (ComplexNeumann.regularization ε (momentumToFrequency (frameIsometry U x)) -
        ComplexNeumann.regularization ε (momentumToFrequency (frameIsometry U y))) ^ 2)
      (frameAverage d) :=
    integrable_frame_continuous (show Continuous _ from
      (((ComplexNeumann.regularization_continuous ε).comp
        (momentumToFrequency_continuous.comp (continuous_frame_apply x))).sub
      ((ComplexNeumann.regularization_continuous ε).comp
        (momentumToFrequency_continuous.comp (continuous_frame_apply y)))) |>.pow 2)
  have hi₂ : Integrable (fun U : OrthogonalFrame d =>
      ⟪frameIsometry U (x - y), r⟫_ℝ ^ 2) (frameAverage d) :=
    integrable_frame_continuous
      (((continuous_frame_apply (x - y)).inner continuous_const).pow 2)
  have hil : Integrable (fun U : OrthogonalFrame d =>
      (angularProfile ε r a (frameIsometry U x) -
        angularProfile ε r a (frameIsometry U y)) ^ 2) (frameAverage d) :=
    integrable_frame_continuous (show Continuous _ from
      (((continuous_angularProfile ε r ha.continuous).comp (continuous_frame_apply x)).sub
        ((continuous_angularProfile ε r ha.continuous).comp (continuous_frame_apply y))).pow 2)
  have h : (∫ U, (angularProfile ε r a (frameIsometry U x) -
      angularProfile ε r a (frameIsometry U y)) ^ 2 ∂frameAverage d) ≤
      ∫ U, 2 * (K : ℝ) ^ 2 *
        ((ComplexNeumann.regularization ε (momentumToFrequency (frameIsometry U x)) -
          ComplexNeumann.regularization ε (momentumToFrequency (frameIsometry U y))) ^ 2 +
            ⟪frameIsometry U (x - y), r⟫_ℝ ^ 2) ∂frameAverage d :=
    integral_mono hil ((hi₁.add hi₂).const_mul _) (fun U => by
      simpa only [map_sub] using angularProfile_sub_sq_le ε r
        (frameIsometry U x) (frameIsometry U y) ha)
  rw [integral_const_mul, integral_add hi₁ hi₂, integral_frame_inner_sq hd] at h
  exact h.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (integral_frame_regularization_sub_sq_le hd ε x y) (le_refl _))
      (by positivity : 0 ≤ 2 * (K : ℝ) ^ 2)).trans_eq (by ring))

theorem integral_frame_angularProfile_source_sub_sq_le (hd : 0 < d)
    (ε : ℝ≥0) (r x y : Point d) {a : ℝ × ℝ → ℝ} {K : ℝ≥0}
    (ha : LipschitzWith K a)
    (hr : ∀ i : Fin d, |r i| ≤ ε * ComplexNeumann.decayWeight i.val) :
    (∫ U, (angularProfile ε r a (frameIsometry U x) -
      angularProfile ε r a (frameIsometry U y)) ^ 2 ∂frameAverage d) ≤
      3208 * (K : ℝ) ^ 2 * (ε : ℝ) ^ 2 * ‖x - y‖ ^ 2 / d := by
  have h := pow_le_pow_left₀ (norm_nonneg r)
    (ComplexNeumann.norm_translation_le ε r hr) 2
  have hsum : 1600 * (ε : ℝ) ^ 2 + ‖r‖ ^ 2 ≤ 1604 * (ε : ℝ) ^ 2 := by
    nlinarith only [h]
  exact (integral_frame_angularProfile_sub_sq_le hd ε r x y ha).trans
    ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum
        (by positivity : 0 ≤ 2 * (K : ℝ) ^ 2)) (sq_nonneg ‖x - y‖))
      (Nat.cast_nonneg d : (0 : ℝ) ≤ d)).trans_eq (by ring))

end HighDimensionalNeumannPolya
