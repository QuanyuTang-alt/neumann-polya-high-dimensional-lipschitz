module

public import HighDimensionalNeumannPolya.DirectionalMoments

/-! Haar averaging converts Gaussian coordinate moments into a
radial heat-loss integral, with the appropriate power of d. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}

variable {a : ℝ} {F : Point d → ℝ} {n : ℕ}

theorem axisMoment_frame (hd : 0 < d) (a : ℝ) (n : ℕ) (i : Fin d) (x : Point d) :
    (d:ℝ)^n * (∫ U, axisMoment a n i (frameIsometry U x) ∂frameAverage d) ≤
      frameMomentConstant n * radialMoment a n x := by
  have h (U : OrthogonalFrame d) : physicalMomentum (frameIsometry U x) =
      frameIsometry U (physicalMomentum x) := by rw [physicalMomentum,physicalMomentum,map_smul]
  have he (U : OrthogonalFrame d) : momentumLength (frameIsometry U x) = momentumLength x :=
    by rw [momentumLength,(frameIsometry U).norm_map,momentumLength]
  simp_rw [axisMoment,h,he,radialMoment]
  rw [integral_mul_const,← mul_assoc,← mul_assoc,← norm_physicalMomentum_eq_length x]
  exact mul_le_mul_of_nonneg_right (frame_even_moment hd i n (physicalMomentum x)) (Real.exp_pos _).le

theorem movingMoment_integrable (ha : 0 < a) (n : ℕ) (hi : Integrable F) (i : Fin d) :
    Integrable (movingMoment F a n i) (frameAverage d) :=
  (movingMoment_joint ha n hi i).integral_prod_left

theorem movingMoment_nonneg (hn : ∀ x, 0 ≤ F x) (a : ℝ) (n : ℕ) (i : Fin d)
    (U : OrthogonalFrame d) : 0 ≤ movingMoment F a n i U :=
  integral_nonneg fun _ => mul_nonneg (axisMoment_nonneg _ _ _ _) (hn _)

theorem movingMoment_average (hd : 0 < d) (ha : 0 < a) (n : ℕ)
    (hi : Integrable F) (hn : ∀ x, 0 ≤ F x) (i : Fin d) :
    (d:ℝ)^n * (∫ U, movingMoment F a n i U ∂frameAverage d) ≤
      frameMomentConstant n * (∫ x, radialMoment a n x * F x) := by
  have hj := movingMoment_joint ha n hi i
  rw [show movingMoment F a n i = fun U => ∫ x, axisMoment a n i (frameIsometry U x)*F x
        from rfl,integral_integral_swap hj,← integral_const_mul,← integral_const_mul]
  apply integral_mono (hj.integral_prod_right.const_mul _)
    ((radialMoment_integrable ha n hi).const_mul _)
  intro x
  dsimp only [Function.uncurry]
  rw [integral_mul_const,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (axisMoment_frame hd a n i x) (hn x)

end HighDimensionalNeumannPolya
