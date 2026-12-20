module

public import HighDimensionalNeumannPolya.SphereExponential
public import HighDimensionalNeumannPolya.FrameDisplacement
public import HighDimensionalNeumannPolya.DisplacementGaussian

/-! Arbitrary fixed even moments of a coordinate. Keeping the factor
d^n on the left will also allow very large fixed orders. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}

def frameMomentConstant (n : ℕ) :=
  ((n.factorial : ℝ) / (1/4:ℝ)^n) * gaussianSquareIntegral (1/4)

theorem frameMomentConstant_nonneg (n : ℕ) : 0 ≤ frameMomentConstant n :=
  mul_nonneg (by positivity) (gaussianSquareIntegral_nonneg _)

theorem sphere_even_moment (hd : 0 < d) (i : Fin d) (n : ℕ) :
    (d:ℝ)^n * (∫ θ : UnitSphere d, |(θ : Point d) i| ^ (2*n) ∂sphereAverage d) ≤
      frameMomentConstant n := by
  rw [← integral_const_mul]
  have hp (θ : UnitSphere d) : (d:ℝ)^n * |(θ : Point d) i| ^ (2*n) ≤
      ((n.factorial : ℝ) / (1/4:ℝ)^n) *
        Real.exp (1/4 * (d:ℝ) * (θ : Point d) i ^ 2) := by
    rw [pow_mul,sq_abs,← mul_pow,mul_assoc (1/4:ℝ)]
    exact polynomial_le_scaled_exp n (by norm_num) (by positivity)
  refine (integral_mono (integrable_sphere_continuous (by fun_prop))
    (integrable_sphere_continuous (by fun_prop)) hp).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (integral_sphere_exp_scaled_coordinate_sq_le hd i (by norm_num)) (by positivity)

theorem frame_even_moment (hd : 0 < d) (i : Fin d) (n : ℕ) (x : Point d) :
    (d:ℝ)^n * (∫ U, |(frameIsometry U x) i| ^ (2*n) ∂frameAverage d) ≤
      frameMomentConstant n * ‖x‖ ^ (2*n) := by
  rw [integral_frame_radial hd (fun z => |z i| ^ (2*n)) (by fun_prop) x]
  simp_rw [PiLp.smul_apply,smul_eq_mul,abs_mul,abs_norm,mul_pow]
  rw [integral_const_mul,mul_left_comm,mul_comm (‖x‖ ^ (2*n))]
  exact mul_le_mul_of_nonneg_right (sphere_even_moment hd i n) (by positivity)

end HighDimensionalNeumannPolya
