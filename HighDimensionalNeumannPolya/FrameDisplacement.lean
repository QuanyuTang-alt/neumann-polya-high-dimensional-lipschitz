module

public import HighDimensionalNeumannPolya.GaussianRadiusLaw
public import HighDimensionalNeumannPolya.RadialSphereCoupling

/-!
Exact second moments and first absolute-moment bounds for Haar frame
coordinates, followed by the O(|x-y|²/d) regularization edge estimate
used in angular transport. The same frame acts at both endpoints.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped InnerProductSpace BigOperators NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

theorem integrable_frame_continuous {f : OrthogonalFrame d → ℝ} (hf : Continuous f) :
    Integrable f (frameAverage d) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem integral_frame_inner_sq (hd : 0 < d) (x e : Point d) :
    (∫ U, ⟪frameIsometry U x, e⟫_ℝ ^ 2 ∂frameAverage d) =
      ‖x‖ ^ 2 * ‖e‖ ^ 2 / d := by
  rw [integral_frame_radial hd (fun z => ⟪z, e⟫_ℝ ^ 2) (by fun_prop) x]
  simp_rw [real_inner_smul_left, mul_pow]
  rw [integral_const_mul, integral_sphere_inner_sq hd e]
  ring

theorem integral_frame_abs_inner_le (hd : 0 < d) (x e : Point d) :
    (∫ U, |⟪frameIsometry U x, e⟫_ℝ| ∂frameAverage d) ≤
      ‖x‖ * ‖e‖ / Real.sqrt d := by
  rw [integral_frame_radial hd (fun z => |⟪z, e⟫_ℝ|) (by fun_prop) x]
  simp_rw [real_inner_smul_left, abs_mul, abs_norm]
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (integral_sphere_abs_inner_le hd e)
    (norm_nonneg x)).trans_eq (by ring)

theorem integral_frame_coordinate_sq (hd : 0 < d) (x : Point d) (i : Fin d) :
    (∫ U, (frameIsometry U x) i ^ 2 ∂frameAverage d) = ‖x‖ ^ 2 / d := by
  have h := integral_frame_inner_sq hd x (EuclideanSpace.basisFun (Fin d) ℝ i)
  simpa only [EuclideanSpace.inner_basisFun_real,
    (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one i, one_pow, mul_one] using h

theorem integral_frame_coordinate_abs_le (hd : 0 < d) (x : Point d) (i : Fin d) :
    (∫ U, |(frameIsometry U x) i| ∂frameAverage d) ≤ ‖x‖ / Real.sqrt d := by
  have h := integral_frame_abs_inner_le hd x (EuclideanSpace.basisFun (Fin d) ℝ i)
  simpa only [EuclideanSpace.inner_basisFun_real,
    (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one i, mul_one] using h

theorem integral_frame_regularization_sub_sq_le (hd : 0 < d)
    (ε : ℝ≥0) (x y : Point d) :
    (∫ U,
      (ComplexNeumann.regularization ε (momentumToFrequency (frameIsometry U x)) -
        ComplexNeumann.regularization ε (momentumToFrequency (frameIsometry U y))) ^ 2
          ∂frameAverage d) ≤ 1600 * (ε : ℝ) ^ 2 * ‖x - y‖ ^ 2 / d := by
  have hi (i : Fin d) : Integrable (fun U : OrthogonalFrame d =>
      ComplexNeumann.decayWeight i.val * (frameIsometry U (x - y)) i ^ 2)
      (frameAverage d) := integrable_frame_continuous
        (continuous_const.mul (((PiLp.continuous_apply 2 _ i).comp
          (continuous_frame_apply (x - y))).pow 2))
  have hpoint (U : OrthogonalFrame d) :
      (ComplexNeumann.regularization ε (momentumToFrequency (frameIsometry U x)) -
        ComplexNeumann.regularization ε (momentumToFrequency (frameIsometry U y))) ^ 2 ≤
        800 * (ε : ℝ) ^ 2 *
          ∑ i : Fin d, ComplexNeumann.decayWeight i.val *
            (frameIsometry U (x - y)) i ^ 2 := by
    have h := ComplexNeumann.regularization_sub_sq_le_weighted_coordinates ε
      (momentumToFrequency (frameIsometry U x)) (momentumToFrequency (frameIsometry U y))
    simpa only [physicalMomentum_momentumToFrequency, map_sub, PiLp.sub_apply] using h
  have hil : Integrable (fun U : OrthogonalFrame d =>
      (ComplexNeumann.regularization ε (momentumToFrequency (frameIsometry U x)) -
        ComplexNeumann.regularization ε (momentumToFrequency (frameIsometry U y))) ^ 2)
      (frameAverage d) := by
    apply integrable_frame_continuous
    apply Continuous.pow
    exact (((ComplexNeumann.regularization_continuous ε).comp
      (momentumToFrequency_continuous.comp (continuous_frame_apply x))).sub
        ((ComplexNeumann.regularization_continuous ε).comp
          (momentumToFrequency_continuous.comp (continuous_frame_apply y))))
  have h := integral_mono hil
    ((integrable_finsetSum _ (fun i _ => hi i)).const_mul (800 * (ε : ℝ) ^ 2)) hpoint
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)] at h
  simp_rw [integral_const_mul, integral_frame_coordinate_sq hd, ← Finset.sum_mul] at h
  have hb := mul_le_mul_of_nonneg_right (ComplexNeumann.sum_decayWeight_le_two d)
    (div_nonneg (sq_nonneg ‖x - y‖) (Nat.cast_nonneg d : (0 : ℝ) ≤ d))
  exact h.trans ((mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ 800 * (ε : ℝ) ^ 2)).trans_eq (by ring))

end HighDimensionalNeumannPolya
