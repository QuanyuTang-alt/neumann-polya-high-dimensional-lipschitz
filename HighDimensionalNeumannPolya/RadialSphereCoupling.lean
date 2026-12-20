module

public import HighDimensionalNeumannPolya.SphereAverage
public import HighDimensionalNeumannPolya.GaussianMoments
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
Coupling two radii with the same actual spherical direction. The
coordinate regularization changes by O(|ρ-σ|/sqrt d) in spherical
mean and by O(|ρ-σ|²/d) in squared mean, uniformly in the radii.
This does not assert the full Haar-frame/Gaussian trace comparison.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped InnerProductSpace BigOperators NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem integrable_sphere_continuous {f : UnitSphere d → ℝ} (hf : Continuous f) :
    Integrable f (sphereAverage d) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem integral_sphere_coordinate_sq (hd : 0 < d) (i : Fin d) :
    (∫ θ : UnitSphere d, (θ : Point d) i ^ 2 ∂sphereAverage d) = (d : ℝ)⁻¹ := by
  have h := integral_sphere_inner_unit_sq hd (EuclideanSpace.basisFun (Fin d) ℝ i)
    ((EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one i)
  simpa only [EuclideanSpace.inner_basisFun_real] using h

theorem integral_sphere_coordinate_abs_le (hd : 0 < d) (i : Fin d) :
    (∫ θ : UnitSphere d, |(θ : Point d) i| ∂sphereAverage d) ≤ (Real.sqrt (d : ℝ))⁻¹ := by
  have h := integral_sphere_abs_inner_le hd (EuclideanSpace.basisFun (Fin d) ℝ i)
  rw [(EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one i] at h
  simpa only [EuclideanSpace.inner_basisFun_real, one_div] using h

theorem regularization_same_direction_sub_le (ε : ℝ≥0) (ρ σ : ℝ) (θ : UnitSphere d) :
    |regularization ε (momentumToFrequency (ρ • (θ : Point d))) -
        regularization ε (momentumToFrequency (σ • (θ : Point d)))| ≤
      20 * ε * |ρ - σ| * ∑ i : Fin d, decayWeight i.val * |(θ : Point d) i| := by
  have h := regularization_sub_le_coordinates ε
    (momentumToFrequency (ρ • (θ : Point d))) (momentumToFrequency (σ • (θ : Point d)))
  simp only [physicalMomentum_momentumToFrequency, PiLp.smul_apply, smul_eq_mul,
    ← sub_mul, abs_mul] at h
  have he : (∑ i : Fin d, decayWeight i.val * (|ρ - σ| * |(θ : Point d) i|)) =
      |ρ - σ| * ∑ i : Fin d, decayWeight i.val * |(θ : Point d) i| := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he, ← mul_assoc] at h
  exact h

theorem regularization_same_direction_sub_sq_le (ε : ℝ≥0) (ρ σ : ℝ) (θ : UnitSphere d) :
    (regularization ε (momentumToFrequency (ρ • (θ : Point d))) -
        regularization ε (momentumToFrequency (σ • (θ : Point d)))) ^ 2 ≤
      800 * (ε : ℝ) ^ 2 * (ρ - σ) ^ 2 *
        ∑ i : Fin d, decayWeight i.val * (θ : Point d) i ^ 2 := by
  have h := regularization_sub_sq_le_weighted_coordinates ε
    (momentumToFrequency (ρ • (θ : Point d))) (momentumToFrequency (σ • (θ : Point d)))
  simp only [physicalMomentum_momentumToFrequency, PiLp.smul_apply, smul_eq_mul,
    ← sub_mul, mul_pow] at h
  have he : (∑ i : Fin d, decayWeight i.val * ((ρ - σ) ^ 2 * (θ : Point d) i ^ 2)) =
      (ρ - σ) ^ 2 * ∑ i : Fin d, decayWeight i.val * (θ : Point d) i ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he, ← mul_assoc] at h
  exact h

theorem integral_regularization_same_direction_sub_le (hd : 0 < d)
    (ε : ℝ≥0) (ρ σ : ℝ) :
    (∫ θ : UnitSphere d,
      |regularization ε (momentumToFrequency (ρ • (θ : Point d))) -
        regularization ε (momentumToFrequency (σ • (θ : Point d)))|
          ∂sphereAverage d) ≤ 40 * ε * |ρ - σ| / Real.sqrt d := by
  have hi (i : Fin d) : Integrable (fun θ : UnitSphere d =>
      decayWeight i.val * |(θ : Point d) i|) (sphereAverage d) :=
    integrable_sphere_continuous (by fun_prop)
  have h := integral_mono (integrable_sphere_continuous (by
    apply Continuous.abs
    apply Continuous.sub
    · exact (regularization_continuous ε).comp (momentumToFrequency_continuous.comp
        (continuous_subtype_val.const_smul ρ))
    · exact (regularization_continuous ε).comp (momentumToFrequency_continuous.comp
        (continuous_subtype_val.const_smul σ))))
    ((integrable_finsetSum _ (fun i _ => hi i)).const_mul (20 * ε * |ρ - σ|))
    (regularization_same_direction_sub_le ε ρ σ)
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)] at h
  simp_rw [integral_const_mul] at h
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (integral_sphere_coordinate_abs_le hd i)
      (decayWeight_pos i.val).le)
  rw [← Finset.sum_mul] at hs
  have hb := mul_le_mul_of_nonneg_right (sum_decayWeight_le_two d)
    (inv_nonneg.mpr (Real.sqrt_nonneg (d : ℝ)))
  exact h.trans ((mul_le_mul_of_nonneg_left (hs.trans hb)
    (by positivity : 0 ≤ 20 * ε * |ρ - σ|)).trans_eq (by ring))

theorem integral_regularization_same_direction_sub_sq_le (hd : 0 < d)
    (ε : ℝ≥0) (ρ σ : ℝ) :
    (∫ θ : UnitSphere d,
      (regularization ε (momentumToFrequency (ρ • (θ : Point d))) -
        regularization ε (momentumToFrequency (σ • (θ : Point d)))) ^ 2
          ∂sphereAverage d) ≤ 1600 * (ε : ℝ) ^ 2 * (ρ - σ) ^ 2 / d := by
  have hi (i : Fin d) : Integrable (fun θ : UnitSphere d =>
      decayWeight i.val * (θ : Point d) i ^ 2) (sphereAverage d) :=
    integrable_sphere_continuous (by fun_prop)
  have h := integral_mono (integrable_sphere_continuous (by
    apply Continuous.pow
    apply Continuous.sub
    · exact (regularization_continuous ε).comp (momentumToFrequency_continuous.comp
        (continuous_subtype_val.const_smul ρ))
    · exact (regularization_continuous ε).comp (momentumToFrequency_continuous.comp
        (continuous_subtype_val.const_smul σ))))
    ((integrable_finsetSum _ (fun i _ => hi i)).const_mul
      (800 * (ε : ℝ) ^ 2 * (ρ - σ) ^ 2))
    (regularization_same_direction_sub_sq_le ε ρ σ)
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)] at h
  simp_rw [integral_const_mul, integral_sphere_coordinate_sq hd, ← Finset.sum_mul] at h
  have hb := mul_le_mul_of_nonneg_right (sum_decayWeight_le_two d)
    (inv_nonneg.mpr (Nat.cast_nonneg d : (0 : ℝ) ≤ d))
  exact h.trans ((mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ 800 * (ε : ℝ) ^ 2 * (ρ - σ) ^ 2)).trans_eq (by ring))

end HighDimensionalNeumannPolya
