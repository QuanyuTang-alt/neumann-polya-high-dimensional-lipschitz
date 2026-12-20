module

public import HighDimensionalNeumannPolya.GaussianHeatLoss
public import HighDimensionalNeumannPolya.RegularizationGeometry
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
The variance-one-half Gaussian used in radial transport is an actual
pushforward of mathlib's standard Gaussian. Directional second moments,
rotation invariance, and the finite-coordinate Jensen bound for the
source regularization are proved on these concrete objects.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace BigOperators NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

def relativeGaussian (d : ℕ) : Measure (Point d) :=
  (stdGaussian (Point d)).map (fun y => Real.sqrt (1 / 2 : ℝ) • y)

instance relativeGaussian_probability (d : ℕ) : IsProbabilityMeasure (relativeGaussian d) := by
  unfold relativeGaussian
  infer_instance

theorem integral_stdGaussian_inner_sq (e : Point d) :
    (∫ y : Point d, ⟪e, y⟫_ℝ ^ 2 ∂stdGaussian (Point d)) = ‖e‖ ^ 2 := by
  let L : StrongDual ℝ (Point d) := innerSL ℝ e
  have hv := variance_dual_stdGaussian L
  rw [variance_of_integral_eq_zero L.continuous.aemeasurable
    (integral_strongDual_stdGaussian L), innerSL_apply_norm] at hv
  exact hv

theorem integrable_stdGaussian_inner_sq (e : Point d) :
    Integrable (fun y : Point d => ⟪e, y⟫_ℝ ^ 2) (stdGaussian (Point d)) :=
  (IsGaussian.memLp_dual (stdGaussian (Point d)) (innerSL ℝ e) 2
    (by norm_num)).integrable_sq

theorem relativeGaussian_rotation (R : Point d ≃ₗᵢ[ℝ] Point d) :
    (relativeGaussian d).map R = relativeGaussian d := by
  have he : (R : Point d → Point d) ∘ (fun y => Real.sqrt (1 / 2 : ℝ) • y) =
      (fun y => Real.sqrt (1 / 2 : ℝ) • y) ∘ R := by
    funext y
    exact R.map_smul _ y
  rw [relativeGaussian, Measure.map_map (by fun_prop) (by fun_prop), he,
    ← Measure.map_map (by fun_prop) (by fun_prop), stdGaussian_map]

theorem integrable_relativeGaussian_inner_sq (e : Point d) :
    Integrable (fun y : Point d => ⟪e, y⟫_ℝ ^ 2) (relativeGaussian d) := by
  rw [relativeGaussian, integrable_map_measure (by fun_prop) (by fun_prop)]
  simpa only [Function.comp_def, real_inner_smul_right, mul_pow] using
    (integrable_stdGaussian_inner_sq e).const_mul (Real.sqrt (1 / 2 : ℝ) ^ 2)

theorem integral_relativeGaussian_inner_sq (e : Point d) :
    (∫ y : Point d, ⟪e, y⟫_ℝ ^ 2 ∂relativeGaussian d) = ‖e‖ ^ 2 / 2 := by
  rw [relativeGaussian, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [real_inner_smul_right, mul_pow]
  rw [integral_const_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2),
    integral_stdGaussian_inner_sq]
  ring

def momentumToFrequency (y : Point d) : Point d := (2 * Real.pi)⁻¹ • y

theorem momentumToFrequency_continuous : Continuous (momentumToFrequency (d := d)) :=
  (continuous_const : Continuous fun _ : Point d => (2 * Real.pi)⁻¹).smul continuous_id

theorem physicalMomentum_momentumToFrequency (y : Point d) :
    ComplexNeumann.physicalMomentum (momentumToFrequency y) = y := by
  rw [ComplexNeumann.physicalMomentum, momentumToFrequency, smul_smul,
    mul_inv_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0), one_smul]

theorem integral_relativeGaussian_coordinate_sq (i : Fin d) :
    (∫ y : Point d, y i ^ 2 ∂relativeGaussian d) = 1 / 2 := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have h := integral_relativeGaussian_inner_sq (b i)
  rw [b.orthonormal.norm_eq_one i, one_pow] at h
  simpa only [b, real_inner_comm, EuclideanSpace.inner_basisFun_real] using h

theorem integrable_relativeGaussian_coordinate_sq (i : Fin d) :
    Integrable (fun y : Point d => y i ^ 2) (relativeGaussian d) := by
  simpa only [real_inner_comm, EuclideanSpace.inner_basisFun_real] using
    integrable_relativeGaussian_inner_sq (EuclideanSpace.basisFun (Fin d) ℝ i)

theorem integrable_relativeGaussian_coordinateEnvelope (i : Fin d) :
    Integrable (fun y : Point d => ComplexNeumann.decayWeight i.val * (1 + y i ^ 2))
      (relativeGaussian d) := by
  simpa only [Pi.add_apply] using
    ((integrable_const (1 : ℝ)).add (integrable_relativeGaussian_coordinate_sq i)).const_mul
      (ComplexNeumann.decayWeight i.val)

theorem integrable_relativeGaussian_regularization_sq (ε : ℝ≥0) :
    Integrable (fun y : Point d =>
      ComplexNeumann.regularization ε (momentumToFrequency y) ^ 2) (relativeGaussian d) := by
  have hi : Integrable (fun y : Point d => 800 * (ε : ℝ) ^ 2 *
      ∑ i : Fin d, ComplexNeumann.decayWeight i.val * (1 + y i ^ 2))
        (relativeGaussian d) :=
    (integrable_finsetSum _ (fun i _ =>
      integrable_relativeGaussian_coordinateEnvelope i)).const_mul _
  apply hi.mono'
  · exact ((ComplexNeumann.regularization_continuous ε).comp
      momentumToFrequency_continuous).pow 2 |>.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simpa only [physicalMomentum_momentumToFrequency] using
        ComplexNeumann.regularization_sq_le_weighted_coordinates ε (momentumToFrequency y)

theorem integral_relativeGaussian_regularization_sq_le (ε : ℝ≥0) :
    (∫ y : Point d, ComplexNeumann.regularization ε (momentumToFrequency y) ^ 2
      ∂relativeGaussian d) ≤ 2400 * (ε : ℝ) ^ 2 := by
  have h := integral_mono (integrable_relativeGaussian_regularization_sq (d := d) ε)
    ((integrable_finsetSum _ (fun i _ =>
      integrable_relativeGaussian_coordinateEnvelope i)).const_mul (800 * (ε : ℝ) ^ 2))
    (fun y => by simpa only [physicalMomentum_momentumToFrequency] using
      ComplexNeumann.regularization_sq_le_weighted_coordinates ε (momentumToFrequency y))
  rw [integral_const_mul, integral_finsetSum _ (fun i _ =>
    integrable_relativeGaussian_coordinateEnvelope i)] at h
  have hi (i : Fin d) :
      (∫ y : Point d, ComplexNeumann.decayWeight i.val * (1 + y i ^ 2)
        ∂relativeGaussian d) = ComplexNeumann.decayWeight i.val * (1 + 1 / 2) := by
    rw [integral_const_mul, integral_add (integrable_const (1 : ℝ))
      (integrable_relativeGaussian_coordinate_sq i), integral_const, probReal_univ,
      one_smul, integral_relativeGaussian_coordinate_sq]
  simp_rw [hi, ← Finset.sum_mul] at h
  have hs := mul_le_mul_of_nonneg_left
    (ComplexNeumann.sum_decayWeight_le_two d) (by positivity : 0 ≤ 800 * (ε : ℝ) ^ 2 * (1 + 1 / 2))
  nlinarith only [h, hs]

namespace ComplexNeumann

theorem exp_regularization_sq_le (ε : ℝ≥0) {c : ℝ} (hc : 0 ≤ c) (ξ : Point d) :
    Real.exp (c * regularization ε ξ ^ 2) ≤
      Real.exp (1600 * c * (ε : ℝ) ^ 2) *
        (1 - (∑ i : Fin d, decayWeight i.val / 2) +
          ∑ i : Fin d, (decayWeight i.val / 2) *
            Real.exp (1600 * c * (ε : ℝ) ^ 2 * (physicalMomentum ξ i) ^ 2)) := by
  let w : Fin d → ℝ := fun i => decayWeight i.val / 2
  let z : Fin d → ℝ := fun i => 1600 * c * (ε : ℝ) ^ 2 * (physicalMomentum ξ i) ^ 2
  have hw : (∑ i : Fin d, w i) ≤ 1 := by
    dsimp only [w]
    rw [← Finset.sum_div]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      (by simpa only [one_mul] using sum_decayWeight_le_two d)
  have hj := convexOn_exp.map_add_sum_le (t := Finset.univ) (w := w) (p := z)
    (v := 1 - ∑ i : Fin d, w i) (q := 0)
    (fun i _ => div_nonneg (decayWeight_pos _).le (by norm_num))
    (by ring) (fun _ _ => mem_univ _) (sub_nonneg.mpr hw) (mem_univ _)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hj
  have hg := mul_le_mul_of_nonneg_left (regularization_sq_le_weighted_coordinates ε ξ) hc
  have hz : c * regularization ε ξ ^ 2 ≤
      1600 * c * (ε : ℝ) ^ 2 + ∑ i : Fin d, w i * z i := by
    have hs := mul_le_mul_of_nonneg_left (sum_decayWeight_le_two d)
      (by positivity : 0 ≤ 800 * c * (ε : ℝ) ^ 2)
    have he : (∑ i : Fin d, w i * z i) =
        800 * c * (ε : ℝ) ^ 2 *
          ∑ i : Fin d, decayWeight i.val * (physicalMomentum ξ i) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [w, z]
      ring
    rw [he]
    simp only [mul_add, Finset.sum_add_distrib, mul_one] at hg
    nlinarith only [hg, hs]
  exact ((Real.exp_le_exp.mpr hz).trans_eq (Real.exp_add _ _)).trans
    (mul_le_mul_of_nonneg_left hj (Real.exp_pos _).le)

end ComplexNeumann

end HighDimensionalNeumannPolya
