module

public import HighDimensionalNeumannPolya.GaussianMoments

/-!
Exact scalar Gaussian square-exponential integrals and a
dimension-independent square-exponential bound for the actual source
regularization. All integrability claims are proved, rather than
interpreting a default Bochner integral as a finite moment.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

def gaussianSquareIntegral (c : ℝ) : ℝ :=
  Real.sqrt (Real.pi / (1 / 2 - c)) / Real.sqrt (2 * Real.pi)

theorem gaussianSquareIntegral_nonneg (c : ℝ) : 0 ≤ gaussianSquareIntegral c :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem gaussianPDF_exp_sq (c x : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp (c * x ^ 2) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - c) * x ^ 2) := by
  rw [gaussianPDFReal]
  simp only [NNReal.coe_one, mul_one, sub_zero, mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem integrable_exp_sq_gaussianReal {c : ℝ} (hc : c < 1 / 2) :
    Integrable (fun x : ℝ => Real.exp (c * x ^ 2)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0),
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)]
  simp only [toReal_gaussianPDF, smul_eq_mul, gaussianPDF_exp_sq]
  exact (integrable_exp_neg_mul_sq (sub_pos.mpr hc)).const_mul _

theorem integral_exp_sq_gaussianReal (c : ℝ) :
    (∫ x : ℝ, Real.exp (c * x ^ 2) ∂gaussianReal 0 1) = gaussianSquareIntegral c := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  simp only [smul_eq_mul, gaussianPDF_exp_sq]
  rw [integral_const_mul, integral_gaussian]
  simp only [gaussianSquareIntegral, div_eq_mul_inv]
  ring

theorem stdGaussian_coordinate_map (i : Fin d) :
    (stdGaussian (Point d)).map (fun y => y i) = gaussianReal 0 1 := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let L : StrongDual ℝ (Point d) := innerSL ℝ (b i)
  have he : (L : Point d → ℝ) = fun y => y i := by
    funext y
    simp only [L, b, innerSL_apply_apply, real_inner_comm,
      EuclideanSpace.inner_basisFun_real]
  rw [← he, IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, innerSL_apply_norm, b.orthonormal.norm_eq_one,
    one_pow, Real.toNNReal_one]

theorem integrable_stdGaussian_coordinate_exp_sq (i : Fin d) {c : ℝ} (hc : c < 1 / 2) :
    Integrable (fun y : Point d => Real.exp (c * y i ^ 2)) (stdGaussian (Point d)) := by
  have h := integrable_exp_sq_gaussianReal hc
  rw [← stdGaussian_coordinate_map i] at h
  exact (integrable_map_measure (f := fun y : Point d => y i)
    (g := fun x : ℝ => Real.exp (c * x ^ 2)) (by fun_prop) (by fun_prop)).mp h

theorem integral_stdGaussian_coordinate_exp_sq (i : Fin d) (c : ℝ) :
    (∫ y : Point d, Real.exp (c * y i ^ 2) ∂stdGaussian (Point d)) =
      gaussianSquareIntegral c := by
  rw [← integral_exp_sq_gaussianReal, ← stdGaussian_coordinate_map i,
    integral_map (by fun_prop) (by fun_prop)]

theorem integrable_relativeGaussian_coordinate_exp_sq (i : Fin d) {c : ℝ} (hc : c < 1) :
    Integrable (fun y : Point d => Real.exp (c * y i ^ 2)) (relativeGaussian d) := by
  rw [relativeGaussian, integrable_map_measure (by fun_prop) (by fun_prop)]
  have he (y : Point d) :
      Real.exp (c * ((Real.sqrt (1 / 2 : ℝ) • y) i) ^ 2) =
        Real.exp ((c / 2) * y i ^ 2) := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1
    ring
  simp only [Function.comp_def, he]
  exact integrable_stdGaussian_coordinate_exp_sq i (by linarith only [hc])

theorem integral_relativeGaussian_coordinate_exp_sq (i : Fin d) (c : ℝ) :
    (∫ y : Point d, Real.exp (c * y i ^ 2) ∂relativeGaussian d) =
      gaussianSquareIntegral (c / 2) := by
  rw [relativeGaussian, integral_map (by fun_prop) (by fun_prop)]
  have he (y : Point d) :
      Real.exp (c * ((Real.sqrt (1 / 2 : ℝ) • y) i) ^ 2) =
        Real.exp ((c / 2) * y i ^ 2) := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1
    ring
  simp_rw [he]
  exact integral_stdGaussian_coordinate_exp_sq i (c / 2)

theorem integrable_relativeGaussian_exp_regularization_sq (ε : ℝ≥0) {c : ℝ}
    (hc : 0 ≤ c) (hsmall : 1600 * c * (ε : ℝ) ^ 2 < 1) :
    Integrable (fun y : Point d =>
      Real.exp (c * ComplexNeumann.regularization ε (momentumToFrequency y) ^ 2))
        (relativeGaussian d) := by
  have hi : Integrable (fun y : Point d =>
      Real.exp (1600 * c * (ε : ℝ) ^ 2) *
        (1 - (∑ i : Fin d, ComplexNeumann.decayWeight i.val / 2) +
          ∑ i : Fin d, ComplexNeumann.decayWeight i.val / 2 *
            Real.exp (1600 * c * (ε : ℝ) ^ 2 * y i ^ 2))) (relativeGaussian d) := by
    exact ((integrable_const _).add
      (integrable_finsetSum _ (fun i _ =>
        (integrable_relativeGaussian_coordinate_exp_sq i hsmall).const_mul _))).const_mul _
  apply hi.mono'
  · exact (Real.continuous_exp.comp
      (continuous_const.mul (((ComplexNeumann.regularization_continuous ε).comp
        momentumToFrequency_continuous).pow 2))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      simpa only [physicalMomentum_momentumToFrequency] using
        ComplexNeumann.exp_regularization_sq_le ε hc (momentumToFrequency y)

theorem integral_relativeGaussian_exp_regularization_sq_le (ε : ℝ≥0) {c : ℝ}
    (hc : 0 ≤ c) (hsmall : 1600 * c * (ε : ℝ) ^ 2 < 1) :
    (∫ y : Point d,
      Real.exp (c * ComplexNeumann.regularization ε (momentumToFrequency y) ^ 2)
        ∂relativeGaussian d) ≤
      Real.exp (1600 * c * (ε : ℝ) ^ 2) *
        (1 + gaussianSquareIntegral ((1600 * c * (ε : ℝ) ^ 2) / 2)) := by
  let k := 1600 * c * (ε : ℝ) ^ 2
  have hki (i : Fin d) :
      Integrable (fun y : Point d => ComplexNeumann.decayWeight i.val / 2 *
        Real.exp (k * y i ^ 2)) (relativeGaussian d) :=
    (integrable_relativeGaussian_coordinate_exp_sq i hsmall).const_mul _
  have h := integral_mono
    (integrable_relativeGaussian_exp_regularization_sq (d := d) ε hc hsmall)
    (((integrable_const _).add (integrable_finsetSum _ (fun i _ => hki i))).const_mul
      (Real.exp k))
    (fun y => by simpa only [physicalMomentum_momentumToFrequency, Pi.add_apply] using
      ComplexNeumann.exp_regularization_sq_le ε hc (momentumToFrequency y))
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add (integrable_const _)
    (integrable_finsetSum _ (fun i _ => hki i)), integral_const, probReal_univ, one_smul,
    integral_finsetSum _ (fun i _ => hki i)] at h
  simp_rw [integral_const_mul, integral_relativeGaussian_coordinate_exp_sq,
    ← Finset.sum_mul] at h
  have hs : (∑ i : Fin d, ComplexNeumann.decayWeight i.val / 2) ≤ 1 := by
    rw [← Finset.sum_div]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      (by simpa only [one_mul] using ComplexNeumann.sum_decayWeight_le_two d)
  have hsn : 0 ≤ ∑ i : Fin d, ComplexNeumann.decayWeight i.val / 2 :=
    Finset.sum_nonneg fun i _ => div_nonneg (ComplexNeumann.decayWeight_pos _).le
      (by norm_num)
  have hb := mul_le_mul_of_nonneg_right hs (gaussianSquareIntegral_nonneg (k / 2))
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [hb, hsn]) (Real.exp_pos _).le)

end HighDimensionalNeumannPolya
