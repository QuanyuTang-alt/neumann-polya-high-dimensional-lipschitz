module

public import HighDimensionalNeumannPolya.GaussianRadiusLaw
public import HighDimensionalNeumannPolya.GaussianExponential
public import HighDimensionalNeumannPolya.RadialSphereCoupling
public import Mathlib.Analysis.Convex.Integral

/-!
Second moment of the actual Gaussian radius and a dimension-independent
square-exponential estimate on spheres of radius at most sqrt(d).
Integral Jensen on the independent radial factor replaces the informal
use of all spherical even moments.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace BigOperators NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

theorem integrable_relativeGaussian_norm_sq :
    Integrable (fun x : Point d => ‖x‖ ^ 2) (relativeGaussian d) := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  exact integrable_finsetSum _ (fun i _ => integrable_relativeGaussian_coordinate_sq i)

theorem integral_relativeGaussian_norm_sq :
    (∫ x : Point d, ‖x‖ ^ 2 ∂relativeGaussian d) = (d : ℝ) / 2 := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ (fun i _ => integrable_relativeGaussian_coordinate_sq i)]
  simp only [integral_relativeGaussian_coordinate_sq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem integrable_gaussianRadius_sq :
    Integrable (fun r : ℝ => r ^ 2) (gaussianRadius d) := by
  rw [gaussianRadius, integrable_map_measure (by fun_prop) (by fun_prop)]
  exact integrable_relativeGaussian_norm_sq

theorem integral_gaussianRadius_sq :
    (∫ r : ℝ, r ^ 2 ∂gaussianRadius d) = (d : ℝ) / 2 := by
  rw [gaussianRadius, integral_map (by fun_prop) (by fun_prop)]
  exact integral_relativeGaussian_norm_sq

theorem integrable_radiusSphere_coordinate_exp_sq (hd : 0 < d)
    (i : Fin d) {c : ℝ} (hc : c < 1) :
    Integrable (fun z : ℝ × UnitSphere d =>
      Real.exp (c * (z.1 * (z.2 : Point d) i) ^ 2))
      ((gaussianRadius d).prod (sphereAverage d)) := by
  have hi := integrable_relativeGaussian_coordinate_exp_sq i hc
  rw [← gaussianRadius_sphere_law hd] at hi
  have h := (integrable_map_measure (f := radiusSpherePoint (d := d))
    (g := fun x : Point d => Real.exp (c * x i ^ 2))
    (by fun_prop) continuous_radiusSpherePoint.measurable.aemeasurable).mp hi
  simpa only [Function.comp_def, radiusSpherePoint, PiLp.smul_apply, smul_eq_mul] using h

theorem integral_sphere_exp_scaled_coordinate_sq_le (hd : 0 < d)
    (i : Fin d) {c : ℝ} (hc : c < 1 / 2) :
    (∫ θ : UnitSphere d, Real.exp (c * (d : ℝ) * (θ : Point d) i ^ 2)
      ∂sphereAverage d) ≤ gaussianSquareIntegral c := by
  let := sphereAverage_probability hd
  have hi := integrable_radiusSphere_coordinate_exp_sq hd i
    (c := 2 * c) (by linarith only [hc])
  have hpoint : ∀ᵐ θ : UnitSphere d ∂sphereAverage d,
      Real.exp (c * (d : ℝ) * (θ : Point d) i ^ 2) ≤
        ∫ r : ℝ, Real.exp ((2 * c * (θ : Point d) i ^ 2) * r ^ 2)
          ∂gaussianRadius d := by
    filter_upwards [hi.prod_left_ae] with θ hθ
    have hθ' : Integrable
        (fun r : ℝ => Real.exp ((2 * c * (θ : Point d) i ^ 2) * r ^ 2))
        (gaussianRadius d) := by
      convert hθ using 1
      funext r
      congr 1
      ring
    have h := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
      isClosed_univ (Filter.Eventually.of_forall fun _ => mem_univ _)
      (integrable_gaussianRadius_sq.const_mul (2 * c * (θ : Point d) i ^ 2)) hθ'
    rw [integral_const_mul, integral_gaussianRadius_sq] at h
    convert h using 1; congr 1; ring
  have he (r : ℝ) (θ : UnitSphere d) :
      Real.exp ((2 * c * (θ : Point d) i ^ 2) * r ^ 2) =
        Real.exp (2 * c * (r * (θ : Point d) i) ^ 2) := by
    congr 1
    ring
  simp_rw [he] at hpoint
  have h := integral_mono_ae (integrable_sphere_continuous (by fun_prop))
    hi.integral_prod_right hpoint
  have hswap : (∫ z : ℝ × UnitSphere d,
      Real.exp (2 * c * (z.1 * (z.2 : Point d) i) ^ 2)
        ∂(gaussianRadius d).prod (sphereAverage d)) =
      ∫ θ : UnitSphere d, ∫ r : ℝ, Real.exp (2 * c * (r * (θ : Point d) i) ^ 2)
        ∂gaussianRadius d ∂sphereAverage d := integral_prod_symm _ hi
  change (∫ θ : UnitSphere d, Real.exp (c * (d : ℝ) * (θ : Point d) i ^ 2)
    ∂sphereAverage d) ≤ ∫ θ : UnitSphere d, ∫ r : ℝ,
    Real.exp (2 * c * (r * (θ : Point d) i) ^ 2) ∂gaussianRadius d ∂sphereAverage d at h
  rw [← hswap] at h
  have hmap := integral_map (μ := (gaussianRadius d).prod (sphereAverage d))
    (f := fun x : Point d => Real.exp (2 * c * x i ^ 2))
    continuous_radiusSpherePoint.measurable.aemeasurable (by fun_prop)
  rw [gaussianRadius_sphere_law hd] at hmap
  simp only [radiusSpherePoint, PiLp.smul_apply, smul_eq_mul] at hmap
  rw [← hmap, integral_relativeGaussian_coordinate_exp_sq] at h
  convert h using 1; congr 1; ring

theorem integral_sphere_exp_coordinate_sq_le (hd : 0 < d)
    (i : Fin d) (ρ : ℝ) {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1 / 2)
    (hρ : ρ ^ 2 ≤ d) :
    (∫ θ : UnitSphere d, Real.exp (c * (ρ * (θ : Point d) i) ^ 2)
      ∂sphereAverage d) ≤ gaussianSquareIntegral c := by
  have hm : (∫ θ : UnitSphere d, Real.exp (c * (ρ * (θ : Point d) i) ^ 2)
      ∂sphereAverage d) ≤ ∫ θ : UnitSphere d,
      Real.exp (c * (d : ℝ) * (θ : Point d) i ^ 2) ∂sphereAverage d :=
    integral_mono (integrable_sphere_continuous (by fun_prop))
    (integrable_sphere_continuous (by fun_prop)) (fun θ : UnitSphere d => by
      apply Real.exp_le_exp.mpr
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ hc0) (sq_nonneg _))
  exact hm.trans (integral_sphere_exp_scaled_coordinate_sq_le hd i hc)

theorem integral_sphere_exp_regularization_sq_le (hd : 0 < d)
    (ε : ℝ≥0) (ρ : ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hsmall : 1600 * c * (ε : ℝ) ^ 2 < 1 / 2) (hρ : ρ ^ 2 ≤ d) :
    (∫ θ : UnitSphere d,
      Real.exp (c * ComplexNeumann.regularization ε
        (momentumToFrequency (ρ • (θ : Point d))) ^ 2) ∂sphereAverage d) ≤
      Real.exp (1600 * c * (ε : ℝ) ^ 2) *
        (1 + gaussianSquareIntegral (1600 * c * (ε : ℝ) ^ 2)) := by
  let := sphereAverage_probability hd
  let k := 1600 * c * (ε : ℝ) ^ 2
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  have hki (i : Fin d) : Integrable (fun θ : UnitSphere d =>
      ComplexNeumann.decayWeight i.val / 2 *
        Real.exp (k * (ρ * (θ : Point d) i) ^ 2)) (sphereAverage d) :=
    integrable_sphere_continuous (by fun_prop)
  have hi : Integrable (fun θ : UnitSphere d =>
      Real.exp (c * ComplexNeumann.regularization ε
        (momentumToFrequency (ρ • (θ : Point d))) ^ 2)) (sphereAverage d) := by
    apply integrable_sphere_continuous
    exact Real.continuous_exp.comp (continuous_const.mul
      (((ComplexNeumann.regularization_continuous ε).comp
        (momentumToFrequency_continuous.comp
          (continuous_subtype_val.const_smul ρ))).pow 2))
  have h : (∫ θ : UnitSphere d,
      Real.exp (c * ComplexNeumann.regularization ε
        (momentumToFrequency (ρ • (θ : Point d))) ^ 2) ∂sphereAverage d) ≤
      ∫ θ : UnitSphere d, Real.exp k *
        (1 - (∑ i : Fin d, ComplexNeumann.decayWeight i.val / 2) +
          ∑ i : Fin d, ComplexNeumann.decayWeight i.val / 2 *
            Real.exp (k * (ρ * (θ : Point d) i) ^ 2)) ∂sphereAverage d :=
    integral_mono hi
      (((integrable_const _).add (integrable_finsetSum _ (fun i _ => hki i))).const_mul
        (Real.exp k))
      (fun θ => by
        simpa only [physicalMomentum_momentumToFrequency, PiLp.smul_apply, smul_eq_mul,
          Pi.add_apply] using ComplexNeumann.exp_regularization_sq_le ε hc
            (momentumToFrequency (ρ • (θ : Point d))))
  rw [integral_const_mul, integral_add (integrable_const _)
    (integrable_finsetSum _ (fun i _ => hki i)), integral_const, probReal_univ, one_smul,
    integral_finsetSum _ (fun i _ => hki i)] at h
  simp_rw [integral_const_mul] at h
  have hb : (∑ i : Fin d, ComplexNeumann.decayWeight i.val / 2 *
      ∫ θ : UnitSphere d, Real.exp (k * (ρ * (θ : Point d) i) ^ 2)
        ∂sphereAverage d) ≤
      ∑ i : Fin d, ComplexNeumann.decayWeight i.val / 2 * gaussianSquareIntegral k :=
    Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (integral_sphere_exp_coordinate_sq_le hd i ρ hk hsmall hρ)
      (div_nonneg (ComplexNeumann.decayWeight_pos _).le (by norm_num)))
  rw [← Finset.sum_mul] at hb
  have hs : (∑ i : Fin d, ComplexNeumann.decayWeight i.val / 2) ≤ 1 := by
    rw [← Finset.sum_div]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      (by simpa only [one_mul] using ComplexNeumann.sum_decayWeight_le_two d)
  have hsn : 0 ≤ ∑ i : Fin d, ComplexNeumann.decayWeight i.val / 2 :=
    Finset.sum_nonneg fun i _ => div_nonneg (ComplexNeumann.decayWeight_pos _).le
      (by norm_num)
  have hbk := mul_le_mul_of_nonneg_right hs (gaussianSquareIntegral_nonneg k)
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [hb, hbk, hsn])
    (Real.exp_pos k).le)

end HighDimensionalNeumannPolya
