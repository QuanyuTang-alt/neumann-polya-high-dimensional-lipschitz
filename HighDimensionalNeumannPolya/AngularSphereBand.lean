module

public import HighDimensionalNeumannPolya.SphereExponential
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
Exponential probability of coordinate bands on the actual uniform
sphere. Independent Gaussian coordinates and the independent Gaussian
radius prove the bound without a conditional spherical density formula.
For radius squared at least d/4, each constrained coordinate supplies
a factor 3/5, up to a single prefactor 2.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal Classical

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

theorem gaussianPDFReal_standard_le_half (x : ℝ) :
    gaussianPDFReal 0 1 x ≤ 1 / 2 := by
  have hroot : 2 ≤ Real.sqrt (2 * Real.pi) := by
    have hs := Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)
    have hn := Real.sqrt_nonneg (2 * Real.pi)
    nlinarith only [Real.two_le_pi, hs, hn]
  have hex : Real.exp (-(x - 0) ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
  rw [gaussianPDFReal]
  simp only [NNReal.coe_one, mul_one]
  calc
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left hex (by positivity)
    _ ≤ 1 / 2 := by
      rw [mul_one, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hroot

theorem gaussianReal_standard_small_band :
    (gaussianReal 0 1).real (Icc (-(3 / 5 : ℝ)) (3 / 5)) ≤ 3 / 5 := by
  change (gaussianReal 0 1 (Icc (-(3 / 5 : ℝ)) (3 / 5))).toReal ≤ _
  rw [gaussianReal_apply_eq_integral 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
  have hnonneg : 0 ≤ ∫ x in Icc (-(3 / 5 : ℝ)) (3 / 5), gaussianPDFReal 0 1 x :=
    integral_nonneg fun _ => gaussianPDFReal_nonneg _ _ _
  rw [ENNReal.toReal_ofReal hnonneg]
  have h := norm_setIntegral_le_of_norm_le_const
    (μ := volume) (f := gaussianPDFReal 0 1)
    (s := Icc (-(3 / 5 : ℝ)) (3 / 5))
    (isCompact_Icc.measure_lt_top) (C := (1 / 2 : ℝ))
    (fun x _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      exact gaussianPDFReal_standard_le_half x)
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, Real.volume_real_Icc] at h
  norm_num at h ⊢
  exact h

def coordinateBand (s : Finset (Fin d)) (q : ℝ) : Set (Point d) :=
  {x | ∀ i ∈ s, |x i| ≤ q}

theorem measurableSet_coordinateBand (s : Finset (Fin d)) (q : ℝ) :
    MeasurableSet (coordinateBand s q) := by
  simp only [coordinateBand, ofPred_forall]
  exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun _ : i ∈ s =>
    measurableSet_le (by fun_prop) measurable_const))

theorem stdGaussian_coordinateBand (s : Finset (Fin d)) :
    (stdGaussian (Point d)).real (coordinateBand s (3 / 5)) ≤
      (3 / 5 : ℝ) ^ s.card := by
  change (stdGaussian (Point d) (coordinateBand s (3 / 5))).toReal ≤ _
  rw [← map_pi_eq_stdGaussian, Measure.map_apply
    (WithLp.measurable_toLp 2 (Fin d → ℝ)) (measurableSet_coordinateBand s (3 / 5))]
  have he : (WithLp.toLp 2) ⁻¹' coordinateBand s (3 / 5) =
      (s : Set (Fin d)).pi (fun _ => Icc (-(3 / 5 : ℝ)) (3 / 5)) := by
    ext x
    simp only [mem_preimage, coordinateBand, mem_ofPred_eq, mem_pi, Finset.mem_coe,
      mem_Icc, abs_le]
  rw [he, Measure.pi_pi_finset, ENNReal.toReal_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg)
    (fun _ _ => gaussianReal_standard_small_band)).trans_eq (Finset.prod_const _)

theorem relativeGaussian_coordinateBand (s : Finset (Fin d)) :
    (relativeGaussian d).real (coordinateBand s (2 / 5)) ≤
      (3 / 5 : ℝ) ^ s.card := by
  have hroot : (2 / 3 : ℝ) ≤ Real.sqrt (1 / 2 : ℝ) := by
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hn := Real.sqrt_nonneg (1 / 2 : ℝ)
    nlinarith only [hs, hn]
  have he : (relativeGaussian d).real (coordinateBand s (2 / 5)) =
      (stdGaussian (Point d)).real
        ((fun y : Point d => Real.sqrt (1 / 2 : ℝ) • y) ⁻¹'
          coordinateBand s (2 / 5)) := by
    change (Measure.map _ _ _).toReal = _
    rw [Measure.map_apply (by fun_prop) (measurableSet_coordinateBand s (2 / 5))]
    rfl
  rw [he]
  apply le_trans (measureReal_mono _) (stdGaussian_coordinateBand s)
  intro x hx i hi
  have hxi := hx i hi
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg (1 / 2 : ℝ))] at hxi
  nlinarith only [hroot, hxi, abs_nonneg (x i)]

theorem gaussianRadius_half_band (hd : 0 < d) {ρ : ℝ}
    (hρ : (d : ℝ) / 4 ≤ ρ ^ 2) (hρpos : 0 < ρ) :
    1 / 2 ≤ (gaussianRadius d).real {r | |r| ≤ 2 * ρ} := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (μ := gaussianRadius d) (f := fun r : ℝ => r ^ 2)
    (Filter.Eventually.of_forall fun r => sq_nonneg r)
    integrable_gaussianRadius_sq (4 * ρ ^ 2)
  rw [integral_gaussianRadius_sq] at hmark
  have hmnonneg : 0 ≤ (gaussianRadius d).real {r | 4 * ρ ^ 2 ≤ r ^ 2} :=
    measureReal_nonneg
  have hm : (gaussianRadius d).real {r | 4 * ρ ^ 2 ≤ r ^ 2} ≤ 1 / 2 := by
    have hprod := mul_nonneg (by linarith : 0 ≤ 4 * ρ ^ 2 - d) hmnonneg
    nlinarith only [hmark, hprod, hdpos]
  have htail : (gaussianRadius d).real {r | ¬ |r| ≤ 2 * ρ} ≤ 1 / 2 := by
    apply le_trans (measureReal_mono _) hm
    intro r hr
    simp only [mem_ofPred_eq, not_le] at hr ⊢
    nlinarith only [hr, hρpos, sq_abs r]
  have hs : MeasurableSet {r : ℝ | |r| ≤ 2 * ρ} :=
    measurableSet_le (by fun_prop) measurable_const
  have hsum := measureReal_add_measureReal_compl (μ := gaussianRadius d) hs
  rw [probReal_univ] at hsum
  change (gaussianRadius d).real {r | |r| ≤ 2 * ρ} +
    (gaussianRadius d).real {r | ¬ |r| ≤ 2 * ρ} = 1 at hsum
  linarith only [htail, hsum]

def sphereCoordinateBand (s : Finset (Fin d)) (ρ : ℝ) : Set (UnitSphere d) :=
  {θ | ∀ i ∈ s, |ρ * (θ : Point d) i| ≤ 1 / 5}

theorem measurableSet_sphereCoordinateBand (s : Finset (Fin d)) (ρ : ℝ) :
    MeasurableSet (sphereCoordinateBand s ρ) := by
  simp only [sphereCoordinateBand, ofPred_forall]
  exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun _ : i ∈ s =>
    measurableSet_le (by fun_prop) measurable_const))

theorem sphereCoordinateBand_exponential (hd : 0 < d)
    (s : Finset (Fin d)) {ρ : ℝ} (hρ : (d : ℝ) / 4 ≤ ρ ^ 2) (hρpos : 0 < ρ) :
    (sphereAverage d).real (sphereCoordinateBand s ρ) ≤
      2 * (3 / 5 : ℝ) ^ s.card := by
  let := sphereAverage_probability hd
  let R : Set ℝ := {r | |r| ≤ 2 * ρ}
  let A := sphereCoordinateBand s ρ
  have hsubset : R ×ˢ A ⊆ radiusSpherePoint ⁻¹' coordinateBand s (2 / 5) := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩ i hi
    have hθi := hθ i hi
    simp only [abs_mul, abs_of_pos hρpos] at hθi
    change |r * (θ : Point d) i| ≤ 2 / 5
    rw [abs_mul]
    have hm := mul_le_mul_of_nonneg_right hr (abs_nonneg ((θ : Point d) i))
    nlinarith only [hm, hθi]
  have he : ((gaussianRadius d).prod (sphereAverage d)).real
      (radiusSpherePoint ⁻¹' coordinateBand s (2 / 5)) =
        (relativeGaussian d).real (coordinateBand s (2 / 5)) := by
    change _ = (relativeGaussian d (coordinateBand s (2 / 5))).toReal
    rw [← gaussianRadius_sphere_law hd, Measure.map_apply
      continuous_radiusSpherePoint.measurable (measurableSet_coordinateBand s (2 / 5))]
    rfl
  have hprod := (measureReal_mono hsubset).trans
    (he ▸ relativeGaussian_coordinateBand s)
  rw [measureReal_prod_prod] at hprod
  have hhalf := gaussianRadius_half_band hd hρ hρpos
  have hnonneg : 0 ≤ (sphereAverage d).real A := measureReal_nonneg
  have hm := mul_le_mul_of_nonneg_right hhalf hnonneg
  change (1 / 2 : ℝ) * (sphereAverage d).real A ≤
    (gaussianRadius d).real R * (sphereAverage d).real A at hm
  change (sphereAverage d).real A ≤ _
  linarith only [hprod, hm]

end HighDimensionalNeumannPolya
