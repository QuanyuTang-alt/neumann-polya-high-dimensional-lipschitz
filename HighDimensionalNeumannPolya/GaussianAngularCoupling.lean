module

public import HighDimensionalNeumannPolya.AngularParameters
public import HighDimensionalNeumannPolya.FrozenClassical

/-!
Joint (g, ell_r) spherical means compared with the actual Gaussian
mean. Compactly supported smooth angular tests are covered as bounded
continuous Lipschitz functions; constants are covered as well.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace NNReal BoundedContinuousFunction

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

def gaussianAngularMean (ε : ℝ≥0) (r : Point d) (a : ℝ × ℝ → ℝ) : ℝ :=
  ∫ y : Point d, angularProfile ε r a y ∂relativeGaussian d

theorem integrable_gaussian_angularProfile (ε : ℝ≥0) (r : Point d)
    (a : (ℝ × ℝ) →ᵇ ℝ) :
    Integrable (angularProfile ε r a) (relativeGaussian d) := by
  apply (integrable_const ‖a‖).mono'
  · exact (continuous_angularProfile ε r a.continuous).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun y => a.norm_coe_le_norm _

theorem integrable_radius_sphere_angularProfile (ε : ℝ≥0) (r : Point d)
    (a : (ℝ × ℝ) →ᵇ ℝ) :
    Integrable (fun z : ℝ × UnitSphere d => angularProfile ε r a
      (z.1 • (z.2 : Point d))) ((gaussianRadius d).prod (sphereAverage d)) := by
  apply (integrable_const ‖a‖).mono'
  · exact ((continuous_angularProfile ε r a.continuous).comp
      continuous_radiusSpherePoint).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun z => a.norm_coe_le_norm _

theorem integrable_radius_sphereAngularMean (ε : ℝ≥0) (r : Point d)
    (a : (ℝ × ℝ) →ᵇ ℝ) :
    Integrable (sphereAngularMean ε r a) (gaussianRadius d) :=
  (integrable_radius_sphere_angularProfile ε r a).integral_prod_left

theorem gaussianAngularMean_eq_radius_mean (hd : 0 < d)
    (ε : ℝ≥0) (r : Point d) (a : (ℝ × ℝ) →ᵇ ℝ) :
    gaussianAngularMean ε r a =
      ∫ ρ : ℝ, sphereAngularMean ε r a ρ ∂gaussianRadius d := by
  rw [gaussianAngularMean, ← gaussianRadius_sphere_law hd,
    integral_map (μ := (gaussianRadius d).prod (sphereAverage d))
      continuous_radiusSpherePoint.measurable.aemeasurable
      (show AEStronglyMeasurable (angularProfile ε r a) _ from
        (continuous_angularProfile ε r a.continuous).aestronglyMeasurable)]
  exact integral_prod _ (integrable_radius_sphere_angularProfile ε r a)

theorem sphereAngularMean_gaussian_sub_le (hd : 0 < d)
    (ε : ℝ≥0) (r : Point d) (a : (ℝ × ℝ) →ᵇ ℝ) {K : ℝ≥0}
    (ha : LipschitzWith K a) (ρ : ℝ) :
    |sphereAngularMean ε r a ρ - gaussianAngularMean ε r a| ≤
      K * (40 * ε + ‖r‖) * (1 + |Real.sqrt ((d : ℝ) / 2) - ρ|) / Real.sqrt d := by
  rw [gaussianAngularMean_eq_radius_mean hd]
  have hi := integrable_radius_sphereAngularMean ε r a
  have he : sphereAngularMean ε r a ρ -
      (∫ σ : ℝ, sphereAngularMean ε r a σ ∂gaussianRadius d) =
      ∫ σ : ℝ, sphereAngularMean ε r a ρ - sphereAngularMean ε r a σ
        ∂gaussianRadius d := by
    rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul]
  rw [he]
  have hn := norm_integral_le_integral_norm (μ := gaussianRadius d)
    (fun σ : ℝ => sphereAngularMean ε r a ρ - sphereAngularMean ε r a σ)
  simp only [Real.norm_eq_abs] at hn
  have hi' : Integrable (fun σ : ℝ =>
      |sphereAngularMean ε r a ρ - sphereAngularMean ε r a σ|) (gaussianRadius d) := by
    simpa only [Pi.sub_apply] using ((integrable_const _).sub hi).abs
  have h : (∫ σ : ℝ, |sphereAngularMean ε r a ρ - sphereAngularMean ε r a σ|
      ∂gaussianRadius d) ≤ ∫ σ : ℝ,
      (K * (40 * ε + ‖r‖) / Real.sqrt d) * |σ - ρ| ∂gaussianRadius d :=
    integral_mono hi' ((integrable_gaussianRadius_distance ρ).const_mul _)
      (fun σ => by
        convert sphereAngularMean_sub_le hd ε r ρ σ ha using 1
        rw [abs_sub_comm ρ σ]
        ring)
  rw [integral_const_mul] at h
  exact (hn.trans h).trans ((mul_le_mul_of_nonneg_left
    (integral_gaussianRadius_distance_le hd ρ)
      (by positivity : 0 ≤ K * (40 * ε + ‖r‖) / Real.sqrt d)).trans_eq (by ring))

theorem sqrt_radial_band_sub_le {p s : ℝ} (hp : 0 < p) (hs : s ≤ p) :
    |Real.sqrt p - Real.sqrt (p - s)| ≤ |s| / Real.sqrt p := by
  have h₁ := Real.sq_sqrt hp.le
  have h₂ := Real.sq_sqrt (sub_nonneg.mpr hs)
  have hpos := Real.sqrt_pos.mpr hp
  have hnonneg := Real.sqrt_nonneg (p - s)
  have he : s = (Real.sqrt p - Real.sqrt (p - s)) *
      (Real.sqrt p + Real.sqrt (p - s)) := by
    nlinarith only [h₁, h₂]
  have hprod : |s| = |Real.sqrt p - Real.sqrt (p - s)| *
      (Real.sqrt p + Real.sqrt (p - s)) := by
    conv_lhs => rw [he, abs_mul, abs_of_pos (show 0 < Real.sqrt p +
      Real.sqrt (p - s) by linarith only [hpos, hnonneg])]
  apply (le_div_iff₀ hpos).mpr
  rw [hprod]
  exact mul_le_mul_of_nonneg_left (by linarith only [hnonneg]) (abs_nonneg _)

theorem sphereAngularMean_gaussian_radial_band_le (hd : 0 < d)
    (ε : ℝ≥0) (r : Point d) (a : (ℝ × ℝ) →ᵇ ℝ) {K : ℝ≥0}
    (ha : LipschitzWith K a) (s : ℝ) (hs : s ≤ (d : ℝ) / 2)
    (hband : |s| ≤ Real.sqrt ((d : ℝ) / 2)) :
    |sphereAngularMean ε r a (Real.sqrt ((d : ℝ) / 2 - s)) -
      gaussianAngularMean ε r a| ≤
        2 * K * (40 * ε + ‖r‖) / Real.sqrt d := by
  have hp : (0 : ℝ) < d / 2 := div_pos (by exact_mod_cast hd) (by norm_num)
  have h := sqrt_radial_band_sub_le hp hs
  have hdiff : |Real.sqrt ((d : ℝ) / 2) - Real.sqrt ((d : ℝ) / 2 - s)| ≤ 1 :=
    h.trans ((div_le_one (Real.sqrt_pos.mpr hp)).mpr hband)
  exact (sphereAngularMean_gaussian_sub_le hd ε r a ha _).trans
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by
      linarith only [hdiff] : 1 + |Real.sqrt ((d : ℝ) / 2) -
        Real.sqrt ((d : ℝ) / 2 - s)| ≤ 2)
      (by positivity : 0 ≤ K * (40 * ε + ‖r‖))) (Real.sqrt_nonneg _)).trans_eq (by ring))

theorem sphereAngularMean_gaussian_source_band_le (hd : 0 < d)
    (ε : ℝ≥0) (r : Point d) (a : (ℝ × ℝ) →ᵇ ℝ) {K : ℝ≥0}
    (ha : LipschitzWith K a)
    (hr : ∀ i : Fin d, |r i| ≤ ε * ComplexNeumann.decayWeight i.val)
    (s : ℝ) (hs : s ≤ (d : ℝ) / 2) (hband : |s| ≤ Real.sqrt ((d : ℝ) / 2)) :
    |sphereAngularMean ε r a (Real.sqrt ((d : ℝ) / 2 - s)) -
      gaussianAngularMean ε r a| ≤ 84 * K * ε / Real.sqrt d := by
  have h := ComplexNeumann.norm_translation_le ε r hr
  exact (sphereAngularMean_gaussian_radial_band_le hd ε r a ha s hs hband).trans
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith only [h] : 40 * (ε : ℝ) + ‖r‖ ≤ 42 * ε)
      (by positivity : 0 ≤ 2 * (K : ℝ))) (Real.sqrt_nonneg _)).trans_eq (by ring))

end HighDimensionalNeumannPolya
