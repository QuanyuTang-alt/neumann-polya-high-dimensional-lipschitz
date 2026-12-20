module

public import HighDimensionalNeumannPolya.EuclideanSphereAveraging
public import HighDimensionalNeumannPolya.PolynomialRadialMass

/-!
The literal nonradial weight of mix:rad, its genuine Euclidean
integrability, and exact division by the Weyl volume at energy d/2.
Physical Fourier momentum is 2π times frequency throughout.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def fullEuclideanWeight (ε : ℝ≥0) (N : ℕ) (c t : ℝ)
    (e y : Point d) : ℝ :=
  fullSupportedWeight N c ((d : ℝ) / 2 - ‖y‖ ^ 2) t
    (regularization ε (momentumToFrequency y)) ⟪y, e⟫_ℝ

def fullFrequencyWeight (ε : ℝ≥0) (N : ℕ) (c t : ℝ)
    (e ξ : Point d) : ℝ :=
  fullEuclideanWeight ε N c t e (physicalMomentum ξ)

theorem measurable_fullEuclideanWeight (ε : ℝ≥0) (N : ℕ) (c t : ℝ)
    (e : Point d) : Measurable (fullEuclideanWeight ε N c t e) := by
  have hs : Continuous (fun y : Point d => (d : ℝ) / 2 - ‖y‖ ^ 2) := by fun_prop
  have hg := (regularization_continuous (d := d) ε).comp momentumToFrequency_continuous
  have hz : Continuous (fun y : Point d => ⟪y, e⟫_ℝ) := by fun_prop
  unfold fullEuclideanWeight fullSupportedWeight
  exact (((((continuous_const.add hs.abs).add hg).add hz.abs).pow N).mul
    (Real.continuous_exp.comp
      (continuous_const.mul (((hs.add continuous_const).add hg).add (hg.pow 2))))).measurable.ite
      (measurableSet_le measurable_const (((hs.add continuous_const).add hg).measurable))
      measurable_const

theorem fullEuclideanWeight_eq_zero_outside (ε : ℝ≥0) (N : ℕ) (c t : ℝ)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e y : Point d) (hy : y ∉ closedBall 0 (Real.sqrt d)) :
    fullEuclideanWeight ε N c t e y = 0 := by
  unfold fullEuclideanWeight fullSupportedWeight
  split_ifs with hx
  · have hX : 0 ≤ frozenXSymbol ε ((d : ℝ) / 2) t (momentumToFrequency y) := by
      rw [frozenXSymbol, physicalMomentum_momentumToFrequency]
      linarith only [hx]
    have h := frozenX_support_radius_sq_le ε hp (momentumToFrequency y) hX
    rw [physicalMomentum_momentumToFrequency,
      show 2 * ((d : ℝ) / 2) = d by ring] at h
    have hn : ‖y‖ ≤ Real.sqrt (d : ℝ) := by
      nlinarith only [h, Real.sq_sqrt (Nat.cast_nonneg d),
        Real.sqrt_nonneg (d : ℝ), norm_nonneg y]
    exact False.elim (hy (by simpa only [mem_closedBall, dist_zero_right] using hn))
  · exact rfl

theorem integrable_fullEuclideanWeight (ε : ℝ≥0) (N : ℕ) (c t : ℝ)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) : Integrable (fullEuclideanWeight ε N c t e) := by
  let H : Point d → ℝ := fun y =>
    (1 + |(d : ℝ) / 2 - ‖y‖ ^ 2| + regularization ε (momentumToFrequency y) +
      |⟪y, e⟫_ℝ|) ^ N *
        Real.exp (c * ((d : ℝ) / 2 - ‖y‖ ^ 2 + t +
          regularization ε (momentumToFrequency y) +
            regularization ε (momentumToFrequency y) ^ 2))
  have hH : Continuous H := by
    have hg := (regularization_continuous (d := d) ε).comp momentumToFrequency_continuous
    dsimp only [H]
    fun_prop
  have hi : IntegrableOn (fullEuclideanWeight ε N c t e)
      (closedBall 0 (Real.sqrt d)) := by
    apply (hH.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).norm.mono'
    · exact (measurable_fullEuclideanWeight ε N c t e).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun y => by
        unfold fullEuclideanWeight fullSupportedWeight
        split_ifs
        · exact le_refl ‖H y‖
        · exact (by simpa only [norm_zero] using norm_nonneg (H y))
  exact hi.integrable_of_forall_notMem_eq_zero
    (fullEuclideanWeight_eq_zero_outside ε N c t hp e)

theorem fullEuclideanWeight_sphere_mean (ε : ℝ≥0) (N : ℕ) (c t : ℝ)
    (e y : Point d) :
    (∫ θ : UnitSphere d, fullEuclideanWeight ε N c t e
      (‖y‖ • (θ : Point d)) ∂sphereAverage d) =
      fullSourceSphereEnvelope ε N c t e ((d : ℝ) / 2 - ‖y‖ ^ 2) := by
  unfold fullSourceSphereEnvelope
  rw [sub_sub_cancel, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg y)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun θ => by
    dsimp only [fullEuclideanWeight, fullSupportedSphereWeight]
    rw [norm_smul, mem_sphere_zero_iff_norm.mp θ.property, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (norm_nonneg y)]

theorem integral_fullFrequencyWeight_normalized (hd : 0 < d)
    (ε : ℝ≥0) (N : ℕ) (c t : ℝ)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) :
    (∫ ξ : Point d, fullFrequencyWeight ε N c t e ξ) /
      weyl d 1 ((d : ℝ) / 2) =
        ∫ s : ℝ, fullModulatedRadialEnvelope ε N c t e s := by
  have hE := integral_euclidean_sphereAverage hd (fullEuclideanWeight ε N c t e)
    (measurable_fullEuclideanWeight ε N c t e)
    (integrable_fullEuclideanWeight ε N c t hp e)
  simp_rw [fullEuclideanWeight_sphere_mean ε N c t e] at hE
  have h₁ := Measure.integral_comp_smul (volume : Measure (Point d))
    (fullEuclideanWeight ε N c t e) (2 * Real.pi)
  have h₂ := Measure.integral_comp_smul (volume : Measure (Point d))
    (fun y => fullSourceSphereEnvelope ε N c t e ((d : ℝ) / 2 - ‖y‖ ^ 2))
    (2 * Real.pi)
  rw [hE] at h₁
  have heq : (∫ ξ : Point d, fullFrequencyWeight ε N c t e ξ) =
      ∫ ξ : Point d, fullSourceSphereEnvelope ε N c t e (shellX d 0 ξ) := by
    simpa only [fullFrequencyWeight, physicalMomentum, shellX, add_zero] using h₁.trans h₂.symm
  rw [heq, integral_shellX_normalized hd 0]
  exact rfl

theorem normalized_fullFrequencyWeight_le (hd : 4 ≤ d)
    (ε : ℝ≥0) (N : ℕ) {δ c t k : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c)
    (ht : 0 ≤ t) (hk : 0 < k) (hdecay : δ + c ≤ 1 / 4)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1)
    (hsmall : 1600 * (2 * (δ + 2 * c + 2 * k)) * (ε : ℝ) ^ 2 < 1 / 2)
    (hbsmall : 2 * δ < 1 / 2) :
    (∫ ξ : Point d, fullFrequencyWeight ε N c t e ξ) /
      weyl d 1 ((d : ℝ) / 2) ≤ fullRadialMassBound ε N δ c t k := by
  rw [integral_fullFrequencyWeight_normalized (by omega : 0 < d) ε N c t hp e]
  exact integral_fullModulatedRadialEnvelope_le hd ε N hδ hc ht hk hdecay hp
    e he hsmall hbsmall

end HighDimensionalNeumannPolya
