module

public import HighDimensionalNeumannPolya.SphereJointExponential
public import HighDimensionalNeumannPolya.RadialMoments

/-!
Actual supported spherical envelopes. On the negative radial half-line,
the support forces g >= -s-t and gives a Gaussian tail in s.
This is a scalar envelope estimate, not a relative trace comparison.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def supportedSphereWeight (ε : ℝ≥0) (s t : ℝ) (e : Point d) (ρ a b : ℝ)
    (θ : UnitSphere d) : ℝ :=
  if 0 ≤ s + t + regularization ε (momentumToFrequency (ρ • (θ : Point d)))
  then Real.exp (a * regularization ε (momentumToFrequency (ρ • (θ : Point d))) ^ 2 +
    b * ⟪ρ • (θ : Point d), e⟫_ℝ ^ 2)
  else 0

theorem supportedSphereWeight_nonneg (ε : ℝ≥0) (s t : ℝ)
    (e : Point d) (ρ a b : ℝ) (θ : UnitSphere d) :
    0 ≤ supportedSphereWeight ε s t e ρ a b θ := by
  unfold supportedSphereWeight
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_refl 0

theorem supportedSphereWeight_le (ε : ℝ≥0) (s t : ℝ)
    (e : Point d) (ρ a b : ℝ) (θ : UnitSphere d) :
    supportedSphereWeight ε s t e ρ a b θ ≤
      Real.exp (a * regularization ε (momentumToFrequency (ρ • (θ : Point d))) ^ 2 +
        b * ⟪ρ • (θ : Point d), e⟫_ℝ ^ 2) := by
  unfold supportedSphereWeight
  split_ifs
  · exact le_refl _
  · exact (Real.exp_pos _).le

theorem measurable_supportedSphereWeight (ε : ℝ≥0) (s t : ℝ)
    (e : Point d) (ρ a b : ℝ) :
    Measurable (supportedSphereWeight ε s t e ρ a b) := by
  have hg := continuous_sphere_regularization (d := d) ε ρ
  exact (Real.continuous_exp.comp
    ((continuous_const.mul (hg.pow 2)).add (continuous_const.mul (by fun_prop)))).measurable.ite
    (measurableSet_le measurable_const ((continuous_const.add hg).measurable))
    measurable_const

theorem integrable_supportedSphereWeight (ε : ℝ≥0) (s t : ℝ)
    (e : Point d) (ρ a b : ℝ) :
    Integrable (supportedSphereWeight ε s t e ρ a b) (sphereAverage d) := by
  apply (integrable_sphere_joint_exp_sq ε e ρ a b).mono'
  · exact (measurable_supportedSphereWeight ε s t e ρ a b).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun θ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (supportedSphereWeight_nonneg ε s t e ρ a b θ)]
      exact supportedSphereWeight_le ε s t e ρ a b θ

theorem integral_supportedSphereWeight_le (hd : 0 < d)
    (ε : ℝ≥0) (s t : ℝ) (e : Point d) (he : ‖e‖ = 1) (ρ : ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsmall : 1600 * (2 * a) * (ε : ℝ) ^ 2 < 1 / 2)
    (hbsmall : 2 * b < 1 / 2) (hρ : ρ ^ 2 ≤ d) :
    (∫ θ : UnitSphere d, supportedSphereWeight ε s t e ρ a b θ ∂sphereAverage d) ≤
      sphereJointMomentBound ε a b :=
  (integral_mono (integrable_supportedSphereWeight ε s t e ρ a b)
    (integrable_sphere_joint_exp_sq ε e ρ a b)
    (supportedSphereWeight_le ε s t e ρ a b)).trans
      (integral_sphere_joint_exp_sq_le hd ε e he ρ ha hb hsmall hbsmall hρ)

theorem negative_support_square_le {s t g : ℝ} (hs : s ≤ 0)
    (_ht : 0 ≤ t) (_hg : 0 ≤ g) (hx : 0 ≤ s + t + g) :
    s ^ 2 ≤ 2 * t ^ 2 + 2 * g ^ 2 := by
  have h : s ^ 2 ≤ (t + g) ^ 2 := by
    nlinarith only [hs, hx]
  exact h.trans (by nlinarith only [sq_nonneg (t - g)])

theorem supportedSphereWeight_negative_le (ε : ℝ≥0)
    {s t : ℝ} (hs : s ≤ 0) (ht : 0 ≤ t)
    (e : Point d) (ρ a b : ℝ) {k : ℝ} (hk : 0 ≤ k) (θ : UnitSphere d) :
    supportedSphereWeight ε s t e ρ a b θ ≤
      Real.exp (2 * k * t ^ 2 - k * s ^ 2) *
        Real.exp ((a + 2 * k) * regularization ε
          (momentumToFrequency (ρ • (θ : Point d))) ^ 2 +
            b * ⟪ρ • (θ : Point d), e⟫_ℝ ^ 2) := by
  unfold supportedSphereWeight
  split_ifs with hx
  · rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hg := regularization_nonneg ε (momentumToFrequency (ρ • (θ : Point d)))
    have h := mul_le_mul_of_nonneg_left (negative_support_square_le hs ht hg hx) hk
    nlinarith only [h]
  · positivity

theorem integral_supportedSphereWeight_negative_le (hd : 0 < d)
    (ε : ℝ≥0) {s t : ℝ} (hs : s ≤ 0) (ht : 0 ≤ t)
    (e : Point d) (he : ‖e‖ = 1) (ρ : ℝ)
    {a b k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k)
    (hsmall : 1600 * (2 * (a + 2 * k)) * (ε : ℝ) ^ 2 < 1 / 2)
    (hbsmall : 2 * b < 1 / 2) (hρ : ρ ^ 2 ≤ d) :
    (∫ θ : UnitSphere d, supportedSphereWeight ε s t e ρ a b θ ∂sphereAverage d) ≤
      Real.exp (2 * k * t ^ 2 - k * s ^ 2) *
        sphereJointMomentBound ε (a + 2 * k) b := by
  have h := integral_mono (integrable_supportedSphereWeight ε s t e ρ a b)
    ((integrable_sphere_joint_exp_sq ε e ρ (a + 2 * k) b).const_mul
      (Real.exp (2 * k * t ^ 2 - k * s ^ 2)))
    (supportedSphereWeight_negative_le ε hs ht e ρ a b hk)
  rw [integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (integral_sphere_joint_exp_sq_le hd ε e he ρ
      (add_nonneg ha (mul_nonneg (by norm_num) hk)) hb hsmall hbsmall hρ)
    (Real.exp_pos _).le)

theorem exp_linear_gaussian_le {k : ℝ} (hk : 0 < k) (s : ℝ) :
    Real.exp (-s - k * s ^ 2) ≤
      Real.exp (1 / (2 * k)) * Real.exp (-(k / 2) * s ^ 2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h : 0 ≤ (k * s + 1) ^ 2 / (2 * k) :=
    div_nonneg (sq_nonneg _) (by positivity)
  have he : (k * s + 1) ^ 2 / (2 * k) = k / 2 * s ^ 2 + s + 1 / (2 * k) := by
    field_simp
    ring
  rw [he] at h
  linarith only [h]

end HighDimensionalNeumannPolya
