module

public import HighDimensionalNeumannPolya.AngularSphereBand
public import HighDimensionalNeumannPolya.PolynomialSphereEnvelope
public import Mathlib.Order.Interval.Finset.Fin

/-!
The coordinate-band gain survives square-exponential and supported
polynomial weights. The original negative shell tail and the angular
gain hold simultaneously. All integrability statements use the actual
sphere measure and actual regularization.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem setIntegral_nonneg_le_square_moment {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (A : Set α) (hA : MeasurableSet A)
    {f : α → ℝ} (hf : Measurable f) (hfn : ∀ x, 0 ≤ f x)
    (hfsq : Integrable (fun x => f x ^ 2) μ) :
    (∫ x in A, f x ∂μ) ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (μ.real A) := by
  let g : α → ℝ := A.indicator (fun _ => 1)
  have hge : (fun x => g x ^ 2) = g := by
    funext x
    by_cases hx : x ∈ A
    · simp only [g, indicator_of_mem hx, one_pow]
    · simp only [g, indicator_of_notMem hx, zero_pow (by decide : 2 ≠ 0)]
  have hg : Measurable g := measurable_const.indicator hA
  have hgsq : Integrable (fun x => g x ^ 2) μ := by
    rw [hge]
    exact (integrable_const (1 : ℝ)).indicator hA
  have hF : MemLp f (ENNReal.ofReal (2 : ℝ)) μ := by
    norm_num
    exact (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hfsq
  have hG : MemLp g (ENNReal.ofReal (2 : ℝ)) μ := by
    norm_num
    exact (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr hgsq
  have hgn (x : α) : 0 ≤ g x := indicator_nonneg (fun _ _ => zero_le_one) x
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall hfn) (Filter.Eventually.of_forall hgn) hF hG
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  have he : (fun x => f x * g x) = A.indicator f := by
    funext x
    by_cases hx : x ∈ A
    · simp only [g, indicator_of_mem hx, mul_one]
    · simp only [g, indicator_of_notMem hx, mul_zero]
  have hgint : (∫ x, g x ∂μ) = μ.real A := integral_indicator_one hA
  rw [he, integral_indicator hA, hge, hgint] at h
  exact h

variable {d : ℕ}

theorem integral_sphere_joint_exp_band_le (hd : 0 < d)
    (ε : ℝ≥0) (e : Point d) (he : ‖e‖ = 1) (s : Finset (Fin d))
    {ρ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsmall : 1600 * (4 * a) * (ε : ℝ) ^ 2 < 1 / 2)
    (hbsmall : 4 * b < 1 / 2) (hρlo : (d : ℝ) / 4 ≤ ρ ^ 2)
    (hρhi : ρ ^ 2 ≤ d) (hρpos : 0 < ρ) :
    (∫ θ in sphereCoordinateBand s ρ,
      Real.exp (a * regularization ε
        (momentumToFrequency (ρ • (θ : Point d))) ^ 2 +
          b * ⟪ρ • (θ : Point d), e⟫_ℝ ^ 2) ∂sphereAverage d) ≤
      Real.sqrt (sphereJointMomentBound ε (2 * a) (2 * b)) *
        Real.sqrt (2 * (3 / 5 : ℝ) ^ s.card) := by
  let := sphereAverage_probability hd
  let f : UnitSphere d → ℝ := fun θ => Real.exp
    (a * regularization ε (momentumToFrequency (ρ • (θ : Point d))) ^ 2 +
      b * ⟪ρ • (θ : Point d), e⟫_ℝ ^ 2)
  have hsq : (fun θ => f θ ^ 2) = fun θ : UnitSphere d => Real.exp
      ((2 * a) * regularization ε (momentumToFrequency (ρ • (θ : Point d))) ^ 2 +
        (2 * b) * ⟪ρ • (θ : Point d), e⟫_ℝ ^ 2) := by
    funext θ
    dsimp only [f]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hi : Integrable (fun θ => f θ ^ 2) (sphereAverage d) := by
    rw [hsq]
    exact integrable_sphere_joint_exp_sq ε e ρ (2 * a) (2 * b)
  have hf : Measurable f := by
    dsimp only [f]
    exact (Real.continuous_exp.comp
      ((continuous_const.mul ((continuous_sphere_regularization ε ρ).pow 2)).add
        (continuous_const.mul (by fun_prop)))).measurable
  have h := setIntegral_nonneg_le_square_moment (sphereAverage d) _ (f := f)
    (measurableSet_sphereCoordinateBand s ρ)
    hf
    (fun _ => (Real.exp_pos _).le) hi
  rw [hsq] at h
  have hmoment := integral_sphere_joint_exp_sq_le hd ε e he ρ (a := 2 * a) (b := 2 * b)
    (by positivity) (by positivity)
    (by convert hsmall using 1; ring)
    (by convert hbsmall using 1; ring) hρhi
  exact h.trans (mul_le_mul (Real.sqrt_le_sqrt hmoment)
    (Real.sqrt_le_sqrt (sphereCoordinateBand_exponential hd s hρlo hρpos))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem integral_supportedSphereWeight_band_le (hd : 0 < d)
    (ε : ℝ≥0) (v t : ℝ) (e : Point d) (he : ‖e‖ = 1) (s : Finset (Fin d))
    {ρ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsmall : 1600 * (4 * a) * (ε : ℝ) ^ 2 < 1 / 2)
    (hbsmall : 4 * b < 1 / 2) (hρlo : (d : ℝ) / 4 ≤ ρ ^ 2)
    (hρhi : ρ ^ 2 ≤ d) (hρpos : 0 < ρ) :
    (∫ θ in sphereCoordinateBand s ρ,
      supportedSphereWeight ε v t e ρ a b θ ∂sphereAverage d) ≤
      Real.sqrt (sphereJointMomentBound ε (2 * a) (2 * b)) *
        Real.sqrt (2 * (3 / 5 : ℝ) ^ s.card) :=
  (setIntegral_mono_on (integrable_supportedSphereWeight ε v t e ρ a b).integrableOn
    (integrable_sphere_joint_exp_sq ε e ρ a b).integrableOn
    (measurableSet_sphereCoordinateBand s ρ)
    (fun θ _ => supportedSphereWeight_le ε v t e ρ a b θ)).trans
      (integral_sphere_joint_exp_band_le hd ε e he s ha hb hsmall hbsmall
        hρlo hρhi hρpos)

theorem integral_supportedSphereWeight_negative_band_le (hd : 0 < d)
    (ε : ℝ≥0) {v t : ℝ} (hv : v ≤ 0) (ht : 0 ≤ t)
    (e : Point d) (he : ‖e‖ = 1) (s : Finset (Fin d))
    {ρ a b k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k)
    (hsmall : 1600 * (4 * (a + 2 * k)) * (ε : ℝ) ^ 2 < 1 / 2)
    (hbsmall : 4 * b < 1 / 2) (hρlo : (d : ℝ) / 4 ≤ ρ ^ 2)
    (hρhi : ρ ^ 2 ≤ d) (hρpos : 0 < ρ) :
    (∫ θ in sphereCoordinateBand s ρ,
      supportedSphereWeight ε v t e ρ a b θ ∂sphereAverage d) ≤
      Real.exp (2 * k * t ^ 2 - k * v ^ 2) *
        (Real.sqrt (sphereJointMomentBound ε (2 * (a + 2 * k)) (2 * b)) *
          Real.sqrt (2 * (3 / 5 : ℝ) ^ s.card)) := by
  have h := setIntegral_mono_on
    (integrable_supportedSphereWeight ε v t e ρ a b).integrableOn
    ((integrable_sphere_joint_exp_sq ε e ρ (a + 2 * k) b).const_mul
      (Real.exp (2 * k * t ^ 2 - k * v ^ 2))).integrableOn
    (measurableSet_sphereCoordinateBand s ρ)
    (fun θ _ => supportedSphereWeight_negative_le ε hv ht e ρ a b hk θ)
  rw [integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (integral_sphere_joint_exp_band_le hd ε e he s
      (by positivity : 0 ≤ a + 2 * k) hb hsmall hbsmall hρlo hρhi hρpos)
    (Real.exp_pos _).le)

theorem sphereCoordinateBand_ordinary_exponential (hd : 0 < d) (j : Fin d)
    {ρ : ℝ} (hρlo : (d : ℝ) / 4 ≤ ρ ^ 2) (hρpos : 0 < ρ) :
    (sphereAverage d).real (sphereCoordinateBand (Finset.Iio j) ρ) ≤
      2 * (3 / 5 : ℝ) ^ j.val := by
  simpa only [Fin.card_Iio] using
    sphereCoordinateBand_exponential hd (Finset.Iio j) hρlo hρpos

theorem integral_fullSupportedSphereWeight_band_le (hd : 0 < d)
    (ε : ℝ≥0) (N : ℕ) {δ c : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c)
    (v t : ℝ) (e : Point d) (he : ‖e‖ = 1) (s : Finset (Fin d))
    {ρ : ℝ} (hsmall : 1600 * (4 * (δ + 2 * c)) * (ε : ℝ) ^ 2 < 1 / 2)
    (hbsmall : 4 * δ < 1 / 2) (hρlo : (d : ℝ) / 4 ≤ ρ ^ 2)
    (hρhi : ρ ^ 2 ≤ d) (hρpos : 0 < ρ) :
    (∫ θ in sphereCoordinateBand s ρ,
      fullSupportedSphereWeight ε N c v t e ρ θ ∂sphereAverage d) ≤
      (polynomialEnvelopeConstant N δ c t * Real.exp (δ * |v| + c * v)) *
        (Real.sqrt (sphereJointMomentBound ε (2 * (δ + 2 * c)) (2 * δ)) *
          Real.sqrt (2 * (3 / 5 : ℝ) ^ s.card)) := by
  have h := setIntegral_mono_on
    (integrable_fullSupportedSphereWeight ε N hδ hc v t e ρ).integrableOn
    ((integrable_supportedSphereWeight ε v t e ρ (δ + 2 * c) δ).const_mul
      (polynomialEnvelopeConstant N δ c t * Real.exp (δ * |v| + c * v))).integrableOn
    (measurableSet_sphereCoordinateBand s ρ)
    (fun θ _ => fullSupportedSphereWeight_le ε N hδ hc v t e ρ θ)
  rw [integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (integral_supportedSphereWeight_band_le hd ε v t e he s
      (by positivity : 0 ≤ δ + 2 * c) hδ.le hsmall hbsmall hρlo hρhi hρpos)
    (mul_nonneg (polynomialEnvelopeConstant_nonneg N hδ c t) (Real.exp_pos _).le))

theorem integral_fullSupportedSphereWeight_negative_band_le (hd : 0 < d)
    (ε : ℝ≥0) (N : ℕ) {δ c v t k : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c)
    (hv : v ≤ 0) (ht : 0 ≤ t) (hk : 0 ≤ k)
    (e : Point d) (he : ‖e‖ = 1) (s : Finset (Fin d))
    {ρ : ℝ} (hsmall : 1600 * (4 * (δ + 2 * c + 2 * k)) * (ε : ℝ) ^ 2 < 1 / 2)
    (hbsmall : 4 * δ < 1 / 2) (hρlo : (d : ℝ) / 4 ≤ ρ ^ 2)
    (hρhi : ρ ^ 2 ≤ d) (hρpos : 0 < ρ) :
    (∫ θ in sphereCoordinateBand s ρ,
      fullSupportedSphereWeight ε N c v t e ρ θ ∂sphereAverage d) ≤
      (polynomialEnvelopeConstant N δ c t * Real.exp (δ * |v| + c * v)) *
        (Real.exp (2 * k * t ^ 2 - k * v ^ 2) *
          (Real.sqrt (sphereJointMomentBound ε (2 * (δ + 2 * c + 2 * k)) (2 * δ)) *
            Real.sqrt (2 * (3 / 5 : ℝ) ^ s.card))) := by
  have h := setIntegral_mono_on
    (integrable_fullSupportedSphereWeight ε N hδ hc v t e ρ).integrableOn
    ((integrable_supportedSphereWeight ε v t e ρ (δ + 2 * c) δ).const_mul
      (polynomialEnvelopeConstant N δ c t * Real.exp (δ * |v| + c * v))).integrableOn
    (measurableSet_sphereCoordinateBand s ρ)
    (fun θ _ => fullSupportedSphereWeight_le ε N hδ hc v t e ρ θ)
  rw [integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (integral_supportedSphereWeight_negative_band_le hd ε hv ht e he s
      (by positivity : 0 ≤ δ + 2 * c) hδ.le hk hsmall hbsmall hρlo hρhi hρpos)
    (mul_nonneg (polynomialEnvelopeConstant_nonneg N hδ c t) (Real.exp_pos _).le))

theorem sphereCoordinateBand_central_exponential (hd : 0 < d)
    {ρ : ℝ} (hρlo : (d : ℝ) / 4 ≤ ρ ^ 2) (hρpos : 0 < ρ) :
    (sphereAverage d).real (sphereCoordinateBand Finset.univ ρ) ≤
      2 * (3 / 5 : ℝ) ^ d := by
  simpa only [Finset.card_univ, Fintype.card_fin] using
    sphereCoordinateBand_exponential hd Finset.univ hρlo hρpos

end HighDimensionalNeumannPolya
