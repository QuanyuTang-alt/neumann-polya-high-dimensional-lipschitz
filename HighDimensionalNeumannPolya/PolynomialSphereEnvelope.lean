module

public import HighDimensionalNeumannPolya.ModulatedRadialMass

/-!
The full polynomial and x-exponential weight in source equation mix:rad.
The polynomial degree is arbitrary and the normalization uses the actual
coordinate regularization and any actual unit direction.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def polynomialEnvelopeConstant (N : ℕ) (δ c t : ℝ) : ℝ :=
  (N.factorial : ℝ) / δ ^ N * Real.exp (3 * δ + c * (t + 1))

theorem polynomialEnvelopeConstant_nonneg (N : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (c t : ℝ) : 0 ≤ polynomialEnvelopeConstant N δ c t := by
  unfold polynomialEnvelopeConstant
  positivity

theorem polynomial_le_scaled_exp (N : ℕ) {δ q : ℝ}
    (hδ : 0 < δ) (hq : 0 ≤ q) :
    q ^ N ≤ ((N.factorial : ℝ) / δ ^ N) * Real.exp (δ * q) := by
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have h := (div_le_iff₀ hf).mp
    (Real.pow_div_factorial_le_exp (δ * q) (mul_nonneg hδ.le hq) N)
  rw [mul_pow] at h
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (pow_pos hδ N)).mpr
  exact (by simpa only [mul_comm] using h)

theorem polynomial_weight_base_le (s g z : ℝ) :
    1 + |s| + g + |z| ≤ 3 + |s| + g ^ 2 + z ^ 2 := by
  have hg' : g ≤ 1 + g ^ 2 := by nlinarith only [sq_nonneg (g - 1)]
  have hz : |z| ≤ 1 + z ^ 2 := by
    nlinarith only [sq_nonneg (|z| - 1), sq_abs z]
  linarith only [hg', hz]

def fullSupportedWeight (N : ℕ) (c s t g z : ℝ) : ℝ :=
  if 0 ≤ s + t + g then
    (1 + |s| + g + |z|) ^ N * Real.exp (c * (s + t + g + g ^ 2))
  else 0

theorem fullSupportedWeight_nonneg (N : ℕ) (c s t z : ℝ) {g : ℝ}
    (hg : 0 ≤ g) : 0 ≤ fullSupportedWeight N c s t g z := by
  unfold fullSupportedWeight
  split_ifs
  · exact mul_nonneg (pow_nonneg (by positivity) N) (Real.exp_pos _).le
  · exact le_refl 0

theorem fullSupportedWeight_le (N : ℕ) {δ c : ℝ} (hδ : 0 < δ)
    (hc : 0 ≤ c) (s t z : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    fullSupportedWeight N c s t g z ≤
      polynomialEnvelopeConstant N δ c t * Real.exp (δ * |s| + c * s) *
        (if 0 ≤ s + t + g then Real.exp ((δ + 2 * c) * g ^ 2 + δ * z ^ 2)
        else 0) := by
  unfold fullSupportedWeight
  split_ifs with hx
  · have hp := (pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |s| + g + |z|)
        (polynomial_weight_base_le s g z) N).trans
      (polynomial_le_scaled_exp N hδ
        (by positivity : 0 ≤ 3 + |s| + g ^ 2 + z ^ 2))
    have hg' : g ≤ 1 + g ^ 2 := by nlinarith only [sq_nonneg (g - 1)]
    have he : c * (s + t + g + g ^ 2) ≤ c * s + c * (t + 1) + 2 * c * g ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hg' hc
      nlinarith only [h]
    calc
      _ ≤ ((N.factorial : ℝ) / δ ^ N *
          Real.exp (δ * (3 + |s| + g ^ 2 + z ^ 2))) *
          Real.exp (c * s + c * (t + 1) + 2 * c * g ^ 2) :=
        mul_le_mul hp (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by positivity)
      _ = _ := by
        unfold polynomialEnvelopeConstant
        simp only [← Real.exp_add, mul_assoc]
        congr 2
        ring
  · rw [mul_zero]

def fullSupportedSphereWeight (ε : ℝ≥0) (N : ℕ) (c s t : ℝ)
    (e : Point d) (ρ : ℝ) (θ : UnitSphere d) : ℝ :=
  fullSupportedWeight N c s t
    (regularization ε (momentumToFrequency (ρ • (θ : Point d))))
    ⟪ρ • (θ : Point d), e⟫_ℝ

theorem fullSupportedSphereWeight_nonneg (ε : ℝ≥0) (N : ℕ) (c s t : ℝ)
    (e : Point d) (ρ : ℝ) (θ : UnitSphere d) :
    0 ≤ fullSupportedSphereWeight ε N c s t e ρ θ :=
  fullSupportedWeight_nonneg N c s t _
    (regularization_nonneg ε (momentumToFrequency (ρ • (θ : Point d))))

theorem fullSupportedSphereWeight_le (ε : ℝ≥0) (N : ℕ)
    {δ c : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c) (s t : ℝ)
    (e : Point d) (ρ : ℝ) (θ : UnitSphere d) :
    fullSupportedSphereWeight ε N c s t e ρ θ ≤
      (polynomialEnvelopeConstant N δ c t * Real.exp (δ * |s| + c * s)) *
        supportedSphereWeight ε s t e ρ (δ + 2 * c) δ θ :=
  fullSupportedWeight_le N hδ hc s t _
    (regularization_nonneg ε (momentumToFrequency (ρ • (θ : Point d))))

theorem measurable_fullSupportedSphereWeight (ε : ℝ≥0) (N : ℕ)
    (c s t : ℝ) (e : Point d) (ρ : ℝ) :
    Measurable (fullSupportedSphereWeight ε N c s t e ρ) := by
  have hg := continuous_sphere_regularization (d := d) ε ρ
  have hz : Continuous (fun θ : UnitSphere d => ⟪ρ • (θ : Point d), e⟫_ℝ) := by
    fun_prop
  unfold fullSupportedSphereWeight fullSupportedWeight
  exact (((continuous_const.add hg).add hz.abs).pow N |>.mul
    (Real.continuous_exp.comp
      (continuous_const.mul ((continuous_const.add hg).add (hg.pow 2))))).measurable.ite
    (measurableSet_le measurable_const (continuous_const.add hg).measurable)
    measurable_const

theorem integrable_fullSupportedSphereWeight (ε : ℝ≥0) (N : ℕ)
    {δ c : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c) (s t : ℝ)
    (e : Point d) (ρ : ℝ) :
    Integrable (fullSupportedSphereWeight ε N c s t e ρ) (sphereAverage d) := by
  apply ((integrable_supportedSphereWeight ε s t e ρ (δ + 2 * c) δ).const_mul
    (polynomialEnvelopeConstant N δ c t * Real.exp (δ * |s| + c * s))).mono'
  · exact (measurable_fullSupportedSphereWeight ε N c s t e ρ).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun θ => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (fullSupportedSphereWeight_nonneg ε N c s t e ρ θ)]
      exact fullSupportedSphereWeight_le ε N hδ hc s t e ρ θ

def fullSourceSphereEnvelope (ε : ℝ≥0) (N : ℕ) (c t : ℝ)
    (e : Point d) (s : ℝ) : ℝ :=
  ∫ θ : UnitSphere d,
    fullSupportedSphereWeight ε N c s t e (Real.sqrt ((d : ℝ) / 2 - s)) θ
      ∂sphereAverage d

def fullModulatedRadialEnvelope (ε : ℝ≥0) (N : ℕ) (c t : ℝ)
    (e : Point d) (s : ℝ) : ℝ :=
  radialDensity ((d : ℝ) / 2) 0 s * fullSourceSphereEnvelope ε N c t e s

theorem fullSourceSphereEnvelope_le (ε : ℝ≥0) (N : ℕ)
    {δ c : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c) (t : ℝ)
    (e : Point d) (s : ℝ) :
    fullSourceSphereEnvelope ε N c t e s ≤
      (polynomialEnvelopeConstant N δ c t * Real.exp (δ * |s| + c * s)) *
        sourceSphereEnvelope ε t e (δ + 2 * c) δ s := by
  exact (integral_mono
    (integrable_fullSupportedSphereWeight ε N hδ hc s t e _)
    ((integrable_supportedSphereWeight ε s t e _ (δ + 2 * c) δ).const_mul _)
    (fullSupportedSphereWeight_le ε N hδ hc s t e _)).trans_eq
      (integral_const_mul _ _)

theorem fullModulatedRadialEnvelope_le (hd : 0 < d) (ε : ℝ≥0) (N : ℕ)
    {δ c : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c) (t : ℝ)
    (e : Point d) (s : ℝ) :
    fullModulatedRadialEnvelope ε N c t e s ≤
      (polynomialEnvelopeConstant N δ c t * Real.exp (δ * |s| + c * s)) *
        modulatedRadialEnvelope ε t e (δ + 2 * c) δ s := by
  exact (mul_le_mul_of_nonneg_left
    (fullSourceSphereEnvelope_le ε N hδ hc t e s)
    (radialDensity_nonneg (by positivity : (0 : ℝ) < d / 2) s)).trans_eq (by
      unfold modulatedRadialEnvelope
      ring)

end HighDimensionalNeumannPolya
