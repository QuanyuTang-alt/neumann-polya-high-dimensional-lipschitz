module

public import HighDimensionalNeumannPolya.PolynomialSphereEnvelope

/-!
Integrability and an explicit dimension-independent mass bound for the
complete source polynomial weight. No Bochner integral bound is used
before integrability has been established.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem fullSourceSphereEnvelope_nonneg (ε : ℝ≥0) (N : ℕ) (c t : ℝ)
    (e : Point d) (s : ℝ) : 0 ≤ fullSourceSphereEnvelope ε N c t e s :=
  integral_nonneg (fullSupportedSphereWeight_nonneg ε N c s t e _)

theorem fullModulatedRadialEnvelope_nonneg (hd : 0 < d) (ε : ℝ≥0) (N : ℕ)
    (c t : ℝ) (e : Point d) (s : ℝ) :
    0 ≤ fullModulatedRadialEnvelope ε N c t e s :=
  mul_nonneg (radialDensity_nonneg (by positivity : (0 : ℝ) < d / 2) s)
    (fullSourceSphereEnvelope_nonneg ε N c t e s)

theorem measurable_fullSourceSphereEnvelope (ε : ℝ≥0) (N : ℕ)
    (c t : ℝ) (e : Point d) :
    Measurable (fullSourceSphereEnvelope ε N c t e) := by
  have hy : Continuous (fun z : ℝ × UnitSphere d =>
      Real.sqrt ((d : ℝ) / 2 - z.1) • (z.2 : Point d)) := by fun_prop
  have hg := (regularization_continuous ε).comp (momentumToFrequency_continuous.comp hy)
  have hz : Continuous (fun z : ℝ × UnitSphere d =>
      ⟪Real.sqrt ((d : ℝ) / 2 - z.1) • (z.2 : Point d), e⟫_ℝ) :=
    hy.inner continuous_const
  have hf : Measurable (fun z : ℝ × UnitSphere d =>
      fullSupportedSphereWeight ε N c z.1 t e
        (Real.sqrt ((d : ℝ) / 2 - z.1)) z.2) := by
    unfold fullSupportedSphereWeight fullSupportedWeight
    exact (((((continuous_const.add continuous_fst.abs).add hg).add hz.abs).pow N).mul
      (Real.continuous_exp.comp (continuous_const.mul
        (((continuous_fst.add continuous_const).add hg).add (hg.pow 2))))).measurable.ite
      (measurableSet_le measurable_const
        (((continuous_fst.add continuous_const).add hg).measurable))
      measurable_const
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_fullModulatedRadialEnvelope (hd : 2 ≤ d)
    (ε : ℝ≥0) (N : ℕ) (c t : ℝ) (e : Point d) :
    Measurable (fullModulatedRadialEnvelope ε N c t e) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact (measurable_radialDensity (by linarith only [hd']) 0).mul
    (measurable_fullSourceSphereEnvelope ε N c t e)

theorem exp_scaled_linear_gaussian_le {k : ℝ} (hk : 0 < k) (a s : ℝ) :
    Real.exp (-a * s - (k / 2) * s ^ 2) ≤
      Real.exp (a ^ 2 / k) * Real.exp (-(k / 4) * s ^ 2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h : 0 ≤ (k * s + 2 * a) ^ 2 / (4 * k) :=
    div_nonneg (sq_nonneg _) (by positivity)
  have he : (k * s + 2 * a) ^ 2 / (4 * k) =
      (k / 4) * s ^ 2 + a * s + a ^ 2 / k := by
    field_simp
    ring
  rw [he] at h
  linarith only [h]

def fullRadialEnvelopeMajorant (ε : ℝ≥0) (N : ℕ) (δ c t k s : ℝ) : ℝ :=
  polynomialEnvelopeConstant N δ c t *
    (sphereJointMomentBound ε (δ + 2 * c) δ *
      (Ici (0 : ℝ)).indicator (fun s => Real.exp (-s / 4)) s +
    (negativeRadialEnvelopeConstant ε t (δ + 2 * c) δ k *
      Real.exp (δ ^ 2 / k)) * Real.exp (-(k / 4) * s ^ 2))

theorem integrable_positiveRadialQuarterExponential :
    Integrable ((Ici (0 : ℝ)).indicator (fun s => Real.exp (-s / 4))) := by
  rw [integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  apply (integrableOn_exp_mul_Ioi (by norm_num : (-1 / 4 : ℝ) < 0) 0).congr
  exact Filter.Eventually.of_forall fun s => by
    change Real.exp ((-1 / 4) * s) = Real.exp (-s / 4)
    congr 1
    ring

theorem integral_positiveRadialQuarterExponential :
    (∫ s : ℝ, (Ici (0 : ℝ)).indicator (fun s => Real.exp (-s / 4)) s) = 4 := by
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  have heq : (fun s : ℝ => Real.exp (-s / 4)) =
      fun s => Real.exp ((-1 / 4) * s) := by
    funext s
    congr 1
    ring
  rw [heq, integral_exp_mul_Ioi (by norm_num : (-1 / 4 : ℝ) < 0)]
  norm_num

theorem integrable_fullRadialEnvelopeMajorant (ε : ℝ≥0) (N : ℕ)
    (δ c t : ℝ) {k : ℝ} (hk : 0 < k) :
    Integrable (fullRadialEnvelopeMajorant ε N δ c t k) :=
  ((integrable_positiveRadialQuarterExponential.const_mul _).add
    ((integrable_exp_neg_mul_sq (by positivity : 0 < k / 4)).const_mul _)).const_mul _

def fullRadialMassBound (ε : ℝ≥0) (N : ℕ) (δ c t k : ℝ) : ℝ :=
  polynomialEnvelopeConstant N δ c t *
    (4 * sphereJointMomentBound ε (δ + 2 * c) δ +
    negativeRadialEnvelopeConstant ε t (δ + 2 * c) δ k *
      Real.exp (δ ^ 2 / k) * Real.sqrt (Real.pi / (k / 4)))

theorem integral_fullRadialEnvelopeMajorant (ε : ℝ≥0) (N : ℕ)
    (δ c t : ℝ) {k : ℝ} (hk : 0 < k) :
    (∫ s : ℝ, fullRadialEnvelopeMajorant ε N δ c t k s) =
      fullRadialMassBound ε N δ c t k := by
  unfold fullRadialEnvelopeMajorant fullRadialMassBound
  rw [integral_const_mul, integral_add
    (integrable_positiveRadialQuarterExponential.const_mul _)
    ((integrable_exp_neg_mul_sq (by positivity : 0 < k / 4)).const_mul _),
    integral_const_mul, integral_const_mul, integral_positiveRadialQuarterExponential,
    integral_gaussian]
  ring

theorem fullModulatedRadialEnvelope_le_majorant (hd : 4 ≤ d)
    (ε : ℝ≥0) (N : ℕ) {δ c t k : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c)
    (ht : 0 ≤ t) (hk : 0 < k) (hdecay : δ + c ≤ 1 / 4)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1)
    (hsmall : 1600 * (2 * (δ + 2 * c + 2 * k)) * (ε : ℝ) ^ 2 < 1 / 2)
    (hbsmall : 2 * δ < 1 / 2) (s : ℝ) :
    fullModulatedRadialEnvelope ε N c t e s ≤
      fullRadialEnvelopeMajorant ε N δ c t k s := by
  have hC := polynomialEnvelopeConstant_nonneg N hδ c t
  have ha : 0 ≤ δ + 2 * c := by positivity
  have hsmall' : 1600 * (2 * (δ + 2 * c)) * (ε : ℝ) ^ 2 < 1 / 2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith only [hk] : 2 * (δ + 2 * c) ≤ 2 * (δ + 2 * c + 2 * k))
      (by norm_num : (0 : ℝ) ≤ 1600)) (sq_nonneg _)).trans_lt hsmall
  have h := fullModulatedRadialEnvelope_le (by omega : 0 < d) ε N hδ hc t e s
  unfold fullRadialEnvelopeMajorant
  by_cases hs : 0 ≤ s
  · rw [indicator_of_mem hs]
    have hm := modulatedRadialEnvelope_positive_le hd ε hp hs e he ha hδ.le
      hsmall' hbsmall
    have hp' := h.trans (mul_le_mul_of_nonneg_left hm
      (mul_nonneg hC (Real.exp_pos _).le))
    have heq : (polynomialEnvelopeConstant N δ c t * Real.exp (δ * |s| + c * s)) *
        (sphereJointMomentBound ε (δ + 2 * c) δ * Real.exp (-s / 2)) =
        polynomialEnvelopeConstant N δ c t *
          (sphereJointMomentBound ε (δ + 2 * c) δ *
            Real.exp ((δ + c) * s - s / 2)) := by
      rw [abs_of_nonneg hs, show (δ + c) * s - s / 2 =
        (δ * s + c * s) + (-s / 2) by ring]
      simp only [Real.exp_add]
      ring
    have he' : Real.exp ((δ + c) * s - s / 2) ≤ Real.exp (-s / 4) :=
      Real.exp_le_exp.mpr (by
        have hm' := mul_le_mul_of_nonneg_right hdecay hs
        linarith only [hm'])
    exact (hp'.trans_eq heq).trans (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left he' (sphereJointMomentBound_nonneg ε _ _)).trans
        (le_add_of_nonneg_right (by
          exact mul_nonneg (mul_nonneg
            (negativeRadialEnvelopeConstant_nonneg ε t _ _ k) (Real.exp_pos _).le)
            (Real.exp_pos _).le))) hC)
  · have hs' : s ≤ 0 := le_of_not_ge hs
    rw [indicator_of_notMem hs, mul_zero, zero_add]
    have hm := modulatedRadialEnvelope_negative_le hd ε hp hs' ht e he ha hδ.le hk
      hsmall hbsmall
    change modulatedRadialEnvelope ε t e (δ + 2 * c) δ s ≤
      negativeRadialEnvelopeConstant ε t (δ + 2 * c) δ k *
        Real.exp (-(k / 2) * s ^ 2) at hm
    have hp' := h.trans (mul_le_mul_of_nonneg_left hm
      (mul_nonneg hC (Real.exp_pos _).le))
    have heq : (polynomialEnvelopeConstant N δ c t * Real.exp (δ * |s| + c * s)) *
        (negativeRadialEnvelopeConstant ε t (δ + 2 * c) δ k *
          Real.exp (-(k / 2) * s ^ 2)) =
        polynomialEnvelopeConstant N δ c t *
          (negativeRadialEnvelopeConstant ε t (δ + 2 * c) δ k *
            Real.exp (-δ * s + c * s - (k / 2) * s ^ 2)) := by
      rw [abs_of_nonpos hs', show -δ * s + c * s - (k / 2) * s ^ 2 =
        (δ * (-s) + c * s) + (-(k / 2) * s ^ 2) by ring]
      simp only [Real.exp_add]
      ring
    have he' : Real.exp (-δ * s + c * s - (k / 2) * s ^ 2) ≤
        Real.exp (δ ^ 2 / k) * Real.exp (-(k / 4) * s ^ 2) :=
      (Real.exp_le_exp.mpr (by
        have hcs : c * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc hs'
        linarith only [hcs])).trans (exp_scaled_linear_gaussian_le hk δ s)
    exact ((hp'.trans_eq heq).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left he'
        (negativeRadialEnvelopeConstant_nonneg ε t _ _ k)) hC)).trans_eq (by ring)

theorem integrable_fullModulatedRadialEnvelope (hd : 4 ≤ d)
    (ε : ℝ≥0) (N : ℕ) {δ c t k : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c)
    (ht : 0 ≤ t) (hk : 0 < k) (hdecay : δ + c ≤ 1 / 4)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1)
    (hsmall : 1600 * (2 * (δ + 2 * c + 2 * k)) * (ε : ℝ) ^ 2 < 1 / 2)
    (hbsmall : 2 * δ < 1 / 2) :
    Integrable (fullModulatedRadialEnvelope ε N c t e) := by
  apply (integrable_fullRadialEnvelopeMajorant ε N δ c t hk).mono'
  · exact (measurable_fullModulatedRadialEnvelope
      (by omega : 2 ≤ d) ε N c t e).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (fullModulatedRadialEnvelope_nonneg (by omega : 0 < d) ε N c t e s)]
      exact fullModulatedRadialEnvelope_le_majorant hd ε N hδ hc ht hk hdecay hp
        e he hsmall hbsmall s

theorem integral_fullModulatedRadialEnvelope_le (hd : 4 ≤ d)
    (ε : ℝ≥0) (N : ℕ) {δ c t k : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c)
    (ht : 0 ≤ t) (hk : 0 < k) (hdecay : δ + c ≤ 1 / 4)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1)
    (hsmall : 1600 * (2 * (δ + 2 * c + 2 * k)) * (ε : ℝ) ^ 2 < 1 / 2)
    (hbsmall : 2 * δ < 1 / 2) :
    (∫ s : ℝ, fullModulatedRadialEnvelope ε N c t e s) ≤
      fullRadialMassBound ε N δ c t k :=
  (integral_mono
    (integrable_fullModulatedRadialEnvelope hd ε N hδ hc ht hk hdecay hp
      e he hsmall hbsmall)
    (integrable_fullRadialEnvelopeMajorant ε N δ c t hk)
    (fullModulatedRadialEnvelope_le_majorant hd ε N hδ hc ht hk hdecay hp
      e he hsmall hbsmall)).trans_eq
        (integral_fullRadialEnvelopeMajorant ε N δ c t hk)

end HighDimensionalNeumannPolya
