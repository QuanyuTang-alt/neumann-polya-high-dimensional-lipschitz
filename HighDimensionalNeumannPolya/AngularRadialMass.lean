module

public import HighDimensionalNeumannPolya.AngularRadialEnvelope

/-!
Full radial integration of the angular polynomial weight, including the
low-radius tail. The explicit bound has a coordinate-band gain and an
exponentially small term in the dimension. No radial region is omitted.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

def angularRadialMajorant (ε : ℝ≥0) (N n : ℕ) (δ c t k v : ℝ) : ℝ :=
  polynomialEnvelopeConstant N δ c t * angularBandGain n *
    (Real.sqrt (sphereJointMomentBound ε (2 * (δ + 2 * c)) (2 * δ)) *
      (Ici (0 : ℝ)).indicator (fun v => Real.exp (-v / 4)) v +
        angularNegativeRadialConstant ε δ c t k * Real.exp (-(k / 2) * v ^ 2))

def angularRadialMassConstant (ε : ℝ≥0) (N : ℕ) (δ c t k : ℝ) : ℝ :=
  polynomialEnvelopeConstant N δ c t *
    (4 * Real.sqrt (sphereJointMomentBound ε (2 * (δ + 2 * c)) (2 * δ)) +
      angularNegativeRadialConstant ε δ c t k * Real.sqrt (Real.pi / (k / 2)))

theorem angularRadialMassConstant_nonneg (ε : ℝ≥0) (N : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (c t k : ℝ) :
    0 ≤ angularRadialMassConstant ε N δ c t k :=
  mul_nonneg (polynomialEnvelopeConstant_nonneg N hδ c t)
    (add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (mul_nonneg (angularNegativeRadialConstant_nonneg ε δ c t k) (Real.sqrt_nonneg _)))

theorem angularRadialMajorant_nonneg (ε : ℝ≥0) (N n : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (c t k v : ℝ) :
    0 ≤ angularRadialMajorant ε N n δ c t k v :=
  mul_nonneg (mul_nonneg (polynomialEnvelopeConstant_nonneg N hδ c t)
    (angularBandGain_nonneg n))
    (add_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _))
      (mul_nonneg (angularNegativeRadialConstant_nonneg ε δ c t k) (Real.exp_pos _).le))

theorem integrable_angularRadialMajorant (ε : ℝ≥0) (N n : ℕ)
    (δ c t : ℝ) {k : ℝ} (hk : 0 < k) :
    Integrable (angularRadialMajorant ε N n δ c t k) :=
  ((integrable_positiveRadialQuarterExponential.const_mul _).add
    ((integrable_exp_neg_mul_sq (by positivity : 0 < k / 2)).const_mul _)).const_mul _

theorem integral_angularRadialMajorant (ε : ℝ≥0) (N n : ℕ)
    (δ c t : ℝ) {k : ℝ} (hk : 0 < k) :
    (∫ v : ℝ, angularRadialMajorant ε N n δ c t k v) =
      angularRadialMassConstant ε N δ c t k * angularBandGain n := by
  unfold angularRadialMajorant angularRadialMassConstant
  rw [integral_const_mul, integral_add
    (integrable_positiveRadialQuarterExponential.const_mul _)
    ((integrable_exp_neg_mul_sq (by positivity : 0 < k / 2)).const_mul _),
    integral_const_mul, integral_const_mul, integral_positiveRadialQuarterExponential,
    integral_gaussian]
  ring

theorem fullBandRadialEnvelope_le_majorant_near (hd : 4 ≤ d) (ε : ℝ≥0) (N : ℕ)
    {δ c t k : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c) (ht : 0 ≤ t) (hk : 0 < k)
    (hdecay : δ + c ≤ 1 / 4)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1) (s : Finset (Fin d))
    (hsmall : 1600 * (4 * (δ + 2 * c + 2 * k)) * (ε : ℝ) ^ 2 < 1 / 2)
    (hbsmall : 4 * δ < 1 / 2) {v : ℝ} (hvhi : v ≤ (d : ℝ) / 4) :
    fullBandRadialEnvelope ε N c t e s v ≤
      angularRadialMajorant ε N s.card δ c t k v := by
  unfold angularRadialMajorant
  by_cases hv : 0 ≤ v
  · have hsmall' : 1600 * (4 * (δ + 2 * c)) * (ε : ℝ) ^ 2 < 1 / 2 := by
      have hm := mul_nonneg hk.le (sq_nonneg (ε : ℝ))
      nlinarith only [hsmall, hm]
    rw [indicator_of_mem hv]
    have h := fullBandRadialEnvelope_positive_le hd ε N (t := t) hδ hc hv hvhi hdecay
      e he s hsmall' hbsmall
    exact (h.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg
        (angularNegativeRadialConstant_nonneg ε δ c t k) (Real.exp_pos _).le))
      (mul_nonneg (polynomialEnvelopeConstant_nonneg N hδ c t) (angularBandGain_nonneg _)))
  · rw [indicator_of_notMem hv, mul_zero, zero_add]
    exact (fullBandRadialEnvelope_negative_le hd ε N hδ hc (le_of_not_ge hv)
      ht hk hp e he s hsmall hbsmall).trans_eq (by ring)

theorem integrable_fullBandRadialEnvelope (hd : 4 ≤ d) (ε : ℝ≥0) (N : ℕ)
    {δ c t k : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c) (ht : 0 ≤ t) (hk : 0 < k)
    (hdecay : δ + c ≤ 1 / 4)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1) (s : Finset (Fin d))
    (hsmall : 1600 * (4 * (δ + 2 * c + 2 * k)) * (ε : ℝ) ^ 2 < 1 / 2)
    (hbsmall : 4 * δ < 1 / 2) :
    Integrable (fullBandRadialEnvelope ε N c t e s) := by
  have hsmall' : 1600 * (2 * (δ + 2 * c + 2 * k)) * (ε : ℝ) ^ 2 < 1 / 2 := by
    have hm := mul_nonneg (by positivity : 0 ≤ δ + 2 * c + 2 * k) (sq_nonneg (ε : ℝ))
    nlinarith only [hsmall, hm]
  apply (integrable_fullModulatedRadialEnvelope hd ε N hδ hc ht hk hdecay hp e he
    hsmall' (by linarith only [hbsmall])).mono'
  · exact (measurable_fullBandRadialEnvelope (by omega : 2 ≤ d) ε N c t e s).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (fullBandRadialEnvelope_nonneg (by omega : 0 < d) ε N c t e s v)]
      exact fullBandRadialEnvelope_le_full (by omega : 0 < d) ε N hδ hc t e s v

theorem fullModulatedRadialEnvelope_positive_le (hd : 4 ≤ d) (ε : ℝ≥0) (N : ℕ)
    {δ c t : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c) (hdecay : δ + c ≤ 1 / 4)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1)
    (hsmall : 1600 * (2 * (δ + 2 * c)) * (ε : ℝ) ^ 2 < 1 / 2)
    (hbsmall : 2 * δ < 1 / 2) {v : ℝ} (hv : 0 ≤ v) :
    fullModulatedRadialEnvelope ε N c t e v ≤
      polynomialEnvelopeConstant N δ c t * sphereJointMomentBound ε (δ + 2 * c) δ *
        Real.exp (-v / 4) := by
  have h := (fullModulatedRadialEnvelope_le (by omega : 0 < d) ε N hδ hc t e v).trans
    (mul_le_mul_of_nonneg_left
      (modulatedRadialEnvelope_positive_le hd ε hp hv e he (by positivity : 0 ≤ δ + 2 * c)
        hδ.le hsmall hbsmall)
      (mul_nonneg (polynomialEnvelopeConstant_nonneg N hδ c t) (Real.exp_pos _).le))
  have heq : (polynomialEnvelopeConstant N δ c t * Real.exp (δ * |v| + c * v)) *
      (sphereJointMomentBound ε (δ + 2 * c) δ * Real.exp (-v / 2)) =
      polynomialEnvelopeConstant N δ c t * sphereJointMomentBound ε (δ + 2 * c) δ *
        Real.exp ((δ + c) * v - v / 2) := by
    rw [abs_of_nonneg hv,
      show (δ + c) * v - v / 2 = (δ * v + c * v) + (-v / 2) by ring]
    simp only [Real.exp_add]
    ring
  rw [heq] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    have hm := mul_le_mul_of_nonneg_right hdecay hv
    linarith only [hm])) (mul_nonneg (polynomialEnvelopeConstant_nonneg N hδ c t)
      (sphereJointMomentBound_nonneg ε _ _)))

theorem integral_fullBandRadialEnvelope_le (hd : 4 ≤ d) (ε : ℝ≥0) (N : ℕ)
    {δ c t k : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c) (ht : 0 ≤ t) (hk : 0 < k)
    (hdecay : δ + c ≤ 1 / 4)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1) (s : Finset (Fin d))
    (hsmall : 1600 * (4 * (δ + 2 * c + 2 * k)) * (ε : ℝ) ^ 2 < 1 / 2)
    (hbsmall : 4 * δ < 1 / 2) :
    (∫ v : ℝ, fullBandRadialEnvelope ε N c t e s v) ≤
      angularRadialMassConstant ε N δ c t k * angularBandGain s.card +
        4 * polynomialEnvelopeConstant N δ c t * sphereJointMomentBound ε (δ + 2 * c) δ *
          Real.exp (-(d : ℝ) / 16) := by
  have hi := integrable_fullBandRadialEnvelope hd ε N hδ hc ht hk hdecay hp e he s
    hsmall hbsmall
  have hj := integrable_angularRadialMajorant ε N s.card δ c t hk
  have hnear : (∫ v in Iic ((d : ℝ) / 4), fullBandRadialEnvelope ε N c t e s v) ≤
      angularRadialMassConstant ε N δ c t k * angularBandGain s.card :=
    ((integral_mono_ae hi.integrableOn hj.integrableOn (by
      filter_upwards [ae_restrict_mem measurableSet_Iic] with v hv
      exact fullBandRadialEnvelope_le_majorant_near hd ε N hδ hc ht hk hdecay hp
        e he s hsmall hbsmall hv)).trans
      (setIntegral_le_integral hj (Filter.Eventually.of_forall
        (angularRadialMajorant_nonneg ε N s.card hδ c t k)))).trans_eq
      (integral_angularRadialMajorant ε N s.card δ c t hk)
  have hg : IntegrableOn (fun v : ℝ => Real.exp (-v / 4)) (Ioi ((d : ℝ) / 4)) := by
    apply (integrableOn_exp_mul_Ioi (by norm_num : (-1 / 4 : ℝ) < 0) _).congr
    exact Filter.Eventually.of_forall fun v => by
      change Real.exp ((-1 / 4) * v) = Real.exp (-v / 4)
      congr 1
      ring
  have hsmall' : 1600 * (2 * (δ + 2 * c)) * (ε : ℝ) ^ 2 < 1 / 2 := by
    have hm := mul_nonneg (by positivity : 0 ≤ δ + 2 * c) (sq_nonneg (ε : ℝ))
    have hmk := mul_nonneg hk.le (sq_nonneg (ε : ℝ))
    nlinarith only [hsmall, hm, hmk]
  have htail := integral_mono_ae hi.integrableOn (hg.const_mul
    (polynomialEnvelopeConstant N δ c t * sphereJointMomentBound ε (δ + 2 * c) δ)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      change (d : ℝ) / 4 < v at hv
      exact (fullBandRadialEnvelope_le_full (by omega : 0 < d) ε N hδ hc t e s v).trans
        (fullModulatedRadialEnvelope_positive_le hd ε N hδ hc hdecay hp e he hsmall'
          (by linarith only [hbsmall])
          (by linarith only [hv, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)])))
  have heq : (fun v : ℝ => Real.exp (-v / 4)) = fun v => Real.exp ((-1 / 4) * v) := by
    funext v; congr 1; ring
  rw [integral_const_mul, heq, integral_exp_mul_Ioi (by norm_num : (-1 / 4 : ℝ) < 0)] at htail
  have htail' : (∫ v in Ioi ((d : ℝ) / 4), fullBandRadialEnvelope ε N c t e s v) ≤
      4 * polynomialEnvelopeConstant N δ c t * sphereJointMomentBound ε (δ + 2 * c) δ *
        Real.exp (-(d : ℝ) / 16) := by
    convert htail using 1
    rw [show (-1 / 4 : ℝ) * ((d : ℝ) / 4) = -(d : ℝ) / 16 by ring]
    ring
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := (d : ℝ) / 4)
    hi.integrableOn hi.integrableOn]
  exact add_le_add hnear htail'

end HighDimensionalNeumannPolya
