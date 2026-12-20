module

public import HighDimensionalNeumannPolya.ModulatedRadialEnvelope

/-!
Explicit dimension-independent mass and radial tails for the actual
modulated envelope. Integrability is established before any integral
is evaluated or bounded.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

def negativeRadialEnvelopeConstant (ε : ℝ≥0) (t a b k : ℝ) : ℝ :=
  Real.exp (2 * k * t ^ 2) * Real.exp (1 / (2 * k)) *
    sphereJointMomentBound ε (a + 2 * k) b

theorem negativeRadialEnvelopeConstant_nonneg (ε : ℝ≥0) (t a b k : ℝ) :
    0 ≤ negativeRadialEnvelopeConstant ε t a b k :=
  mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    (sphereJointMomentBound_nonneg ε _ _)

def radialEnvelopeMajorant (ε : ℝ≥0) (t a b k s : ℝ) : ℝ :=
  sphereJointMomentBound ε a b * (Ici (0 : ℝ)).indicator
    (fun s => Real.exp (-s / 2)) s +
  negativeRadialEnvelopeConstant ε t a b k * Real.exp (-(k / 2) * s ^ 2)

theorem integrable_positiveRadialExponential :
    Integrable ((Ici (0 : ℝ)).indicator (fun s => Real.exp (-s / 2))) := by
  rw [integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  apply (integrableOn_exp_mul_Ioi (by norm_num : (-1 / 2 : ℝ) < 0) 0).congr
  exact Filter.Eventually.of_forall fun s => by
    change Real.exp ((-1 / 2) * s) = Real.exp (-s / 2)
    congr 1
    ring

theorem integral_positiveRadialExponential :
    (∫ s : ℝ, (Ici (0 : ℝ)).indicator (fun s => Real.exp (-s / 2)) s) = 2 := by
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  have heq : (fun s : ℝ => Real.exp (-s / 2)) =
      fun s => Real.exp ((-1 / 2) * s) := by
    funext s
    congr 1
    ring
  rw [heq, integral_exp_mul_Ioi (by norm_num : (-1 / 2 : ℝ) < 0)]
  norm_num

theorem integrable_radialEnvelopeMajorant (ε : ℝ≥0) (t a b : ℝ)
    {k : ℝ} (hk : 0 < k) :
    Integrable (radialEnvelopeMajorant ε t a b k) :=
  (integrable_positiveRadialExponential.const_mul (sphereJointMomentBound ε a b)).add
    ((integrable_exp_neg_mul_sq (by positivity : 0 < k / 2)).const_mul
      (negativeRadialEnvelopeConstant ε t a b k))

theorem integral_radialEnvelopeMajorant (ε : ℝ≥0) (t a b : ℝ)
    {k : ℝ} (hk : 0 < k) :
    (∫ s : ℝ, radialEnvelopeMajorant ε t a b k s) =
      2 * sphereJointMomentBound ε a b +
        negativeRadialEnvelopeConstant ε t a b k * Real.sqrt (Real.pi / (k / 2)) := by
  simp_rw [radialEnvelopeMajorant]
  rw [integral_add
      (integrable_positiveRadialExponential.const_mul (sphereJointMomentBound ε a b))
      ((integrable_exp_neg_mul_sq (by positivity : 0 < k / 2)).const_mul
        (negativeRadialEnvelopeConstant ε t a b k)),
    integral_const_mul, integral_const_mul, integral_positiveRadialExponential,
    integral_gaussian]
  ring

theorem modulatedRadialEnvelope_le_majorant (hd : 4 ≤ d) (ε : ℝ≥0) {t : ℝ}
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (ht : 0 ≤ t) (e : Point d) (he : ‖e‖ = 1)
    {a b k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 < k)
    (hsmall : 1600 * (2 * (a + 2 * k)) * (ε : ℝ) ^ 2 < 1 / 2)
    (hbsmall : 2 * b < 1 / 2) (s : ℝ) :
    modulatedRadialEnvelope ε t e a b s ≤ radialEnvelopeMajorant ε t a b k s := by
  unfold radialEnvelopeMajorant
  by_cases hs : 0 ≤ s
  · rw [indicator_of_mem hs]
    have hsmall' : 1600 * (2 * a) * (ε : ℝ) ^ 2 < 1 / 2 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by linarith only [hk] : 2 * a ≤ 2 * (a + 2 * k))
        (by norm_num : (0 : ℝ) ≤ 1600)) (sq_nonneg _)).trans_lt hsmall
    exact (modulatedRadialEnvelope_positive_le hd ε hp hs e he ha hb hsmall'
      hbsmall).trans (le_add_of_nonneg_right
        (mul_nonneg (negativeRadialEnvelopeConstant_nonneg ε t a b k) (Real.exp_pos _).le))
  · rw [indicator_of_notMem hs, mul_zero, zero_add]
    exact modulatedRadialEnvelope_negative_le hd ε hp (le_of_not_ge hs) ht e he
      ha hb hk hsmall hbsmall

theorem integral_modulatedRadialEnvelope_le (hd : 4 ≤ d) (ε : ℝ≥0) {t : ℝ}
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (ht : 0 ≤ t) (e : Point d) (he : ‖e‖ = 1)
    {a b k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 < k)
    (hsmall : 1600 * (2 * (a + 2 * k)) * (ε : ℝ) ^ 2 < 1 / 2)
    (hbsmall : 2 * b < 1 / 2) :
    (∫ s : ℝ, modulatedRadialEnvelope ε t e a b s) ≤
      2 * sphereJointMomentBound ε a b +
        negativeRadialEnvelopeConstant ε t a b k * Real.sqrt (Real.pi / (k / 2)) :=
  (integral_mono (integrable_modulatedRadialEnvelope hd ε hp ht e he ha hb hk hsmall hbsmall)
    (integrable_radialEnvelopeMajorant ε t a b hk)
    (modulatedRadialEnvelope_le_majorant hd ε hp ht e he ha hb hk hsmall hbsmall)).trans_eq
      (integral_radialEnvelopeMajorant ε t a b hk)

theorem gaussian_negativeTail_le {k R : ℝ} (hk : 0 < k) (hR : 0 ≤ R) :
    (∫ s in Iic (-R), Real.exp (-(k / 2) * s ^ 2)) ≤
      Real.exp (-(k / 4) * R ^ 2) * Real.sqrt (Real.pi / (k / 4)) := by
  have hi := integrable_exp_neg_mul_sq (by positivity : 0 < k / 2)
  have hj := integrable_exp_neg_mul_sq (by positivity : 0 < k / 4)
  have h : (∫ s in Iic (-R), Real.exp (-(k / 2) * s ^ 2)) ≤
      ∫ s in Iic (-R),
        Real.exp (-(k / 4) * R ^ 2) * Real.exp (-(k / 4) * s ^ 2) :=
    integral_mono_ae hi.integrableOn
    ((hj.const_mul (Real.exp (-(k / 4) * R ^ 2))).integrableOn) (by
      filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
      change s ≤ -R at hs
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hs2 : R ^ 2 ≤ s ^ 2 := by
        have hm : 0 ≤ (-s - R) * (-s + R) := mul_nonneg
          (by linarith only [hs]) (by linarith only [hs, hR])
        nlinarith only [hm]
      have hm := mul_le_mul_of_nonneg_left hs2 (by positivity : 0 ≤ k / 4)
      nlinarith only [hm])
  rw [integral_const_mul] at h
  have hfull : (∫ s in Iic (-R), Real.exp (-(k / 4) * s ^ 2)) ≤
      ∫ s : ℝ, Real.exp (-(k / 4) * s ^ 2) :=
    setIntegral_le_integral hj (Filter.Eventually.of_forall fun s =>
      (Real.exp_pos (-(k / 4) * s ^ 2)).le)
  rw [integral_gaussian] at hfull
  exact h.trans (mul_le_mul_of_nonneg_left hfull (Real.exp_pos _).le)

theorem modulatedRadialEnvelope_negativeTail_le (hd : 4 ≤ d) (ε : ℝ≥0) {t : ℝ}
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (ht : 0 ≤ t) (e : Point d) (he : ‖e‖ = 1)
    {a b k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 < k)
    (hsmall : 1600 * (2 * (a + 2 * k)) * (ε : ℝ) ^ 2 < 1 / 2)
    (hbsmall : 2 * b < 1 / 2) {R : ℝ} (hR : 0 ≤ R) :
    (∫ s in Iic (-R), modulatedRadialEnvelope ε t e a b s) ≤
      negativeRadialEnvelopeConstant ε t a b k *
        (Real.exp (-(k / 4) * R ^ 2) * Real.sqrt (Real.pi / (k / 4))) := by
  have hi := integrable_modulatedRadialEnvelope hd ε hp ht e he ha hb hk hsmall hbsmall
  have hg := (integrable_exp_neg_mul_sq (by positivity : 0 < k / 2)).const_mul
    (negativeRadialEnvelopeConstant ε t a b k)
  have h : (∫ s in Iic (-R), modulatedRadialEnvelope ε t e a b s) ≤
      ∫ s in Iic (-R), negativeRadialEnvelopeConstant ε t a b k *
        Real.exp (-(k / 2) * s ^ 2) :=
    integral_mono_ae hi.integrableOn hg.integrableOn (by
      filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
      change s ≤ -R at hs
      exact modulatedRadialEnvelope_negative_le hd ε hp
        (hs.trans (neg_nonpos.mpr hR)) ht e he ha hb hk hsmall hbsmall)
  rw [integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (gaussian_negativeTail_le hk hR)
    (negativeRadialEnvelopeConstant_nonneg ε t a b k))

theorem modulatedRadialEnvelope_positiveTail_le (hd : 4 ≤ d) (ε : ℝ≥0) {t : ℝ}
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (ht : 0 ≤ t) (e : Point d) (he : ‖e‖ = 1)
    {a b k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 < k)
    (hsmall : 1600 * (2 * (a + 2 * k)) * (ε : ℝ) ^ 2 < 1 / 2)
    (hbsmall : 2 * b < 1 / 2) {R : ℝ} (hR : 0 ≤ R) :
    (∫ s in Ioi R, modulatedRadialEnvelope ε t e a b s) ≤
      2 * sphereJointMomentBound ε a b * Real.exp (-R / 2) := by
  have hi := integrable_modulatedRadialEnvelope hd ε hp ht e he ha hb hk hsmall hbsmall
  have hg : IntegrableOn (fun s : ℝ => Real.exp (-s / 2)) (Ioi R) := by
    apply (integrableOn_exp_mul_Ioi (by norm_num : (-1 / 2 : ℝ) < 0) R).congr
    exact Filter.Eventually.of_forall fun s => by
      change Real.exp ((-1 / 2) * s) = Real.exp (-s / 2)
      congr 1
      ring
  have hsmall' : 1600 * (2 * a) * (ε : ℝ) ^ 2 < 1 / 2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith only [hk] : 2 * a ≤ 2 * (a + 2 * k))
      (by norm_num : (0 : ℝ) ≤ 1600)) (sq_nonneg _)).trans_lt hsmall
  have h : (∫ s in Ioi R, modulatedRadialEnvelope ε t e a b s) ≤
      ∫ s in Ioi R, sphereJointMomentBound ε a b * Real.exp (-s / 2) :=
    integral_mono_ae hi.integrableOn (hg.const_mul _) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact modulatedRadialEnvelope_positive_le hd ε hp (hR.trans hs.le)
        e he ha hb hsmall' hbsmall)
  have heq : (fun s : ℝ => Real.exp (-s / 2)) =
      fun s => Real.exp ((-1 / 2) * s) := by
    funext s
    congr 1
    ring
  rw [integral_const_mul, heq,
    integral_exp_mul_Ioi (by norm_num : (-1 / 2 : ℝ) < 0)] at h
  exact h.trans_eq (by
    rw [show (-1 / 2 : ℝ) * R = -R / 2 by ring]
    ring)

end HighDimensionalNeumannPolya
