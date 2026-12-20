module

public import HighDimensionalNeumannPolya.CompactRationalTraceLog
public import HighDimensionalNeumannPolya.OriginalSignedLogHolomorphy

/-!
Literal classical signed families and their active-parameter holomorphy.
The square of the inverse principal root is exactly the rational inverse
denominator; the parameter-independent numerator has fixed compact support.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

set_option maxHeartbeats 800000

def signedScalarAnalyticNumerator (ε : ℝ≥0) (a t : ℝ) (b : Point d → ℝ)
    (ξ : Point d) : ℂ :=
  ((b (physicalMomentum ξ) ^ 2 *
    physicalSignedScalarNumerator ε a t (physicalMomentum ξ) : ℝ) : ℂ)

def signedScalarAnalyticFamily (ε : ℝ≥0) (a t : ℝ) (b : Point d → ℝ)
    (q : ℂ × Point d → ℂ) (z : ℂ) (ξ : Point d) : ℂ :=
  signedScalarAnalyticNumerator ε a t b ξ / q (z, ξ)

def ordinarySignedScalarAnalyticFamily (ε : ℝ≥0) (a t l : ℝ) (r : Point d)
    (j : Fin d) (σ : ℝ) (b : Point d → ℝ) (z : ℂ) (ξ : Point d) : ℂ :=
  signedScalarAnalyticFamily ε a t b
    (fun p => ordinaryFrozenDenominatorPolynomial ε t l r p.2 j σ p.1) z ξ

def centralSignedScalarAnalyticFamily (ε : ℝ≥0) (a t : ℝ) (r : Point d)
    (b : Point d → ℝ) (z : ℂ) (ξ : Point d) : ℂ :=
  signedScalarAnalyticFamily ε a t b
    (fun p => centralFrozenDenominatorPolynomial ε t r p.2 p.1) z ξ

theorem continuous_signedScalarAnalyticNumerator (ε : ℝ≥0) {a : ℝ}
    (ha : 0 < a) (t : ℝ) {b : Point d → ℝ} (hb : Continuous b) :
    Continuous (signedScalarAnalyticNumerator ε a t b) := by
  have hm : Continuous (physicalMomentum (d := d)) := by
    unfold physicalMomentum
    fun_prop
  exact Complex.continuous_ofReal.comp
    (((hb.comp hm).pow 2).mul
      ((contDiff_physicalSignedScalarNumerator ε ha t).continuous.comp hm))

theorem signedScalarAnalyticNumerator_compact_support (ε : ℝ≥0) (a t : ℝ)
    {b : Point d → ℝ}
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0) :
    ∀ ξ ∉ originalAnalyticFrequencySet ε t, signedScalarAnalyticNumerator ε a t b ξ = 0 := by
  intro ξ hξ
  have hx : frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 := by
    apply (frozenXSymbol_neg_outside ε ((d : ℝ) / 2) t ξ _).le
    simpa only [originalAnalyticFrequencySet, Metric.mem_closedBall, dist_zero_right,
      not_le] using hξ
  have hb : b (physicalMomentum ξ) = 0 :=
    hsource _ (by rwa [physicalXSymbol_physicalMomentum])
  simp only [signedScalarAnalyticNumerator, hb, zero_pow (by decide : 2 ≠ 0),
    zero_mul, Complex.ofReal_zero]

theorem signedScalarAnalyticFamily_traceLog_differentiable (ε : ℝ≥0)
    {a Λ : ℝ} (ha : 0 < a) (hΛ : 0 < Λ) (t : ℝ) {b : Point d → ℝ}
    (hb : Continuous b)
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0)
    {q q' : ℂ × Point d → ℂ} (hq : Continuous q) (hq' : Continuous q')
    (hdiff : ∀ w ξ, HasDerivAt (fun v => q (v, ξ)) (q' (w, ξ)) w)
    {z : ℂ} (hqz : ∀ ξ, q (z, ξ) ≠ 0)
    (hno : ∀ ξ, NoPositiveRealValue (signedScalarAnalyticFamily ε a t b q z ξ)) :
    DifferentiableAt ℂ (fun w : ℂ =>
      ∫ ξ, Complex.log (1 - (Λ⁻¹ : ℂ) * signedScalarAnalyticFamily ε a t b q w ξ)) z := by
  have hK : IsCompact (originalAnalyticFrequencySet (d := d) ε t) :=
    isCompact_closedBall _ _
  have h := compactRational_hasDerivAt_traceLog
    (N := fun ξ => (Λ⁻¹ : ℂ) * signedScalarAnalyticNumerator ε a t b ξ)
    (continuous_const.mul (continuous_signedScalarAnalyticNumerator ε ha t hb))
    hq hq' hK (fun ξ hξ => by
      rw [signedScalarAnalyticNumerator_compact_support ε a t hsource ξ hξ, mul_zero])
    hdiff (fun ξ _ => hqz ξ) (fun ξ _ => by
      have hh := one_sub_scalar_mem_slitPlane (hno ξ) (inv_pos.mpr hΛ).le
      simpa only [signedScalarAnalyticFamily, div_eq_mul_inv, mul_assoc,
        Complex.ofReal_inv] using hh)
  convert h.differentiableAt using 1
  funext w
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ξ => by
    simp only [signedScalarAnalyticFamily, div_eq_mul_inv, mul_assoc]

theorem ordinarySignedScalarAnalyticFamily_upper_eq (ε : ℝ≥0) (a t l u σ : ℝ)
    (r : Point d) (j : Fin d) (b : Point d → ℝ) (ξ : Point d) :
    ordinarySignedScalarAnalyticFamily ε a t l r j σ b (Complex.I * u) ξ =
      physicalSignedNu b (physicalOrdinaryInverseRoot ε t l u σ r j) ε a t
        (physicalMomentum ξ) := by
  unfold physicalOrdinaryInverseRoot
  rw [physicalSignedNu_inverseRoot_eq]
  rw [physicalOrdinaryDenominator_literal]
  rfl

theorem centralSignedScalarAnalyticFamily_upper_eq (ε : ℝ≥0) (a t s u : ℝ)
    (r : Point d) (b : Point d → ℝ) (ξ : Point d) :
    centralSignedScalarAnalyticFamily ε a t r b ((s : ℂ) + Complex.I * u) ξ =
      physicalSignedNu b (physicalCentralInverseRoot ε t r ((s : ℂ) + Complex.I * u))
        ε a t (physicalMomentum ξ) := by
  unfold physicalCentralInverseRoot
  rw [physicalSignedNu_inverseRoot_eq]
  rw [physicalCentralDenominator_literal]
  rfl

def ordinaryDenominatorPolynomialDerivative (Y v : ℝ) (z : ℂ) : ℂ :=
  2 * ((Y : ℂ) + 2 * (v : ℂ) * z + z ^ 2) * (2 * (v : ℂ) + 2 * z)

theorem hasDerivAt_ordinaryDenominatorPolynomial (Y v l m : ℝ) (z : ℂ) :
    HasDerivAt (ordinaryDenominatorPolynomial Y v l m)
      (ordinaryDenominatorPolynomialDerivative Y v z) z := by
  have hid : HasDerivAt (fun w : ℂ => w) 1 z := hasDerivAt_id z
  have h := (((hasDerivAt_const z (Y : ℂ)).add
    (hid.const_mul (2 * (v : ℂ)))).add (hid.pow 2)).pow 2
  have hh := h.add (hasDerivAt_const z ((l * m : ℝ) : ℂ))
  convert hh using 1
  · rfl
  · unfold ordinaryDenominatorPolynomialDerivative
    norm_num [Pi.add_apply, Pi.pow_apply]

theorem continuous_ordinaryFrozenDenominator_joint (ε : ℝ≥0) (t l : ℝ)
    (r : Point d) (j : Fin d) (σ : ℝ) :
    Continuous (fun p : ℂ × Point d =>
      ordinaryFrozenDenominatorPolynomial ε t l r p.2 j σ p.1) := by
  have hY : Continuous (fun p : ℂ × Point d => frozenDSymbol ε t r p.2) :=
    (frozenDSymbol_continuous ε t r).comp continuous_snd
  have hm : Continuous (fun p : ℂ × Point d => physicalMomentum p.2) := by
    unfold physicalMomentum
    fun_prop
  have hv : Continuous (fun p : ℂ × Point d => σ * (physicalMomentum p.2 j + r j)) := by
    fun_prop
  have hc := (contDiff_physicalCentralCutoff ((d : ℝ) / 2)).continuous.comp hm
  unfold ordinaryFrozenDenominatorPolynomial ordinaryDenominatorPolynomial
  fun_prop

theorem continuous_ordinaryFrozenDenominatorDerivative_joint (ε : ℝ≥0) (t : ℝ)
    (r : Point d) (j : Fin d) (σ : ℝ) :
    Continuous (fun p : ℂ × Point d => ordinaryDenominatorPolynomialDerivative
      (frozenDSymbol ε t r p.2) (σ * (physicalMomentum p.2 j + r j)) p.1) := by
  have hY : Continuous (fun p : ℂ × Point d => frozenDSymbol ε t r p.2) :=
    (frozenDSymbol_continuous ε t r).comp continuous_snd
  have hm : Continuous (fun p : ℂ × Point d => physicalMomentum p.2) := by
    unfold physicalMomentum
    fun_prop
  have hv : Continuous (fun p : ℂ × Point d => σ * (physicalMomentum p.2 j + r j)) := by
    fun_prop
  unfold ordinaryDenominatorPolynomialDerivative
  fun_prop

theorem continuous_centralFrozenDenominator_joint (ε : ℝ≥0) (t : ℝ) (r : Point d) :
    Continuous (fun p : ℂ × Point d =>
      centralFrozenDenominatorPolynomial ε t r p.2 p.1) := by
  have hY : Continuous (fun p : ℂ × Point d => frozenDSymbol ε t r p.2) :=
    (frozenDSymbol_continuous ε t r).comp continuous_snd
  have hm : Continuous (fun p : ℂ × Point d => physicalMomentum p.2) := by
    unfold physicalMomentum
    fun_prop
  have hc := (contDiff_physicalCentralCutoff ((d : ℝ) / 2)).continuous.comp hm
  unfold centralFrozenDenominatorPolynomial centralDenominatorPolynomial
  fun_prop

theorem ordinarySignedScalarAnalyticFamily_traceLog_differentiable (ε : ℝ≥0)
    {a δ t l u σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    {b : Point d → ℝ} (hb : Continuous b)
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0)
    (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j) :
    DifferentiableAt ℂ (fun z : ℂ => ∫ ξ,
      Complex.log (1 - (Λ⁻¹ : ℂ) *
        ordinarySignedScalarAnalyticFamily ε a t l r j σ b z ξ)) (Complex.I * u) := by
  apply signedScalarAnalyticFamily_traceLog_differentiable ε ha hΛ t hb hsource
    (continuous_ordinaryFrozenDenominator_joint ε t l r j σ)
    (continuous_ordinaryFrozenDenominatorDerivative_joint ε t r j σ)
    (by
      intro w ξ
      change HasDerivAt
        (ordinaryDenominatorPolynomial (frozenDSymbol ε t r ξ)
          (σ * (physicalMomentum ξ j + r j)) l
          (physicalCentralCutoff ((d : ℝ) / 2) (physicalMomentum ξ)))
        (ordinaryDenominatorPolynomialDerivative (frozenDSymbol ε t r ξ)
          (σ * (physicalMomentum ξ j + r j)) w) w
      exact hasDerivAt_ordinaryDenominatorPolynomial _ _ _ _ w)
  · intro ξ he
    have h := (ordinaryFrozenDenominator_upper_bounds ε hδ hδt hl hε hεδ
      r ξ hr j hσ hu huε).1
    have hY := hδt.trans (frozenDSymbol_ge ε t r ξ hr)
    rw [he, Complex.zero_re] at h
    nlinarith only [h, hY, hδ]
  · intro ξ
    change NoPositiveRealValue (ordinarySignedScalarAnalyticFamily ε a t l r j σ b
      (Complex.I * u) ξ)
    rw [ordinarySignedScalarAnalyticFamily_upper_eq]
    exact physicalOrdinarySignedNu_noPositiveRealValue ε hδ hδt hl hε hεδ r hr
      j hσ hu huε b hang _

theorem centralSignedScalarAnalyticFamily_traceLog_differentiable (ε : ℝ≥0)
    (hd : 0 < d) {a δ t s u Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hs : 0 ≤ s) (hΛ : 0 < Λ) (hu : 0 < u)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    {b : Point d → ℝ} (hb : Continuous b)
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0)
    (hang : ∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5) :
    DifferentiableAt ℂ (fun z : ℂ => ∫ ξ,
      Complex.log (1 - (Λ⁻¹ : ℂ) *
        centralSignedScalarAnalyticFamily ε a t r b z ξ)) ((s : ℂ) + Complex.I * u) := by
  have hm : Continuous (fun p : ℂ × Point d => physicalMomentum p.2) := by
    unfold physicalMomentum
    fun_prop
  apply signedScalarAnalyticFamily_traceLog_differentiable ε ha hΛ t hb hsource
    (continuous_centralFrozenDenominator_joint ε t r)
    (Complex.continuous_ofReal.comp
      ((contDiff_physicalCentralCutoff ((d : ℝ) / 2)).continuous.comp hm))
    (by
      intro w ξ
      change HasDerivAt
        (centralDenominatorPolynomial (frozenDSymbol ε t r ξ)
          (physicalCentralCutoff ((d : ℝ) / 2) (physicalMomentum ξ)))
        (physicalCentralCutoff ((d : ℝ) / 2) (physicalMomentum ξ) : ℂ) w
      exact hasDerivAt_centralDenominatorPolynomial _ _ w)
  · intro ξ he
    have h := centralFrozenDenominator_upper_re_lower ε t r ξ hs u
    have hY := hδt.trans (frozenDSymbol_ge ε t r ξ hr)
    rw [he, Complex.zero_re] at h
    nlinarith only [h, hY, hδ]
  · intro ξ
    change NoPositiveRealValue
      (centralSignedScalarAnalyticFamily ε a t r b ((s : ℂ) + Complex.I * u) ξ)
    rw [centralSignedScalarAnalyticFamily_upper_eq]
    exact physicalCentralSignedNu_noPositiveRealValue ε hd a t s hu r b hang _

end HighDimensionalNeumannPolya
