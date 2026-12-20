module

public import HighDimensionalNeumannPolya.OriginalSignedLogDifferenceHolomorphy
public import HighDimensionalNeumannPolya.ScalarRationalBoundaryIntegrability
public import HighDimensionalNeumannPolya.OrdinaryShiftedAnalyticFamily

/-!
Both literal logarithms and their difference are holomorphic throughout
the shifted ordinary upper strip, with the frozen translation unchanged.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem angularBoundedSymbol_frozen_source (ε : ℝ≥0) (t : ℝ)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0) :
    ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 →
      (angularBoundedSymbol b hb hv).symbol ξ = 0 := by
  intro ξ hξ
  change (b (physicalMomentum ξ) : ℂ) = 0
  rw [hsource _ (by rwa [physicalXSymbol_physicalMomentum]), Complex.ofReal_zero]

theorem angularBoundedSymbol_real (b : Point d → ℝ)
    (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1) :
    ∀ ξ, (starRingEnd ℂ) ((angularBoundedSymbol b hb hv).symbol ξ) =
      (angularBoundedSymbol b hb hv).symbol ξ := by
  intro ξ
  change (starRingEnd ℂ) (b (physicalMomentum ξ) : ℂ) = (b (physicalMomentum ξ) : ℂ)
  simp

theorem angularBoundedSymbol_ordinary_support (b : Point d → ℝ)
    (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1) (j : Fin d) (σ : ℝ)
    (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j) :
    ∀ ξ, (angularBoundedSymbol b hb hv).symbol ξ ≠ 0 →
      1 / 25 ≤ σ * physicalMomentum ξ j := by
  intro ξ hξ
  apply hang
  change (b (physicalMomentum ξ) : ℂ) ≠ 0 at hξ
  exact_mod_cast hξ

theorem angularBoundedSymbol_central_support (b : Point d → ℝ)
    (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hang : ∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5) :
    ∀ ξ, (angularBoundedSymbol b hb hv).symbol ξ ≠ 0 →
      ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5 := by
  intro ξ hξ
  apply hang
  change (b (physicalMomentum ξ) : ℂ) ≠ 0 at hξ
  exact_mod_cast hξ

theorem ordinarySignedScalarAnalyticFamily_shifted_traceLog_differentiable (ε : ℝ≥0)
    {a δ t l s u σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    {b : Point d → ℝ} (hb : Continuous b)
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0)
    (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j) :
    DifferentiableAt ℂ (fun z : ℂ => ∫ ξ,
      Complex.log (1 - (Λ⁻¹ : ℂ) *
        ordinarySignedScalarAnalyticFamily ε a t l r j σ b z ξ))
          ((s : ℂ) + Complex.I * u) := by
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
    have h := ordinaryFrozenDenominator_shifted_re_lower ε hδ hδt hl hε hεδ
      r ξ hr j hσ hs hu.le huε
    rw [he, Complex.zero_re] at h
    nlinarith only [h, hδ]
  · intro ξ
    change NoPositiveRealValue (signedScalarAnalyticNumerator ε a t b ξ /
      ordinaryFrozenDenominatorPolynomial ε t l r ξ j σ ((s : ℂ) + Complex.I * u))
    by_cases hzero : b (physicalMomentum ξ) = 0
    · simp only [signedScalarAnalyticNumerator, hzero, zero_pow (by decide : 2 ≠ 0),
        zero_mul, Complex.ofReal_zero, zero_div]
      intro v hv he
      have hz : v = 0 := by exact_mod_cast he.symm
      linarith only [hv, hz]
    · apply real_quotient_noPositiveRealValue
      exact (by positivity : 0 < 3 / 50 * δ * u).trans_le
        ((ordinaryFrozenDenominator_shifted_upper_bounds ε hδ hδt hl hε hεδ
          r ξ hr j hσ hs hu.le huε).2 (hang _ hzero))

theorem ordinarySignedAnalyticFamily_shifted_traceLog_differentiable
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l s u σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hl₂ : l ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hangular : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j) :
    DifferentiableAt ℂ (fun z =>
      operatorTrace (TraceOperator.spectralLog (ordinarySignedAnalyticFamily Ω hfinite ε ha
        (hδ.trans_le hδt) l r j σ b z) Λ).operator) ((s : ℂ) + Complex.I * u) := by
  apply (TraceOperator.trace (H := FreeL2 d)).differentiableAt.comp
  apply (TraceOperator.differentiableAt_spectralLog _ Λ ?_).comp
    ((s : ℂ) + Complex.I * u)
    (ordinarySignedAnalyticFamily_shifted_nuclear_analyticAt Ω hfinite ε ha hδ hδt hl
      hε hεδ r hr j hσ hs hu.le huε b).differentiableAt
  intro v hv
  apply scaled_resolvent_segment_isUnit _ _ hΛ hv.1
  intro L hL
  exact (ordinarySignedAnalyticFamily_shifted_resolvent Ω hfinite ε ha hδ hδt hl hl₂
    hL hε hεδ r hr j hσ hs hu huε b hb hbreal hangular).1

theorem ordinarySignedLogAnalyticDifference_shifted_differentiable
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l s u σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hl₂ : l ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0)
    (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j) :
    DifferentiableAt ℂ
      (ordinarySignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt)
        l r j σ b hb hv Λ) ((s : ℂ) + Complex.I * u) := by
  exact (ordinarySignedAnalyticFamily_shifted_traceLog_differentiable Ω hfinite ε ha hδ
    hδt hl hl₂ hΛ hε hεδ r hr j hσ hs hu huε (angularBoundedSymbol b hb hv)
      (angularBoundedSymbol_frozen_source ε t b hb hv hsource)
      (angularBoundedSymbol_real b hb hv)
      (angularBoundedSymbol_ordinary_support b hb hv j σ hang)).sub
    ((ordinarySignedScalarAnalyticFamily_shifted_traceLog_differentiable ε ha hδ hδt hl
      hΛ hε hεδ r hr j hσ hs hu huε hb.continuous hsource hang).const_mul
        (domainVolume (Ω : Set (Point d)) : ℂ))

end HighDimensionalNeumannPolya
