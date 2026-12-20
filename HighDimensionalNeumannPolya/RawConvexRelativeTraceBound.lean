module

public import HighDimensionalNeumannPolya.RawConvexDerivativeTaylor
public import HighDimensionalNeumannPolya.RawConvexCyclicVariationTrace
public import HighDimensionalNeumannPolya.RelativeVariationTrace

/-!
All four terms of the actual raw relative smooth trace derivative.
The dimension requirement is independent of the radial cutoff.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def rawRelativeDerivativeConstant (a : ℝ) (ha : 0 < a)
    (R : ℝ) (τ : ℝ≥0) (p q : ℝ≥0) (f : ℝ → ℂ) : ℝ :=
  rawVariationDefectConstant a ha R * rawConvexSmoothDefectConstant a ha R (deriv f) +
    rawVariationFullTraceConstant a ha R p f +
    fixedProductMarkGain 0 .highX (2 * (R - 1)) *
      (rawConvexSmoothDefectConstant a ha R (deriv f) * rawDerivativeCommutatorConstant a ha) +
    rawDerivativeTaylorConstant a ha R τ q (deriv f)

theorem cutoffExponential_rawRelativeDerivative (a : ℝ) (ha : 0 < a)
    (τ : ℝ≥0) (p q : ℝ≥0) (f : ℝ → ℂ) :
    CutoffExponentialBound (fullWeightExponent 0 / 32)
      (fun R => rawRelativeDerivativeConstant a ha R τ p q f) := by
  have hr₁ : fullWeightExponent 0 / 32 ≤ fullWeightExponent 0 / 8 := by
    linarith only [fullWeightExponent_pos 0]
  have hr₂ : fullWeightExponent 0 / 32 ≤ fullWeightExponent 0 / 16 := by
    linarith only [fullWeightExponent_pos 0]
  exact (((cutoffExponential_rawSmoothVariation a ha (deriv f)).add
    (cutoffExponential_rawVariationFullTrace a ha p f)).add
    ((cutoffExponential_rawDerivativeLeak a ha (deriv f)).mono hr₁)).add
    ((cutoffExponential_rawDerivativeTaylor a ha τ q (deriv f)).mono hr₂)

variable {d : ℕ}

set_option maxHeartbeats 1200000 in
theorem rawRelative_smooth_trace_derivative_bound {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0) (hf'' : deriv (deriv f) 0 = 0)
    (p : ℝ≥0) (hp : ∀ x, ‖deriv f x‖ ≤ p)
    (q : ℝ≥0) (hq : ∀ x, ‖deriv (deriv f) x‖ ≤ q)
    (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R s : ℝ}
    (ha : 0 < a) (hR : 1 ≤ R) (haR : a ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    let A := rawConvexDampedNumerator Ω ha R τ hτ
    let V := rawConvexNumeratorVariation Ω ha R τ hτ s
    let D := operatorTrace (cfc (fun z : ℂ => deriv f z.re) (A s) * V) -
      (domainVolume (Ω : Set (Point d)) : ℂ) *
        ∫ ξ : Point d, (rawConvexClassicalDerivative a R s ξ : ℂ) *
          deriv f (rawConvexClassicalValue a R s ξ)
    HasDerivAt (fun x => operatorTrace (cfc (fun z : ℂ => f z.re) (A x)) -
      (domainVolume (Ω : Set (Point d)) : ℂ) *
        ∫ ξ : Point d, f (rawConvexClassicalValue a R x ξ)) D s ∧
      ‖D‖ ≤ rawRelativeDerivativeConstant a ha R τ p q f * relativeHeatMass Ω hfinite := by
  have hR0 : 0 ≤ R := by linarith
  have hfd := (contDiff_infty_iff_deriv.mp hf).2
  have h₁ := rawConvexSmoothVariation_product_trace_control hfd hcomp.deriv hf' Ω hfinite hpos hd
    ha hR0 hs hs1 τ hτ
  have h₂ := rawNumeratorVariation_full_trace_bound hf hcomp hf' p hp Ω hfinite hpos hd
    ha hR0 hs hs1 τ hτ
  have h₃ := rawConvexDerivativeLeak_trace_control hfd hcomp.deriv hf' Ω hfinite hpos hd
    ha hR0 hs hs1 τ hτ
  have h₄ := rawDampedNumerator_derivative_taylor_bound hfd hcomp.deriv hf' hf'' q hq Ω
    hfinite hpos hd ha hR haR hs hs1 τ hτ
  have hM := (supported_symbol_corner_trace Ω hfinite (rawConvexDerivativeSymbol ha R s)
    (frozenFrequencyRadius 0 ((d : ℝ) / 2) 0) (rawConvexDerivativeSymbol_supported ha R s)).1
  have hbound := relativeVariation_trace_bound (positionProjection_idempotent Ω)
    hM h₁.1 h₁.2 h₂.1 h₂.2 h₃.1 h₃.2 h₄.2
  dsimp only
  refine ⟨hasDerivAt_rawConvexRelative_smooth_trace hf hcomp hf₀ hf' Ω hfinite hpos hd
    ha hR0 τ hτ s, ?_⟩
  exact hbound.2.trans_eq (by dsimp only [rawRelativeDerivativeConstant]; ring)

end HighDimensionalNeumannPolya
