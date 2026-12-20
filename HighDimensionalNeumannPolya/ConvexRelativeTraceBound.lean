module

public import HighDimensionalNeumannPolya.RelativeVariationTrace
public import HighDimensionalNeumannPolya.ConvexClassicalTraceDerivative

/-!
The literal derivative of the actual relative smooth trace is bounded
on the relative heat scale, with exponential decay in the radial cutoff.
The damping parameter is fixed during this step.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def convexRelativeDerivativeConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T R : ℝ) (τ : ℝ≥0) (p q : ℝ≥0) (f : ℝ → ℂ) : ℝ :=
  convexVariationDefectConstant ε a ha δ T R *
    convexSmoothDefectConstant ε a ha δ T R (deriv f) +
    convexVariationFullTraceConstant ε a ha δ T R p f +
    fixedProductMarkGain ε .highX (2 * (R - 1)) *
      (convexSmoothDefectConstant ε a ha δ T R (deriv f) *
        convexDerivativeCommutatorConstant ε a ha δ T) +
    convexDerivativeTaylorConstant ε a ha δ T R τ q (deriv f)

theorem cutoffExponential_convexRelativeDerivative (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (τ : ℝ≥0) (p q : ℝ≥0) (f : ℝ → ℂ) :
    CutoffExponentialBound (fullWeightExponent ε / 32)
      (fun R => convexRelativeDerivativeConstant ε a ha δ T R τ p q f) := by
  have hrate : fullWeightExponent ε / 32 ≤ fullWeightExponent ε / 16 := by
    linarith only [fullWeightExponent_pos ε]
  exact ((cutoffExponential_convexSmoothVariation ε a ha δ T (deriv f)).add
    (cutoffExponential_convexVariationFullTrace ε a ha δ T p f) |>.add
    ((cutoffExponential_convexDerivativeLeak ε a ha δ T (deriv f)).mono hrate)).add
      ((cutoffExponential_convexDerivativeTaylor ε a ha δ T τ q (deriv f)).mono hrate)

variable {d : ℕ}

set_option maxHeartbeats 1200000 in
theorem convexRelative_smooth_trace_derivative_bound {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0) (hf'' : deriv (deriv f) 0 = 0)
    (p : ℝ≥0) (hp' : ∀ x, ‖deriv f x‖ ≤ p)
    (q : ℝ≥0) (hq : ∀ x, ‖deriv (deriv f) x‖ ≤ q)
    (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 1 ≤ R) (haR : a ≤ R)
    (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    let hR0 : 0 ≤ R := (by linarith)
    let A := convexDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR0 r hr τ hτ
    let V := convexNumeratorVariation Ω ε a ha δ t l R hδ hδt hl hR0 r hr τ hτ s
    let D := operatorTrace (cfc (fun z : ℂ => deriv f z.re) (A s) * V) -
      (domainVolume (Ω : Set (Point d)) : ℂ) *
        ∫ ξ, (convexClassicalDerivative ε a t l R s r ξ : ℂ) *
          deriv f (convexClassicalValue ε a t l R s r ξ)
    HasDerivAt (fun x => operatorTrace (cfc (fun z : ℂ => f z.re) (A x)) -
      (domainVolume (Ω : Set (Point d)) : ℂ) *
        ∫ ξ, f (convexClassicalValue ε a t l R x r ξ)) D s ∧
      ‖D‖ ≤ convexRelativeDerivativeConstant ε a ha δ T R τ p q f * relativeHeatMass Ω hfinite := by
  have hR0 : 0 ≤ R := by linarith
  have hfd := (contDiff_infty_iff_deriv.mp hf).2
  have h₁ := convexSmoothVariation_product_trace_control hfd hcomp.deriv hf' Ω hfinite hpos hd ε
    ha hδ hδt htT hl hl2 hR hs hs1 hp r hr τ hτ
  have h₂ := convexNumeratorVariation_full_trace_bound hf hcomp hf' p hp' Ω hfinite hpos hd ε
    ha hδ hδt htT hl hl2 hR hs hs1 hp r hr τ hτ
  have h₃ := convexDerivativeLeak_trace_control hfd hcomp.deriv hf' Ω hfinite hpos hd ε
    ha hδ hδt htT hl hl2 hR hs hs1 hp r hr τ hτ
  have h₄ := convexDampedNumerator_derivative_taylor_bound hfd hcomp.deriv hf' hf'' q hq Ω
    hfinite hpos hd ε ha hδ hδt htT hl hl2 hR haR hs hs1 hp r hr τ hτ
  have hM := (supported_symbol_corner_trace Ω hfinite
    (convexDerivativeSymbol ε a ha δ t l R s hδ hδt hl hR0 hs hs1 r hr)
    (frozenFrequencyRadius ε ((d : ℝ) / 2) t)
    (convexDerivativeSymbol_supported ε ha hδ hδt hl hR0 hs hs1 r hr)).1
  have hbound := relativeVariation_trace_bound (positionProjection_idempotent Ω)
    hM h₁.1 h₁.2 h₂.1 h₂.2 h₃.1 h₃.2 h₄.2
  dsimp only
  refine ⟨hasDerivAt_convexRelative_smooth_trace hf hcomp hf₀ hf' Ω hfinite hpos hd ε
    ha hδ hδt htT hl hl2 hR hp r hr τ hτ s, ?_⟩
  exact hbound.2.trans_eq (by dsimp only [convexRelativeDerivativeConstant]; ring)

end HighDimensionalNeumannPolya
