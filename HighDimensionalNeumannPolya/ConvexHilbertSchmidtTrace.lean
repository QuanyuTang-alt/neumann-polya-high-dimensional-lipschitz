module

public import HighDimensionalNeumannPolya.SmoothHilbertSchmidtTrace
public import HighDimensionalNeumannPolya.ConvexVariationComparison
public import HighDimensionalNeumannPolya.ConvexSmoothComparison

/-!
The actual cutoff numerator and its actual derivative are globally
Hilbert--Schmidt in every fixed dimension covered by the heat estimates.
Their smooth trace and literal scalar first variation are therefore
well-defined without a global trace-class assumption on the generator.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem convexReferenceSymbol_supported (ε : ℝ≥0) {a δ t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (ξ : Point d)
    (hξ : (frozenFrequencyRadius ε ((d : ℝ) / 2) t : ℝ) < ‖ξ‖) :
    (convexReferenceSymbol ε a ha δ t l R s hδ hδt hl hR hs hs1 r hr).symbol ξ = 0 := by
  have hu := convexRetainedSymbol_supported ε ha hδ hδt hl hR hs hs1 r hr
    ⟨fixedLowXRootPowers, 1, 0⟩ (by norm_num) ξ hξ
  have hv := convexRetainedSymbol_supported ε ha hδ hδt hl hR hs hs1 r hr
    ⟨fixedLowXXRootPowers, 1, 0⟩ (by norm_num) ξ hξ
  simp only [convexReferenceSymbol, boundedSymbolSub, boundedSymbolAdd, boundedSymbolMul,
    hu, hv, zero_mul, zero_add, sub_self]

theorem supportedSymbol_position_isHilbertSchmidt (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (m : BoundedSymbol (Point d))
    (R : ℝ≥0) (hs : ∀ ξ, (R : ℝ) < ‖ξ‖ → m.symbol ξ = 0) :
    IsHilbertSchmidt (m.operator volume * positionProjection Ω) :=
  positionLocalizedMultiplier_isHilbertSchmidt Ω hfinite m
    (boundedSymbol_norm_sq_integrable_of_support m R (fun ξ hξ =>
      hs ξ (by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hξ)))

theorem convexDampedNumerator_isHilbertSchmidt (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    IsHilbertSchmidt (convexDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ s) := by
  have hD := convexDampedNumerator_defect_control Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hR hs hs1 hp r hr τ hτ
  have hM := supportedSymbol_position_isHilbertSchmidt Ω hfinite
    (convexReferenceSymbol ε a ha δ t l R s hδ hδt hl hR hs hs1 r hr)
    (frozenFrequencyRadius ε ((d : ℝ) / 2) t)
    (convexReferenceSymbol_supported ε ha hδ hδt hl hR hs hs1 r hr)
  rw [convexReferenceSymbol_operator ε ha hδ hδt hl hR hs hs1 r hr] at hM
  simpa only [sub_add_cancel] using hD.1.add hM

theorem convexNumeratorVariation_isHilbertSchmidt (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 1 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    let hR0 : 0 ≤ R := (by linarith)
    IsHilbertSchmidt (convexNumeratorVariation Ω ε a ha δ t l R hδ hδt hl hR0 r hr τ hτ s) := by
  have hR0 : 0 ≤ R := by linarith
  have hD := convexNumeratorVariation_defect_control Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hR hs hs1 hp r hr τ hτ
  have hM := supportedSymbol_position_isHilbertSchmidt Ω hfinite
    (convexDerivativeSymbol ε a ha δ t l R s hδ hδt hl hR0 hs hs1 r hr)
    (frozenFrequencyRadius ε ((d : ℝ) / 2) t)
    (convexDerivativeSymbol_supported ε ha hδ hδt hl hR0 hs hs1 r hr)
  dsimp only at hD ⊢
  simpa only [sub_add_cancel] using hD.1.add hM

theorem convexDampedNumerator_smooth_traceClass {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0)
    (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 1 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    let hR0 : 0 ≤ R := (by linarith)
    let A := convexDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR0 r hr τ hτ s
    let A' := convexNumeratorVariation Ω ε a ha δ t l R hδ hδt hl hR0 r hr τ hτ s
    IsTraceClass (cfc (fun z : ℂ => f z.re) A) ∧
      IsTraceClass (cfc (fun z : ℂ => deriv f z.re) A * A') := by
  have hR0 : 0 ≤ R := by linarith
  have hA := convexDampedNumerator_selfAdjoint Ω ε ha hδ hδt hl hR0 r hr τ hτ s
  have hHS := convexDampedNumerator_isHilbertSchmidt Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hR0 hs hs1 hp r hr τ hτ
  have hHS' := convexNumeratorVariation_isHilbertSchmidt Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hR hs hs1 hp r hr τ hτ
  dsimp only
  exact ⟨smoothHilbertSchmidt_cfc_isTraceClass hf hcomp hf₀ hf' hA hHS,
    smoothHilbertSchmidt_derivativeProduct_isTraceClass hf hcomp hf' hA hHS hHS'⟩

end HighDimensionalNeumannPolya
