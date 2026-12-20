module

public import HighDimensionalNeumannPolya.LowXReferenceSymbol
public import HighDimensionalNeumannPolya.BoundedSymbolTests
public import HighDimensionalNeumannPolya.SmoothRelativeCornerTrace
public import HighDimensionalNeumannPolya.SmoothTestBound

/-!
Trace finiteness, the actual classical integral and cyclic Taylor error
for the retained damped numerator. Every operator-ideal hypothesis is
derived from the domain and the literal source parameters.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem fixedProductLowXSymbol_supported (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (z : FixedProductPowers) :
    ∀ ξ, (frozenFrequencyRadius ε ((d : ℝ) / 2) t : ℝ) < ‖ξ‖ →
      (fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr z).symbol ξ = 0 := by
  intro ξ hξ
  have hs := (physicalFixedProduct_supported ε ha t l r z.m z.n z.j).lowXCutoff R
  change (physicalLowXCutoff ε t R (physicalFixedProduct ε a t l r z.m z.n z.j)
    (physicalMomentum ξ) : ℂ) = 0
  rw [hs _ (by
    rw [physicalXSymbol_physicalMomentum]
    exact frozenXSymbol_neg_outside ε ((d : ℝ) / 2) t ξ hξ), Complex.ofReal_zero]

theorem fixedLowXReferenceSymbol_supported (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    ∀ ξ, (frozenFrequencyRadius ε ((d : ℝ) / 2) t : ℝ) < ‖ξ‖ →
      (fixedLowXReferenceSymbol ε a ha δ t l R hδ hδt hl hR r hr).symbol ξ = 0 := by
  intro ξ hξ
  have hs := fixedProductLowXSymbol_supported ε ha hδ hδt hl hR r hr
  simp only [fixedLowXReferenceSymbol, boundedSymbolSub, boundedSymbolAdd, boundedSymbolMul,
    hs fixedLowXRootPowers ξ hξ, hs fixedLowXXRootPowers ξ hξ,
    hs fixedLowXSquarePowers ξ hξ, zero_mul, add_zero, sub_zero]

theorem fixedLowXReference_mul_projection_isHilbertSchmidt (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    IsHilbertSchmidt (fixedLowXReference ε a ha δ t l R hδ hδt hl hR r hr *
      positionProjection Ω) := by
  rw [← fixedLowXReferenceSymbol_operator ε ha hδ hδt hl hR r hr]
  apply positionLocalizedMultiplier_isHilbertSchmidt Ω hfinite
  apply boundedSymbol_norm_sq_integrable_of_support _
    (frozenFrequencyRadius ε ((d : ℝ) / 2) t)
  intro ξ hξ
  exact fixedLowXReferenceSymbol_supported ε ha hδ hδt hl hR r hr ξ
    (by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hξ)

theorem fixedLowXReference_classical_trace {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf₀ : f 0 = 0)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞))
    (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    IsTraceClass (positionProjection Ω *
      cfc (fun z : ℂ => f z.re) (fixedLowXReference ε a ha δ t l R hδ hδt hl hR r hr) *
        positionProjection Ω) ∧
      operatorTrace (positionProjection Ω *
        cfc (fun z : ℂ => f z.re) (fixedLowXReference ε a ha δ t l R hδ hδt hl hR r hr) *
          positionProjection Ω) =
        (domainVolume (Ω : Set (Point d)) : ℂ) *
          ∫ ξ, f (fixedLowXClassicalValue ε a t l R r ξ) := by
  obtain ⟨b, hb⟩ := smoothTest_bounded hf hcomp
  rw [← fixedLowXReferenceSymbol_operator ε ha hδ hδt hl hR r hr]
  have h := boundedSymbolRealTest_position_trace Ω hfinite
    (fixedLowXReferenceSymbol ε a ha δ t l R hδ hδt hl hR r hr) f hf.continuous hf₀ b hb
    (frozenFrequencyRadius ε ((d : ℝ) / 2) t)
    (fixedLowXReferenceSymbol_supported ε ha hδ hδt hl hR r hr)
  simpa only [fixedLowXReferenceSymbol_value ε ha hδ hδt hl hR r hr, Complex.ofReal_re] using h

set_option maxHeartbeats 800000 in
theorem fixedLowXDampedNumerator_cyclic_taylor {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0)
    (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    let P := positionProjection Ω
    let A := fixedLowXDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ
    let b := fixedLowXReference ε a ha δ t l R hδ hδt hl hR r hr
    IsTraceClass (relativeCyclicLinearTerm P A b f) ∧
      IsTraceClass (cfc (fun z : ℂ => f z.re) A) ∧
      ‖(operatorTrace (cfc (fun z : ℂ => f z.re) A) -
        (domainVolume (Ω : Set (Point d)) : ℂ) * ∫ ξ, f (fixedLowXClassicalValue ε a t l R r ξ)) -
          operatorTrace (relativeCyclicLinearTerm P A b f)‖ ≤
        43 * smoothTraceFourierConstant f *
          ((2 * fixedLowXNumeratorDefectConstant ε a ha δ T R +
            fixedLowXReferenceCommutatorConstant ε a ha δ T R) *
              Real.sqrt (relativeHeatMass Ω hfinite)) ^ 2 := by
  dsimp only
  have hdef := fixedLowXDampedNumerator_twoDefect_control Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hR hp r hr τ hτ
  have hA := fixedLowXDampedNumerator_selfAdjoint Ω ε ha hδ hδt hl hR r hr τ hτ
  have hb := fixedLowXReference_selfAdjoint ε ha hδ hδt hl hR r hr
  have hbP := fixedLowXReference_mul_projection_isHilbertSchmidt Ω hfinite ε ha hδ hδt hl hR r hr
  have hcorn := localizedGenerator_corner_control (positionProjection_selfAdjoint Ω)
    (positionProjection_idempotent Ω) (norm_positionProjection_le Ω) hA hb hbP hdef.1 hdef.2.1
  have hfa := smoothCfc_hilbertSchmidt_isTraceClass hf hcomp hf₀ hf' hA hcorn.1
  have hclassic := fixedLowXReference_classical_trace hf hcomp hf₀ Ω hfinite ε ha hδ hδt hl hR r hr
  have h := smoothRelativeCorner_twoDefect_trace_bound hf hcomp hf₀ hf'
    (positionProjection_selfAdjoint Ω) (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) hA hb hbP hdef.1 hdef.2.1
  rw [operatorTrace_sub_traceClass hfa hclassic.1, hclassic.2] at h
  refine ⟨h.1, hfa, h.2.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _))
      hdef.2.2 2) (mul_nonneg (by norm_num) (smoothTraceFourierConstant_nonneg f))

end HighDimensionalNeumannPolya
