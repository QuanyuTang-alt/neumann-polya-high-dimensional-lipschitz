module

public import HighDimensionalNeumannPolya.ConvexHilbertSchmidtTrace
public import HighDimensionalNeumannPolya.ConvexSplitTrace
public import HighDimensionalNeumannPolya.ProjectionDerivativeTrace

/-!
The actual smooth derivative of the convex free reference, including its
compact frequency support and its position commutator.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def convexReferenceDerivativeCommutatorConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T R : ℝ) (f : ℝ → ℂ) : ℝ :=
  smoothTraceFourierConstant f * fixedLowXReferenceCommutatorConstant ε a ha δ T (2 * R)

theorem cutoffPolynomial_convexReferenceDerivativeCommutator (ε : ℝ≥0)
    (a : ℝ) (ha : 0 < a) (δ T : ℝ) (f : ℝ → ℂ) :
    CutoffPolynomialBound (fun R =>
      convexReferenceDerivativeCommutatorConstant ε a ha δ T R f) :=
  (CutoffPolynomialBound.const _).mul (cutoffPolynomial_referenceCommutator ε a ha δ T).double

variable {d : ℕ}

theorem convexReferenceDerivative_symbol_data {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hf' : deriv f 0 = 0) (q : ℝ≥0)
    (hq : ∀ x, ‖deriv f x‖ ≤ q) (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞))
    (ε : ℝ≥0) {a δ t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    let b := convexReference ε a ha δ t l R hδ hδt hl hR r hr s
    let F := cfc (fun z : ℂ => deriv f z.re) b
    ∃ m : BoundedSymbol (Point d), F = m.operator volume ∧ m.bound = q ∧
      (∀ ξ, (frozenFrequencyRadius ε ((d : ℝ) / 2) t : ℝ) < ‖ξ‖ → m.symbol ξ = 0) ∧
      IsHilbertSchmidt (F * positionProjection Ω) := by
  let bs := convexReferenceSymbol ε a ha δ t l R s hδ hδt hl hR hs hs1 r hr
  let m := boundedSymbolRealTest bs (deriv f)
    (contDiff_infty_iff_deriv.mp hf).2.continuous.measurable q hq
  have hn : cfc (fun z : ℂ => deriv f z.re)
      (convexReference ε a ha δ t l R hδ hδt hl hR r hr s) = m.operator volume := by
    rw [← convexReferenceSymbol_operator ε ha hδ hδt hl hR hs hs1 r hr]
    exact boundedSymbolRealTest_cfc bs (deriv f) (contDiff_infty_iff_deriv.mp hf).2.continuous q hq
  have hsupport (ξ : Point d)
      (hξ : (frozenFrequencyRadius ε ((d : ℝ) / 2) t : ℝ) < ‖ξ‖) : m.symbol ξ = 0 := by
    have hbs := convexReferenceSymbol_supported ε ha hδ hδt hl hR hs hs1 r hr ξ hξ
    change deriv f (bs.symbol ξ).re = 0
    rw [hbs, Complex.zero_re, hf']
  dsimp only
  refine ⟨m, hn, rfl, hsupport, ?_⟩
  rw [hn]
  exact supportedSymbol_position_isHilbertSchmidt Ω hfinite m
    (frozenFrequencyRadius ε ((d : ℝ) / 2) t) hsupport

theorem convexReferenceDerivative_commutator_control {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf' : deriv f 0 = 0)
    (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    let P := positionProjection Ω
    let b := convexReference ε a ha δ t l R hδ hδt hl hR r hr s
    let F := cfc (fun z : ℂ => deriv f z.re) b
    IsHilbertSchmidt (F * P - P * F) ∧
      hilbertSchmidtNorm (F * P - P * F) ≤
        convexReferenceDerivativeCommutatorConstant ε a ha δ T R f *
          Real.sqrt (relativeHeatMass Ω hfinite) := by
  have hb := convexReference_commutator_control Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hR hs hs1 hp r hr
  have h := smoothCfc_intertwiner_control (contDiff_infty_iff_deriv.mp hf).2 hcomp.deriv hf'
    (convexReference_selfAdjoint ε ha hδ hδt hl hR r hr s)
    (convexReference_selfAdjoint ε ha hδ hδt hl hR r hr s) (positionProjection Ω) hb.1
  dsimp only
  refine ⟨h.1, ?_⟩
  have hn := h.2.trans (mul_le_mul_of_nonneg_left hb.2 (smoothTraceFourierConstant_nonneg f))
  exact hn.trans_eq (by
    dsimp only [convexReferenceDerivativeCommutatorConstant, smoothTraceFourierConstant]
    ring)

end HighDimensionalNeumannPolya
