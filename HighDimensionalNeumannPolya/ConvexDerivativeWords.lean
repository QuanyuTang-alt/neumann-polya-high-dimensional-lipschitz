module

public import HighDimensionalNeumannPolya.ConvexFunctionalCommutator
public import HighDimensionalNeumannPolya.MarkedCyclicTaylor

/-!
Projection words with the actual convex marked derivative multiplier.
Every merge preserves the cutoff increment and its high gain.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

set_option maxHeartbeats 600000 in
theorem convexRetainedMarkedDerivativeWord_trace_bound {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf' : deriv f 0 = 0)
    (q : ℝ≥0) (hq : ∀ x, ‖deriv f x‖ ≤ q)
    (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (k : FixedProductMarkKind) {H : ℝ} (hH : 0 ≤ H) (z : ConvexRetainedPowers)
    (us : List FixedProductPowers) :
    let P := positionProjection Ω
    let b := convexReference ε a ha δ t l R hδ hδt hl hR r hr s
    let M := (convexMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr R s k H z).operator volume
    let F := cfc (fun w : ℂ => deriv f w.re) b
    let letter := convexLowXLetter ε a ha δ T t l R s hδ hδt hl hR hs hs1 r hr
    let C v := convexRetainedMarkedDerivativeConstant ε a ha δ T R k v q f
    IsTraceClass (P * (M * F) * projectionWord P (us.map letter)) ∧
      IsTraceClass (P * (M * F * projectionFreeProduct (us.map letter)) * P) ∧
      ‖operatorTrace (P * (M * F) * projectionWord P (us.map letter)) -
        operatorTrace (P * (M * F * projectionFreeProduct (us.map letter)) * P)‖ ≤
          fixedProductMarkGain ε k H *
            fixedLowXPrefixTraceBudget ε a ha δ T (2 * R) ConvexRetainedPowers.advance C z us *
              relativeHeatMass Ω hfinite := by
  dsimp only
  let P := positionProjection Ω
  let bs := convexReferenceSymbol ε a ha δ t l R s hδ hδt hl hR hs hs1 r hr
  let b := convexReference ε a ha δ t l R hδ hδt hl hR r hr s
  let F := cfc (fun w : ℂ => deriv f w.re) b
  let n := boundedSymbolRealTest bs (deriv f)
    (contDiff_infty_iff_deriv.mp hf).2.continuous.measurable q hq
  let m (v : ConvexRetainedPowers) :=
    convexMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr R s k H v
  let M (v : ConvexRetainedPowers) := (m v).operator volume * F
  let C v := convexRetainedMarkedDerivativeConstant ε a ha δ T R k v q f
  let letter := convexLowXLetter ε a ha δ T t l R s hδ hδt hl hR hs hs1 r hr
  let symbol (u : FixedProductPowers) :=
    convexRetainedSymbol ε a ha δ t l R s hδ hδt hl hR hs hs1 r hr ⟨u, 1, 0⟩ (by norm_num)
  have hn : F = n.operator volume := by
    dsimp only [F, b]
    rw [← convexReferenceSymbol_operator ε ha hδ hδt hl hR hs hs1 r hr]
    exact boundedSymbolRealTest_cfc bs (deriv f) (contDiff_infty_iff_deriv.mp hf).2.continuous q hq
  have hmerge (v : ConvexRetainedPowers) (u : FixedProductPowers) (_hu : u ∈ us) :
      M (v.advance u) = M v * (letter u).operator := by
    have hFu : F * (letter u).operator = (letter u).operator * F := by
      rw [hn]
      exact boundedSymbol_operator_mul_comm volume _ _
    dsimp only [letter, convexLowXLetter, symbolProjectionLetter] at hFu
    dsimp only [M, m, letter, convexLowXLetter, symbolProjectionLetter]
    rw [← convexMarkedRetainedSymbol_mul_letter ε ha hδ hδt hl hR hs hs1 r hr k H v u,
      mul_assoc, ← hFu, ← mul_assoc]
  have hmarked (v : ConvexRetainedPowers) : IsHilbertSchmidt (M v * P - P * M v) ∧
      hilbertSchmidtNorm (M v * P - P * M v) ≤ fixedProductMarkGain ε k H * C v *
        Real.sqrt (relativeHeatMass Ω hfinite) := by
    simpa only [M, mul_assoc] using
      convexReference_marked_derivative_commutator_control hf hcomp hf' q hq Ω hfinite hpos hd ε
        ha hδ hδt htT hl hl2 hR hs hs1 hp r hr k hH v
  have hc (u : FixedProductPowers) (_hu : u ∈ us) :
      ProjectionLetterControlled P (relativeHeatMass Ω hfinite) (letter u) :=
    convexLowXLetter_controlled Ω hfinite hpos hd ε ha hδ hδt htT hl hl2 hR hs hs1 hp r hr u
  let p := boundedSymbolMul (boundedSymbolMul (m z) n) (boundedSymbolProduct (us.map symbol))
  have he : p.operator volume = M z * projectionFreeProduct (us.map letter) := by
    rw [convexLowXWord_freeProduct]
    simp only [p, M, boundedSymbolMul_operator, hn, symbol]
  have hsupport (ξ : Point d) (hξ : (frozenFrequencyRadius ε ((d : ℝ) / 2) t : ℝ) < ‖ξ‖) :
      p.symbol ξ = 0 := by
    change (m z).symbol ξ * n.symbol ξ * _ = 0
    have hms : (m z).symbol ξ = 0 := supportedPolynomialBoundedSymbol_supported
      (contDiff_physicalConvexMarkedRetainedProduct ε ha (hδ.trans_le hδt) hl r hr R s k H z)
      (physicalConvexMarkedRetainedProduct_supported ε ha t l r R s k H z) ξ hξ
    rw [hms, zero_mul, zero_mul]
  have hfree := (supported_symbol_corner_trace Ω hfinite p
    (frozenFrequencyRadius ε ((d : ℝ) / 2) t) hsupport).1
  have hfreeClass : IsTraceClass (P * (M z * projectionFreeProduct (us.map letter)) * P) := by
    rw [← he]
    exact hfree
  have h := projectionPrefix_relativeTrace P (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (relativeHeatMass_nonneg Ω hfinite hpos hd)
    (fixedProductMarkGain_pos ε k H).le M ConvexRetainedPowers.advance C
    (fun v => convexRetainedMarkedDerivativeConstant_nonneg ε a ha hδ hR k v q f)
    letter us hmerge hmarked hc z hfreeClass
  have hb := (convexLowXPrefix_budgets ε a ha δ T t l R s hδ hδt hl hR hs hs1 r hr
    ConvexRetainedPowers.advance C z us).1
  dsimp only [letter] at h
  exact ⟨h.1, hfreeClass, by simpa only [hb] using h.2⟩

end HighDimensionalNeumannPolya
