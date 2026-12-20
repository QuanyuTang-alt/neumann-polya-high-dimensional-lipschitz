module

public import HighDimensionalNeumannPolya.RawConvexSplitTrace
public import HighDimensionalNeumannPolya.MarkedCyclicTaylor

/-!
Raw projection prefixes with the actual smooth derivative and a
positive increment power. The exact merges preserve the high gain.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

set_option maxHeartbeats 800000 in
theorem rawIncrementDerivativeWord_trace_bound {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf' : deriv f 0 = 0)
    (q : ℝ≥0) (hq : ∀ x, ‖deriv f x‖ ≤ q) (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R s : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (z : RawIncrementPowers) (us : List FixedProductPowers) :
    let P := positionProjection Ω
    let M := (rawConvexSupportedSymbol (d := d) ha R s z.val).operator volume
    let F := cfc (fun w : ℂ => deriv f w.re) (rawConvexReference (d := d) ha R s)
    let letter := rawConvexCoefficientLetter (d := d) ha hR hs hs1
    let C v := rawIncrementDerivativeConstant a ha R v q f
    IsTraceClass (P * (M * F) * projectionWord P (us.map letter)) ∧
      IsTraceClass (P * (M * F * projectionFreeProduct (us.map letter)) * P) ∧
      ‖operatorTrace (P * (M * F) * projectionWord P (us.map letter)) -
        operatorTrace (P * (M * F * projectionFreeProduct (us.map letter)) * P)‖ ≤
          fixedProductMarkGain 0 .highX (2 * (R - 1)) *
            rawPrefixTraceBudget a ha R C z us * relativeHeatMass Ω hfinite := by
  let P := positionProjection Ω
  let bs := rawConvexReferenceSymbol (d := d) ha R s
  let F := cfc (fun w : ℂ => deriv f w.re) (rawConvexReference (d := d) ha R s)
  let n := boundedSymbolRealTest bs (deriv f)
    (contDiff_infty_iff_deriv.mp hf).2.continuous.measurable q hq
  let m (v : RawIncrementPowers) := rawConvexSupportedSymbol (d := d) ha R s v.val
  let M (v : RawIncrementPowers) := (m v).operator volume * F
  let C v := rawIncrementDerivativeConstant a ha R v q f
  let letter := rawConvexCoefficientLetter (d := d) ha hR hs hs1
  let symbol (u : FixedProductPowers) := rawConvexSupportedSymbol (d := d) ha R s ⟨u, 1, 0⟩
  have hn : F = n.operator volume := by
    dsimp only [F]
    rw [← rawConvexReferenceSymbol_operator]
    exact boundedSymbolRealTest_cfc bs (deriv f) (contDiff_infty_iff_deriv.mp hf).2.continuous q hq
  have hmerge (v : RawIncrementPowers) (u : FixedProductPowers) (_hu : u ∈ us) :
      M (v.advance u) = M v * (letter u).operator := by
    have hFu : F * (letter u).operator = (letter u).operator * F := by
      rw [hn, rawConvexCoefficientLetter_operator, ← rawConvexCoefficientOperator_symbol]
      exact boundedSymbol_operator_mul_comm volume _ _
    rw [rawConvexCoefficientLetter_operator, ← rawConvexCoefficientOperator_symbol] at hFu
    dsimp only [M, m, RawIncrementPowers.advance]
    rw [rawConvexCoefficientLetter_operator, ← rawConvexCoefficientOperator_symbol]
    rw [← rawConvexSupportedSymbol_mul_letter ha R s v.val u,
      mul_assoc, ← hFu, ← mul_assoc]
  have hmarked (v : RawIncrementPowers) : IsHilbertSchmidt (M v * P - P * M v) ∧
      hilbertSchmidtNorm (M v * P - P * M v) ≤
        fixedProductMarkGain 0 .highX (2 * (R - 1)) * C v *
          Real.sqrt (relativeHeatMass Ω hfinite) := by
    simpa only [M, mul_assoc] using rawReference_increment_derivative_commutator_control
      hf hcomp hf' q hq Ω hfinite hpos hd ha hR hs hs1 v
  let p := boundedSymbolMul (boundedSymbolMul (m z) n) (boundedSymbolProduct (us.map symbol))
  have he : p.operator volume = M z * projectionFreeProduct (us.map letter) := by
    rw [rawConvexWord_freeProduct]
    simp only [p, M, boundedSymbolMul_operator, hn, symbol]
  have hpSupport (ξ : Point d)
      (hξ : (frozenFrequencyRadius 0 ((d : ℝ) / 2) 0 : ℝ) < ‖ξ‖) : p.symbol ξ = 0 := by
    have hm : (m z).symbol ξ = 0 := rawConvexSupportedSymbol_supported ha R s z.val ξ hξ
    simp only [p, boundedSymbolMul, hm, zero_mul]
  have hfree := (supported_symbol_corner_trace Ω hfinite p
    (frozenFrequencyRadius 0 ((d : ℝ) / 2) 0) hpSupport).1
  have hfreeClass : IsTraceClass (P * (M z * projectionFreeProduct (us.map letter)) * P) :=
    he ▸ hfree
  have h := projectionPrefix_relativeTrace P (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (relativeHeatMass_nonneg Ω hfinite hpos hd)
    (fixedProductMarkGain_pos 0 .highX _).le M RawIncrementPowers.advance C
    (fun v => rawIncrementDerivativeConstant_nonneg ha hR v q f) letter us hmerge hmarked
    (fun u _ => rawConvexCoefficientLetter_controlled Ω hfinite hpos hd ha hR hs hs1 u)
    z hfreeClass
  have hb := (rawConvexPrefix_budgets (d := d) ha hR hs hs1 C z us).2
  dsimp only [letter] at h
  dsimp only
  exact ⟨h.1, hfreeClass, by simpa only [hb] using h.2⟩

end HighDimensionalNeumannPolya
