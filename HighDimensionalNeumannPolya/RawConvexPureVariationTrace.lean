module

public import HighDimensionalNeumannPolya.RawConvexSplitTrace
public import HighDimensionalNeumannPolya.RelativeTraceControl
public import HighDimensionalNeumannPolya.CyclicFreeVariation

/-!
The seven literal pure numerator derivative terms. Their cyclic
reference is the actual raw free derivative, with an exponentially
small relative corner trace.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def rawPureVariationTraceConstant (a : ℝ) (ha : 0 < a)
    (R : ℝ) (q : ℝ≥0) (f : ℝ → ℂ) : ℝ :=
  let C w us vs := rawSplitTraceConstant a ha R (rawIncrementPowers w) us vs q f
  C fixedLowXXRootPowers [fixedLowXRootPowers] [] +
    C fixedLowXRootPowers [] [fixedLowXXRootPowers] +
    C fixedLowXRootPowers [fixedLowXXRootPowers] [] +
    C fixedLowXXRootPowers [] [fixedLowXRootPowers] +
    (C fixedLowXRootPowers [fixedLowXSquarePowers, fixedLowXRootPowers] [] +
      C fixedLowXSquarePowers [fixedLowXRootPowers] [fixedLowXRootPowers] +
      C fixedLowXRootPowers [] [fixedLowXRootPowers, fixedLowXSquarePowers])

theorem cutoffPolynomial_rawPureVariationTrace (a : ℝ) (ha : 0 < a)
    (q : ℝ≥0) (f : ℝ → ℂ) :
    CutoffPolynomialBound (fun R => rawPureVariationTraceConstant a ha R q f) := by
  have h (w us vs) := cutoffPolynomial_rawSplitTrace a ha (rawIncrementPowers w) us vs q f
  exact (((h _ _ _).add (h _ _ _)).add (h _ _ _)).add (h _ _ _) |>.add
    (((h _ _ _).add (h _ _ _)).add (h _ _ _))

variable {d : ℕ}

set_option maxHeartbeats 1200000 in
theorem rawPureVariation_corner_trace_bound {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf' : deriv f 0 = 0)
    (q : ℝ≥0) (hq : ∀ x, ‖deriv f x‖ ≤ q) (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R s : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    let P := positionProjection Ω
    let w := rawConvexCoefficientOperator (d := d) ha R
    let v := rawConvexIncrementOperator (d := d) ha R
    let b := rawConvexReference (d := d) ha R s
    let b' := (rawConvexDerivativeSymbol (d := d) ha R s).operator volume
    let F := cfc (fun z : ℂ => deriv f z.re) b
    let V := threeWeightDampedVariation P 0
      (w fixedLowXRootPowers s) (w fixedLowXXRootPowers s) (w fixedLowXSquarePowers s)
      (v fixedLowXRootPowers) (v fixedLowXXRootPowers) (v fixedLowXSquarePowers)
    IsTraceClass (derivativeCyclicCorner P F V b') ∧
      ‖operatorTrace (derivativeCyclicCorner P F V b')‖ ≤
        fixedProductMarkGain 0 .highX (2 * (R - 1)) *
          rawPureVariationTraceConstant a ha R q f * relativeHeatMass Ω hfinite := by
  let P := positionProjection Ω
  let w := rawConvexCoefficientOperator (d := d) ha R
  let v := rawConvexIncrementOperator (d := d) ha R
  let b := rawConvexReference (d := d) ha R s
  let b' := (rawConvexDerivativeSymbol (d := d) ha R s).operator volume
  let F := cfc (fun z : ℂ => deriv f z.re) b
  let letter := rawConvexCoefficientLetter (d := d) ha hR hs hs1
  let X (z : FixedProductPowers) (us vs : List FixedProductPowers) :=
    P * F * projectionWord P (us.map letter) * v z * projectionWord P (vs.map letter)
  let Y (z : FixedProductPowers) (us vs : List FixedProductPowers) :=
    P * (v z * projectionFreeProduct (vs.map letter) * F *
      projectionFreeProduct (us.map letter)) * P
  have hC (z : FixedProductPowers) (us vs : List FixedProductPowers) :
      RelativeTraceControl (X z us vs) (Y z us vs)
        (fixedProductMarkGain 0 .highX (2 * (R - 1)) *
          rawSplitTraceConstant a ha R (rawIncrementPowers z) vs us q f *
            relativeHeatMass Ω hfinite) :=
    rawIncrement_cyclic_trace_bound hf hcomp hf' q hq Ω hfinite hpos hd ha hR hs hs1 z us vs
  have h₁ := hC fixedLowXXRootPowers [] [fixedLowXRootPowers]
  have h₂ := hC fixedLowXRootPowers [fixedLowXXRootPowers] []
  have h₃ := hC fixedLowXRootPowers [] [fixedLowXXRootPowers]
  have h₄ := hC fixedLowXXRootPowers [fixedLowXRootPowers] []
  have h₅ := hC fixedLowXRootPowers [] [fixedLowXSquarePowers, fixedLowXRootPowers]
  have h₆ := hC fixedLowXSquarePowers [fixedLowXRootPowers] [fixedLowXRootPowers]
  have h₇ := hC fixedLowXRootPowers [fixedLowXRootPowers, fixedLowXSquarePowers] []
  let XX := X fixedLowXXRootPowers [] [fixedLowXRootPowers] +
    X fixedLowXRootPowers [fixedLowXXRootPowers] [] +
    X fixedLowXRootPowers [] [fixedLowXXRootPowers] +
    X fixedLowXXRootPowers [fixedLowXRootPowers] [] -
    (X fixedLowXRootPowers [] [fixedLowXSquarePowers, fixedLowXRootPowers] +
      X fixedLowXSquarePowers [fixedLowXRootPowers] [fixedLowXRootPowers] +
      X fixedLowXRootPowers [fixedLowXRootPowers, fixedLowXSquarePowers] [])
  let YY := Y fixedLowXXRootPowers [] [fixedLowXRootPowers] +
    Y fixedLowXRootPowers [fixedLowXXRootPowers] [] +
    Y fixedLowXRootPowers [] [fixedLowXXRootPowers] +
    Y fixedLowXXRootPowers [fixedLowXRootPowers] [] -
    (Y fixedLowXRootPowers [] [fixedLowXSquarePowers, fixedLowXRootPowers] +
      Y fixedLowXSquarePowers [fixedLowXRootPowers] [fixedLowXRootPowers] +
      Y fixedLowXRootPowers [fixedLowXRootPowers, fixedLowXSquarePowers] [])
  have hsum := (((h₁.add h₂).add h₃).add h₄).sub ((h₅.add h₆).add h₇)
  obtain ⟨m, hn, _, _, _⟩ := rawReferenceDerivative_symbol_data hf hf' q hq Ω hfinite ha R s
  let W z := rawConvexSupportedSymbol (d := d) ha R s ⟨z, 1, 0⟩
  let D z := rawConvexSupportedSymbol (d := d) ha R s ⟨z, 0, 1⟩
  let n := cyclicFreeVariationSymbol m
    (W fixedLowXRootPowers) (W fixedLowXXRootPowers) (W fixedLowXSquarePowers)
    (D fixedLowXRootPowers) (D fixedLowXXRootPowers) (D fixedLowXSquarePowers)
  have heY : YY = P * n.operator volume * P := by
    rw [show n = cyclicFreeVariationSymbol m
      (W fixedLowXRootPowers) (W fixedLowXXRootPowers) (W fixedLowXSquarePowers)
      (D fixedLowXRootPowers) (D fixedLowXXRootPowers) (D fixedLowXSquarePowers) from rfl,
      cyclicFreeVariationSymbol_operator]
    simp only [YY, Y, List.map_cons, List.map_nil, projectionFreeProduct, mul_one,
      letter, rawConvexCoefficientLetter_operator, W, D,
      rawConvexCoefficientOperator_symbol, rawConvexIncrementOperator_symbol, ← hn]
    simp only [v, F, b, mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
  have hnref : n.operator volume = F * b' := by
    rw [show n = cyclicFreeVariationSymbol m
      (W fixedLowXRootPowers) (W fixedLowXXRootPowers) (W fixedLowXSquarePowers)
      (D fixedLowXRootPowers) (D fixedLowXXRootPowers) (D fixedLowXSquarePowers) from rfl,
      cyclicFreeVariationSymbol_eq_reference]
    simp only [W, D, rawConvexCoefficientOperator_symbol, rawConvexIncrementOperator_symbol]
    rw [rawConvexReferenceVariation_eq_derivativeSymbol, ← hn]
  have heX : XX = P * F * P *
      threeWeightDampedVariation P 0
        (w fixedLowXRootPowers s) (w fixedLowXXRootPowers s) (w fixedLowXSquarePowers s)
        (v fixedLowXRootPowers) (v fixedLowXXRootPowers) (v fixedLowXSquarePowers) * P := by
    simp only [XX, X, List.map_cons, List.map_nil, projectionWord,
      letter, rawConvexCoefficientLetter_operator,
      threeWeightDampedVariation, mul_zero, zero_mul, add_zero]
    simp only [w, mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
  have he : XX - YY = derivativeCyclicCorner P F
      (threeWeightDampedVariation P 0
        (w fixedLowXRootPowers s) (w fixedLowXXRootPowers s) (w fixedLowXSquarePowers s)
        (v fixedLowXRootPowers) (v fixedLowXXRootPowers) (v fixedLowXSquarePowers)) b' := by
    rw [heX, heY, hnref]
    simp only [derivativeCyclicCorner, mul_assoc]
  have hdifference := hsum.difference
  change IsTraceClass (XX - YY) ∧ _ at hdifference
  dsimp only
  rw [← he]
  refine ⟨hdifference.1, hdifference.2.trans_eq ?_⟩
  dsimp only [rawPureVariationTraceConstant]
  ring

end HighDimensionalNeumannPolya
