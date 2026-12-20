module

public import HighDimensionalNeumannPolya.ConvexCyclicIncrementTrace
public import HighDimensionalNeumannPolya.ConvexReferenceDerivative
public import HighDimensionalNeumannPolya.RelativeTraceControl
public import HighDimensionalNeumannPolya.CyclicFreeVariation

/-!
The seven actual pure derivative words are compared with the actual
reference derivative. Every rotated free word is proved trace class
before the finite sum is formed.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def convexPureVariationTraceConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T R : ℝ) (q : ℝ≥0) (f : ℝ → ℂ) : ℝ :=
  let C w us vs := convexSplitTraceConstant ε a ha δ T R .highX (convexIncrementPowers w) us vs q f
  C fixedLowXXRootPowers [fixedLowXRootPowers] [] +
    C fixedLowXRootPowers [] [fixedLowXXRootPowers] +
    C fixedLowXRootPowers [fixedLowXXRootPowers] [] +
    C fixedLowXXRootPowers [] [fixedLowXRootPowers] +
    (C fixedLowXRootPowers [fixedLowXSquarePowers, fixedLowXRootPowers] [] +
      C fixedLowXSquarePowers [fixedLowXRootPowers] [fixedLowXRootPowers] +
      C fixedLowXRootPowers [] [fixedLowXRootPowers, fixedLowXSquarePowers])

theorem cutoffPolynomial_convexPureVariationTrace (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (q : ℝ≥0) (f : ℝ → ℂ) :
    CutoffPolynomialBound (fun R => convexPureVariationTraceConstant ε a ha δ T R q f) := by
  have h (w us vs) := cutoffPolynomial_convexSplitTrace ε a ha δ T .highX
    (convexIncrementPowers w) us vs q f
  exact (((h _ _ _).add (h _ _ _)).add (h _ _ _)).add (h _ _ _) |>.add
    (((h _ _ _).add (h _ _ _)).add (h _ _ _))

variable {d : ℕ}

set_option maxHeartbeats 1200000 in
theorem convexPureVariation_corner_trace_bound {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf' : deriv f 0 = 0)
    (q : ℝ≥0) (hq : ∀ x, ‖deriv f x‖ ≤ q)
    (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 1 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    let hR0 : 0 ≤ R := (by linarith)
    let P := positionProjection Ω
    let w := convexLowXOperator ε a ha δ t l R hδ hδt hl hR0 r hr
    let v := convexLowXIncrementOperator ε a ha δ t l R hδ hδt hl hR0 r hr
    let b := convexReference ε a ha δ t l R hδ hδt hl hR0 r hr s
    let b' := (convexDerivativeSymbol ε a ha δ t l R s hδ hδt hl hR0 hs hs1 r hr).operator volume
    let F := cfc (fun z : ℂ => deriv f z.re) b
    let V := threeWeightDampedVariation P 0
      (w fixedLowXRootPowers s) (w fixedLowXXRootPowers s) (w fixedLowXSquarePowers s)
      (v fixedLowXRootPowers) (v fixedLowXXRootPowers) (v fixedLowXSquarePowers)
    IsTraceClass (derivativeCyclicCorner P F V b') ∧
      ‖operatorTrace (derivativeCyclicCorner P F V b')‖ ≤
        fixedProductMarkGain ε .highX (2 * (R - 1)) *
          convexPureVariationTraceConstant ε a ha δ T R q f * relativeHeatMass Ω hfinite := by
  have hR0 : 0 ≤ R := by linarith
  let P := positionProjection Ω
  let w := convexLowXOperator ε a ha δ t l R hδ hδt hl hR0 r hr
  let v := convexLowXIncrementOperator ε a ha δ t l R hδ hδt hl hR0 r hr
  let b := convexReference ε a ha δ t l R hδ hδt hl hR0 r hr s
  let b' := (convexDerivativeSymbol ε a ha δ t l R s hδ hδt hl hR0 hs hs1 r hr).operator volume
  let F := cfc (fun z : ℂ => deriv f z.re) b
  let letter := convexLowXLetter ε a ha δ T t l R s hδ hδt hl hR0 hs hs1 r hr
  let X (z : FixedProductPowers) (us vs : List FixedProductPowers) :=
    P * F * projectionWord P (us.map letter) * v z *
    projectionWord P (vs.map letter)
  let Y (z : FixedProductPowers) (us vs : List FixedProductPowers) :=
    P * (v z * projectionFreeProduct (vs.map letter) * F *
    projectionFreeProduct (us.map letter)) * P
  have hC (z : FixedProductPowers) (us vs : List FixedProductPowers) :
      RelativeTraceControl (X z us vs) (Y z us vs)
        (fixedProductMarkGain ε .highX (2 * (R - 1)) *
          convexSplitTraceConstant ε a ha δ T R .highX (convexIncrementPowers z) vs us q f *
            relativeHeatMass Ω hfinite) :=
    convexLowXIncrement_cyclic_trace_bound hf hcomp hf' q hq Ω hfinite hpos hd ε
      ha hδ hδt htT hl hl2 hR hs hs1 hp r hr z us vs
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
  obtain ⟨m, hn, _, _, _⟩ := convexReferenceDerivative_symbol_data hf hf' q hq Ω hfinite ε
    ha hδ hδt hl hR0 hs hs1 r hr
  let W z := convexRetainedSymbol ε a ha δ t l R s hδ hδt hl hR0 hs hs1 r hr
    ⟨z, 1, 0⟩ (by norm_num)
  let D z := convexRetainedSymbol ε a ha δ t l R s hδ hδt hl hR0 hs hs1 r hr
    ⟨z, 0, 1⟩ (by norm_num)
  let n := cyclicFreeVariationSymbol m
    (W fixedLowXRootPowers) (W fixedLowXXRootPowers) (W fixedLowXSquarePowers)
    (D fixedLowXRootPowers) (D fixedLowXXRootPowers) (D fixedLowXSquarePowers)
  have heY : YY = P * n.operator volume * P := by
    rw [show n = cyclicFreeVariationSymbol m
      (W fixedLowXRootPowers) (W fixedLowXXRootPowers) (W fixedLowXSquarePowers)
      (D fixedLowXRootPowers) (D fixedLowXXRootPowers) (D fixedLowXSquarePowers) from rfl,
      cyclicFreeVariationSymbol_operator]
    simp only [YY, Y, List.map_cons, List.map_nil, projectionFreeProduct, mul_one,
      letter, convexLowXLetter, symbolProjectionLetter, W, D,
      convexLowXOperator_symbol, convexLowXIncrementOperator_symbol, ← hn]
    simp only [v, F, b, mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
  have hnref : n.operator volume = F * b' := by
    rw [show n = cyclicFreeVariationSymbol m
      (W fixedLowXRootPowers) (W fixedLowXXRootPowers) (W fixedLowXSquarePowers)
      (D fixedLowXRootPowers) (D fixedLowXXRootPowers) (D fixedLowXSquarePowers) from rfl,
      cyclicFreeVariationSymbol_eq_reference]
    simp only [W, D, convexLowXOperator_symbol, convexLowXIncrementOperator_symbol]
    rw [convexReferenceVariation_eq_derivativeSymbol ε ha hδ hδt hl hR0 hs hs1 r hr]
    rw [← hn]
  have heX : XX = P * F * P *
      threeWeightDampedVariation P 0
        (w fixedLowXRootPowers s) (w fixedLowXXRootPowers s) (w fixedLowXSquarePowers s)
        (v fixedLowXRootPowers) (v fixedLowXXRootPowers) (v fixedLowXSquarePowers) * P := by
    simp only [XX, X, List.map_cons, List.map_nil, projectionWord,
      letter, convexLowXLetter, symbolProjectionLetter, convexLowXOperator_symbol,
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
  dsimp only [convexPureVariationTraceConstant]
  ring

end HighDimensionalNeumannPolya
