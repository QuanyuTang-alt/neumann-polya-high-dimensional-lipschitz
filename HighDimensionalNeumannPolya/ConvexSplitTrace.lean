module

public import HighDimensionalNeumannPolya.SplitPrefixTrace
public import HighDimensionalNeumannPolya.ConvexDerivativeWords
public import HighDimensionalNeumannPolya.ConvexSmoothComparison
public import HighDimensionalNeumannPolya.ConvexExponentialBudgets

/-!
An actual high increment at any cyclic position relative to the smooth
test and the other cutoff weights. The reference trace is proved finite
from compact momentum support before cyclic operations are permitted.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def convexSplitTraceConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T R : ℝ) (k : FixedProductMarkKind) (z : ConvexRetainedPowers)
    (us vs : List FixedProductPowers) (q : ℝ≥0) (f : ℝ → ℂ) : ℝ :=
  let C := convexRetainedMarkedCommutatorConstant ε a ha δ T k
  let D v := convexRetainedMarkedDerivativeConstant ε a ha δ T R k v q f
  let y := us.foldl ConvexRetainedPowers.advance z
  ((q : ℝ) * fixedLowXPrefixTraceBudget ε a ha δ T (2 * R)
      ConvexRetainedPowers.advance C z us +
    C y * (smoothTraceFourierConstant f * fixedLowXReferenceCommutatorConstant ε a ha δ T (2 * R))) *
      fixedLowXProductBudget δ (2 * R) vs +
    fixedLowXPrefixTraceBudget ε a ha δ T (2 * R) ConvexRetainedPowers.advance D y vs

variable {d : ℕ}

theorem convexReference_commutator_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    let P := positionProjection Ω
    let b := convexReference ε a ha δ t l R hδ hδt hl hR r hr s
    IsHilbertSchmidt (b * P - P * b) ∧
      hilbertSchmidtNorm (b * P - P * b) ≤
        fixedLowXReferenceCommutatorConstant ε a ha δ T (2 * R) *
          Real.sqrt (relativeHeatMass Ω hfinite) := by
  let letter := convexLowXLetter ε a ha δ T t l R s hδ hδt hl hR hs hs1 r hr
  have hc := convexLowXLetter_controlled Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hR hs hs1 hp r hr
  have h := threeWeight_reference_commutator_control (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (relativeHeatMass_nonneg Ω hfinite hpos hd)
    (letter fixedLowXRootPowers) (letter fixedLowXXRootPowers) (letter fixedLowXSquarePowers)
    (hc _) (hc _) (hc _)
  rw [(convexNumerator_budgets ε ha hδ hδt hl hR hs hs1 r hr (T := T)).2] at h
  simpa only [letter, convexLowXLetter, symbolProjectionLetter, convexLowXOperator_symbol,
    convexReference] using h

set_option maxHeartbeats 800000 in
theorem convexRetainedMarked_split_trace_bound {f : ℝ → ℂ}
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
    (us vs : List FixedProductPowers) :
    let P := positionProjection Ω
    let b := convexReference ε a ha δ t l R hδ hδt hl hR r hr s
    let M := (convexMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr R s k H z).operator volume
    let F := cfc (fun w : ℂ => deriv f w.re) b
    let letter := convexLowXLetter ε a ha δ T t l R s hδ hδt hl hR hs hs1 r hr
    IsTraceClass (P * M * projectionWord P (us.map letter) * F * projectionWord P (vs.map letter)) ∧
      IsTraceClass (P * (M * projectionFreeProduct (us.map letter) * F *
        projectionFreeProduct (vs.map letter)) * P) ∧
      ‖operatorTrace (P * M * projectionWord P (us.map letter) * F *
          projectionWord P (vs.map letter)) -
        operatorTrace (P * (M * projectionFreeProduct (us.map letter) * F *
          projectionFreeProduct (vs.map letter)) * P)‖ ≤
        fixedProductMarkGain ε k H *
          convexSplitTraceConstant ε a ha δ T R k z us vs q f * relativeHeatMass Ω hfinite := by
  let P := positionProjection Ω
  let bs := convexReferenceSymbol ε a ha δ t l R s hδ hδt hl hR hs hs1 r hr
  let b := convexReference ε a ha δ t l R hδ hδt hl hR r hr s
  let F := cfc (fun w : ℂ => deriv f w.re) b
  let n := boundedSymbolRealTest bs (deriv f)
    (contDiff_infty_iff_deriv.mp hf).2.continuous.measurable q hq
  let m (v : ConvexRetainedPowers) :=
    convexMarkedRetainedSymbol ε a ha t l (hδ.trans_le hδt) hl r hr R s k H v
  let M (v : ConvexRetainedPowers) := (m v).operator volume
  let C := convexRetainedMarkedCommutatorConstant ε a ha δ T k
  let D v := convexRetainedMarkedDerivativeConstant ε a ha δ T R k v q f
  let letter := convexLowXLetter ε a ha δ T t l R s hδ hδt hl hR hs hs1 r hr
  let symbol (u : FixedProductPowers) :=
    convexRetainedSymbol ε a ha δ t l R s hδ hδt hl hR hs hs1 r hr ⟨u, 1, 0⟩ (by norm_num)
  have hn : F = n.operator volume := by
    dsimp only [F, b]
    rw [← convexReferenceSymbol_operator ε ha hδ hδt hl hR hs hs1 r hr]
    exact boundedSymbolRealTest_cfc bs (deriv f) (contDiff_infty_iff_deriv.mp hf).2.continuous q hq
  have hb := convexReference_commutator_control Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hR hs hs1 hp r hr
  have hF := smoothCfc_intertwiner_control (contDiff_infty_iff_deriv.mp hf).2 hcomp.deriv hf'
    (convexReference_selfAdjoint ε ha hδ hδt hl hR r hr s)
    (convexReference_selfAdjoint ε ha hδ hδt hl hR r hr s) P hb.1
  have hnFc : hilbertSchmidtNorm (F * P - P * F) ≤
      (smoothTraceFourierConstant f * fixedLowXReferenceCommutatorConstant ε a ha δ T (2 * R)) *
        Real.sqrt (relativeHeatMass Ω hfinite) :=
    (hF.2.trans (mul_le_mul_of_nonneg_left hb.2 (smoothTraceFourierConstant_nonneg f))).trans_eq
      (by dsimp only [smoothTraceFourierConstant]; ring)
  let p := boundedSymbolMul
    (boundedSymbolMul (boundedSymbolMul (m z) (boundedSymbolProduct (us.map symbol))) n)
      (boundedSymbolProduct (vs.map symbol))
  have hpOp : p.operator volume =
      M z * projectionFreeProduct (us.map letter) * F * projectionFreeProduct (vs.map letter) := by
    rw [convexLowXWord_freeProduct, convexLowXWord_freeProduct]
    simp only [p, M, boundedSymbolMul_operator, hn, symbol]
  have hpSupport (ξ : Point d)
      (hξ : (frozenFrequencyRadius ε ((d : ℝ) / 2) t : ℝ) < ‖ξ‖) : p.symbol ξ = 0 := by
    have hm : (m z).symbol ξ = 0 := supportedPolynomialBoundedSymbol_supported
      (contDiff_physicalConvexMarkedRetainedProduct ε ha (hδ.trans_le hδt) hl r hr R s k H z)
      (physicalConvexMarkedRetainedProduct_supported ε ha t l r R s k H z) ξ hξ
    simp only [p, boundedSymbolMul, hm, zero_mul]
  have hfree := (supported_symbol_corner_trace Ω hfinite p
    (frozenFrequencyRadius ε ((d : ℝ) / 2) t) hpSupport).1
  have hfreeClass : IsTraceClass
      (P * (M z * projectionFreeProduct (us.map letter) * F *
        projectionFreeProduct (vs.map letter)) * P) := hpOp ▸ hfree
  have h := splitPrefix_relativeTrace P (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (relativeHeatMass_nonneg Ω hfinite hpos hd)
    (fixedProductMarkGain_pos ε k H).le q.coe_nonneg
    (mul_nonneg (smoothTraceFourierConstant_nonneg f)
      (fixedLowXReferenceCommutatorConstant_nonneg ε a ha hδ (by positivity)))
    M ConvexRetainedPowers.advance C D (fun _ => Real.sqrt_nonneg _)
    (fun v => convexRetainedMarkedDerivativeConstant_nonneg ε a ha hδ hR k v q f)
    letter us vs
    (fun v u _ => (convexMarkedRetainedSymbol_mul_letter ε ha hδ hδt hl hR hs hs1 r hr k H v u).symm)
    (fun v => convexMarkedRetainedSymbol_commutator_control Ω hfinite hpos hd ε ha hδ hδt htT
      hl hl2 hs hs1 hp r hr R k hH v)
    F (hn ▸ n.norm_operator_le volume) hF.1 hnFc
    (fun u _ => by rw [hn]; exact boundedSymbol_operator_mul_comm volume _ _)
    (fun v => convexReference_marked_derivative_commutator_control hf hcomp hf' q hq
      Ω hfinite hpos hd ε ha hδ hδt htT hl hl2 hR hs hs1 hp r hr k hH v)
    (fun u _ => convexLowXLetter_controlled Ω hfinite hpos hd ε ha hδ hδt htT
      hl hl2 hR hs hs1 hp r hr u) z hfreeClass
  have hbud : splitPrefixTraceBudget ConvexRetainedPowers.advance C D letter q
      (smoothTraceFourierConstant f * fixedLowXReferenceCommutatorConstant ε a ha δ T (2 * R))
        z us vs = convexSplitTraceConstant ε a ha δ T R k z us vs q f := by
    simp only [splitPrefixTraceBudget, convexSplitTraceConstant, C, D, letter,
      (convexLowXPrefix_budgets ε a ha δ T t l R s hδ hδt hl hR hs hs1 r hr
        ConvexRetainedPowers.advance C z us).1,
      (convexLowXPrefix_budgets ε a ha δ T t l R s hδ hδt hl hR hs hs1 r hr
        ConvexRetainedPowers.advance D (us.foldl ConvexRetainedPowers.advance z) vs).1,
      convexLowXWord_productBudget]
  dsimp only
  exact ⟨h.1, hfreeClass, by simpa only [hbud] using h.2⟩

theorem cutoffPolynomial_convexSplitTrace (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ T : ℝ)
    (k : FixedProductMarkKind) (z : ConvexRetainedPowers) (us vs : List FixedProductPowers)
    (q : ℝ≥0) (f : ℝ → ℂ) :
    CutoffPolynomialBound (fun R => convexSplitTraceConstant ε a ha δ T R k z us vs q f) := by
  let C := convexRetainedMarkedCommutatorConstant ε a ha δ T k
  have hρ (u : FixedProductPowers) := (cutoffPolynomial_fixedProductLowXBound δ u).double
  have h₁ := cutoffPolynomial_prefixTrace ε a ha δ T (fun R => 2 * R) hρ
    ConvexRetainedPowers.advance (fun v _ => C v) (fun _ => CutoffPolynomialBound.const _) z us
  have h₂ := cutoffPolynomial_prefixTrace ε a ha δ T (fun R => 2 * R) hρ
    ConvexRetainedPowers.advance
    (fun v R => convexRetainedMarkedDerivativeConstant ε a ha δ T R k v q f)
    (fun v => cutoffPolynomial_convexMarkedDerivative ε a ha δ T k v q f)
    (us.foldl ConvexRetainedPowers.advance z) vs
  exact ((((CutoffPolynomialBound.const _).mul h₁).add
    ((CutoffPolynomialBound.const _).mul ((CutoffPolynomialBound.const _).mul
      (cutoffPolynomial_referenceCommutator ε a ha δ T).double))).mul
        (cutoffPolynomial_productBudget δ (fun R => 2 * R) hρ vs)).add h₂

theorem cutoffExponential_convexIncrementSplitTrace (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (w : FixedProductPowers) (us vs : List FixedProductPowers)
    (q : ℝ≥0) (f : ℝ → ℂ) :
    CutoffExponentialBound (fullWeightExponent ε / 8)
      (fun R => fixedProductMarkGain ε .highX (2 * (R - 1)) *
        convexSplitTraceConstant ε a ha δ T R .highX (convexIncrementPowers w) us vs q f) := by
  have h := (cutoffExponential_highXGain ε).mul_polynomial
    (cutoffPolynomial_convexSplitTrace ε a ha δ T .highX (convexIncrementPowers w) us vs q f)
    (show 0 < fullWeightExponent ε / 4 from div_pos (fullWeightExponent_pos ε) (by norm_num))
  simpa only [show fullWeightExponent ε / 4 / 2 = fullWeightExponent ε / 8 by ring] using h

end HighDimensionalNeumannPolya
