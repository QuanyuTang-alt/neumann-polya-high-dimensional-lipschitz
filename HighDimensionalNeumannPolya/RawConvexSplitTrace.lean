module

public import HighDimensionalNeumannPolya.RawConvexFunctionalCommutator
public import HighDimensionalNeumannPolya.SplitPrefixTrace
public import HighDimensionalNeumannPolya.CyclicProjectionWords

/-!
The raw cutoff increment at any cyclic position relative to a smooth
derivative test. Trace finiteness is proved from actual frequency support
before rotation. The comparison retains an exponential radial gain.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def rawSplitTraceConstant (a : ℝ) (ha : 0 < a) (R : ℝ) (z : RawIncrementPowers)
    (us vs : List FixedProductPowers) (q : ℝ≥0) (f : ℝ → ℂ) : ℝ :=
  let C := rawIncrementCommutatorConstant a ha
  let D v := rawIncrementDerivativeConstant a ha R v q f
  let y := us.foldl RawIncrementPowers.advance z
  ((q : ℝ) * rawPrefixTraceBudget a ha R C z us +
    C y * rawReferenceDerivativeCommutatorConstant a ha R f) *
      rawWordProductBudget R vs + rawPrefixTraceBudget a ha R D y vs

theorem cutoffPolynomial_rawPrefixTrace_family (a : ℝ) (ha : 0 < a)
    (C : RawIncrementPowers → ℝ → ℝ) (hC : ∀ z, CutoffPolynomialBound (C z))
    (z : RawIncrementPowers) (us : List FixedProductPowers) :
    CutoffPolynomialBound (fun R => rawPrefixTraceBudget a ha R (fun v => C v R) z us) := by
  induction us generalizing z with
  | nil => exact CutoffPolynomialBound.const 0
  | cons u us ih =>
    exact (((hC z).mul (CutoffPolynomialBound.const _)).mul
      (cutoffPolynomial_rawWordProduct us)).add (ih (z.advance u))

theorem cutoffPolynomial_rawSplitTrace (a : ℝ) (ha : 0 < a) (z : RawIncrementPowers)
    (us vs : List FixedProductPowers) (q : ℝ≥0) (f : ℝ → ℂ) :
    CutoffPolynomialBound (fun R => rawSplitTraceConstant a ha R z us vs q f) :=
  ((((CutoffPolynomialBound.const _).mul (cutoffPolynomial_rawPrefixTrace a ha _ z us)).add
    ((CutoffPolynomialBound.const _).mul
      (cutoffPolynomial_rawReferenceDerivativeCommutator a ha f))).mul
    (cutoffPolynomial_rawWordProduct vs)).add
      (cutoffPolynomial_rawPrefixTrace_family a ha
        (fun v R => rawIncrementDerivativeConstant a ha R v q f)
        (fun v => cutoffPolynomial_rawIncrementDerivative a ha v q f)
        (us.foldl RawIncrementPowers.advance z) vs)

theorem cutoffExponential_rawIncrementSplitTrace (a : ℝ) (ha : 0 < a)
    (w : FixedProductPowers) (us vs : List FixedProductPowers) (q : ℝ≥0) (f : ℝ → ℂ) :
    CutoffExponentialBound (fullWeightExponent 0 / 8)
      (fun R => fixedProductMarkGain 0 .highX (2 * (R - 1)) *
        rawSplitTraceConstant a ha R (rawIncrementPowers w) us vs q f) := by
  have h := (cutoffExponential_highXGain 0).mul_polynomial
    (cutoffPolynomial_rawSplitTrace a ha (rawIncrementPowers w) us vs q f)
    (show 0 < fullWeightExponent 0 / 4 from div_pos (fullWeightExponent_pos 0) (by norm_num))
  simpa only [show fullWeightExponent 0 / 4 / 2 = fullWeightExponent 0 / 8 by ring] using h

variable {d : ℕ}

theorem rawConvexWord_freeProduct {a R s : ℝ} (ha : 0 < a)
    (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) (us : List FixedProductPowers) :
    projectionFreeProduct (us.map (rawConvexCoefficientLetter (d := d) ha hR hs hs1)) =
      (boundedSymbolProduct
        (us.map (fun z => rawConvexSupportedSymbol ha R s ⟨z, 1, 0⟩))).operator volume := by
  induction us with
  | nil => simp only [List.map_nil, projectionFreeProduct, boundedSymbolProduct,
      boundedSymbolOne_operator]
  | cons u us ih =>
    simp only [List.map_cons, projectionFreeProduct, boundedSymbolProduct,
      boundedSymbolMul_operator, rawConvexCoefficientLetter_operator,
      rawConvexCoefficientOperator_symbol, ih]

set_option maxHeartbeats 800000 in
theorem rawIncrement_split_trace_bound {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf' : deriv f 0 = 0)
    (q : ℝ≥0) (hq : ∀ x, ‖deriv f x‖ ≤ q) (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R s : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (z : RawIncrementPowers) (us vs : List FixedProductPowers) :
    let P := positionProjection Ω
    let M := (rawConvexSupportedSymbol (d := d) ha R s z.val).operator volume
    let F := cfc (fun w : ℂ => deriv f w.re) (rawConvexReference (d := d) ha R s)
    let letter := rawConvexCoefficientLetter (d := d) ha hR hs hs1
    IsTraceClass (P * M * projectionWord P (us.map letter) * F *
      projectionWord P (vs.map letter)) ∧
      IsTraceClass (P * (M * projectionFreeProduct (us.map letter) * F *
        projectionFreeProduct (vs.map letter)) * P) ∧
      ‖operatorTrace (P * M * projectionWord P (us.map letter) * F *
          projectionWord P (vs.map letter)) -
        operatorTrace (P * (M * projectionFreeProduct (us.map letter) * F *
          projectionFreeProduct (vs.map letter)) * P)‖ ≤
        fixedProductMarkGain 0 .highX (2 * (R - 1)) *
          rawSplitTraceConstant a ha R z us vs q f * relativeHeatMass Ω hfinite := by
  let P := positionProjection Ω
  let bs := rawConvexReferenceSymbol (d := d) ha R s
  let b := rawConvexReference (d := d) ha R s
  let F := cfc (fun w : ℂ => deriv f w.re) b
  let n := boundedSymbolRealTest bs (deriv f)
    (contDiff_infty_iff_deriv.mp hf).2.continuous.measurable q hq
  let m (v : RawIncrementPowers) := rawConvexSupportedSymbol (d := d) ha R s v.val
  let M (v : RawIncrementPowers) := (m v).operator volume
  let C := rawIncrementCommutatorConstant a ha
  let D v := rawIncrementDerivativeConstant a ha R v q f
  let letter := rawConvexCoefficientLetter (d := d) ha hR hs hs1
  let symbol (u : FixedProductPowers) := rawConvexSupportedSymbol (d := d) ha R s ⟨u, 1, 0⟩
  have hn : F = n.operator volume := by
    dsimp only [F, b]
    rw [← rawConvexReferenceSymbol_operator]
    exact boundedSymbolRealTest_cfc bs (deriv f) (contDiff_infty_iff_deriv.mp hf).2.continuous q hq
  have hF := rawReferenceDerivative_commutator_control hf hcomp hf' Ω hfinite hpos hd
    ha hR hs hs1
  have he : 0 ≤ rawReferenceDerivativeCommutatorConstant a ha R f :=
    rawReferenceDerivativeCommutatorConstant_nonneg ha hR f
  let p := boundedSymbolMul
    (boundedSymbolMul (boundedSymbolMul (m z) (boundedSymbolProduct (us.map symbol))) n)
      (boundedSymbolProduct (vs.map symbol))
  have hpOp : p.operator volume =
      M z * projectionFreeProduct (us.map letter) * F *
        projectionFreeProduct (vs.map letter) := by
    rw [rawConvexWord_freeProduct, rawConvexWord_freeProduct]
    simp only [p, M, boundedSymbolMul_operator, hn, symbol]
  have hpSupport (ξ : Point d)
      (hξ : (frozenFrequencyRadius 0 ((d : ℝ) / 2) 0 : ℝ) < ‖ξ‖) :
      p.symbol ξ = 0 := by
    have hm : (m z).symbol ξ = 0 := rawConvexSupportedSymbol_supported ha R s z.val ξ hξ
    simp only [p, boundedSymbolMul, hm, zero_mul]
  have hfree := (supported_symbol_corner_trace Ω hfinite p
    (frozenFrequencyRadius 0 ((d : ℝ) / 2) 0) hpSupport).1
  have hfreeClass : IsTraceClass
      (P * (M z * projectionFreeProduct (us.map letter) * F *
        projectionFreeProduct (vs.map letter)) * P) := hpOp ▸ hfree
  have h := splitPrefix_relativeTrace P (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (relativeHeatMass_nonneg Ω hfinite hpos hd)
    (fixedProductMarkGain_pos 0 .highX _).le q.coe_nonneg he M RawIncrementPowers.advance C D
    (fun _ => Real.sqrt_nonneg _) (fun v => rawIncrementDerivativeConstant_nonneg ha hR v q f)
    letter us vs
    (fun v u _ => by
      dsimp only [M, m, RawIncrementPowers.advance]
      rw [rawConvexCoefficientLetter_operator, ← rawConvexCoefficientOperator_symbol]
      exact (rawConvexSupportedSymbol_mul_letter ha R s v.val u).symm)
    (rawIncrement_commutator_control Ω hfinite hpos hd ha hR hs hs1)
    F (by rw [hn]; exact n.norm_operator_le volume) hF.1 hF.2
    (fun u _ => by
      rw [hn, rawConvexCoefficientLetter_operator, ← rawConvexCoefficientOperator_symbol]
      exact boundedSymbol_operator_mul_comm volume _ _)
    (rawReference_increment_derivative_commutator_control hf hcomp hf' q hq Ω hfinite hpos hd
      ha hR hs hs1)
    (fun u _ => rawConvexCoefficientLetter_controlled Ω hfinite hpos hd ha hR hs hs1 u)
    z hfreeClass
  have hbud : splitPrefixTraceBudget RawIncrementPowers.advance C D letter q
      (rawReferenceDerivativeCommutatorConstant a ha R f) z us vs =
        rawSplitTraceConstant a ha R z us vs q f := by
    simp only [splitPrefixTraceBudget, rawSplitTraceConstant, C, D, letter,
      (rawConvexPrefix_budgets (d := d) ha hR hs hs1 C z us).2,
      (rawConvexPrefix_budgets (d := d) ha hR hs hs1 D
        (us.foldl RawIncrementPowers.advance z) vs).2,
      rawConvexWord_productBudget]
  dsimp only
  exact ⟨h.1, hfreeClass, by simpa only [hbud] using h.2⟩

theorem rawIncrement_cyclic_trace_bound {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf' : deriv f 0 = 0)
    (q : ℝ≥0) (hq : ∀ x, ‖deriv f x‖ ≤ q) (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R s : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (w : FixedProductPowers) (us vs : List FixedProductPowers) :
    let P := positionProjection Ω
    let D := rawConvexIncrementOperator (d := d) ha R w
    let F := cfc (fun z : ℂ => deriv f z.re) (rawConvexReference (d := d) ha R s)
    let letter := rawConvexCoefficientLetter (d := d) ha hR hs hs1
    IsTraceClass (P * F * projectionWord P (us.map letter) * D *
      projectionWord P (vs.map letter)) ∧
      IsTraceClass (P * (D * projectionFreeProduct (vs.map letter) * F *
        projectionFreeProduct (us.map letter)) * P) ∧
      ‖operatorTrace (P * F * projectionWord P (us.map letter) * D *
          projectionWord P (vs.map letter)) -
        operatorTrace (P * (D * projectionFreeProduct (vs.map letter) * F *
          projectionFreeProduct (us.map letter)) * P)‖ ≤
        fixedProductMarkGain 0 .highX (2 * (R - 1)) *
          rawSplitTraceConstant a ha R (rawIncrementPowers w) vs us q f *
            relativeHeatMass Ω hfinite := by
  let P := positionProjection Ω
  let D := rawConvexIncrementOperator (d := d) ha R w
  let m := rawConvexSupportedSymbol (d := d) ha R s (rawIncrementPowers w).val
  have hm : m.operator volume = D := rawConvexIncrementOperator_symbol ha R s w
  have hD : IsTraceClass (P * D * P) := by
    rw [← hm]
    exact (supported_symbol_corner_trace Ω hfinite m
      (frozenFrequencyRadius 0 ((d : ℝ) / 2) 0)
      (rawConvexSupportedSymbol_supported ha R s _)).1
  let F := cfc (fun z : ℂ => deriv f z.re) (rawConvexReference (d := d) ha R s)
  let letter := rawConvexCoefficientLetter (d := d) ha hR hs hs1
  have hcyc := projectionWord_insert_trace_cyclic P D F (positionProjection_idempotent Ω)
    hD (us.map letter) (vs.map letter)
  have h := rawIncrement_split_trace_bound hf hcomp hf' q hq Ω hfinite hpos hd ha hR hs hs1
    (rawIncrementPowers w) vs us
  dsimp only at h ⊢
  change IsTraceClass (P * m.operator volume * _ * F * _) ∧ _ at h
  rw [hm] at h
  exact ⟨hcyc.1, h.2.1, by rw [hcyc.2.2]; exact h.2.2⟩

end HighDimensionalNeumannPolya
