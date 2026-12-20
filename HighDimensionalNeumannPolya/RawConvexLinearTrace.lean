module

public import HighDimensionalNeumannPolya.RawConvexDerivativeWords
public import HighDimensionalNeumannPolya.RawConvexCyclicVariationTrace
public import HighDimensionalNeumannPolya.ConvexDerivativeTaylor

/-!
The linear Taylor term with the literal raw free derivative. Both
signed derivative weights retain their increment powers, and the
actual damped term is controlled by its two-profile trace.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def rawIncrementLinearPolynomialConstant (a : ℝ) (ha : 0 < a)
    (R : ℝ) (z : RawIncrementPowers) (q : ℝ≥0) (f : ℝ → ℂ) : ℝ :=
  let C v := rawIncrementDerivativeConstant a ha R v q f
  rawPrefixTraceBudget a ha R C z [fixedLowXXRootPowers, fixedLowXRootPowers] +
    rawPrefixTraceBudget a ha R C z [fixedLowXRootPowers, fixedLowXXRootPowers] +
    rawPrefixTraceBudget a ha R C z
      [fixedLowXRootPowers, fixedLowXSquarePowers, fixedLowXRootPowers] +
    C z * rawConvexDampedConstant a ha

def rawIncrementLinearTraceConstant (a : ℝ) (ha : 0 < a)
    (R : ℝ) (z : RawIncrementPowers) (q : ℝ≥0) (f : ℝ → ℂ) : ℝ :=
  fixedProductMarkGain 0 .highX (2 * (R - 1)) *
    rawIncrementLinearPolynomialConstant a ha R z q f +
    Real.exp (-fullWeightExponent 0 * R / 4) *
      ((q : ℝ) * rawConvexProfileTraceConstant a ha (z.val.advance fixedLowXRootPowers)
        ⟨fixedLowXRootPowers, 1, 0⟩ .damped)

theorem cutoffPolynomial_rawIncrementLinear (a : ℝ) (ha : 0 < a)
    (z : RawIncrementPowers) (q : ℝ≥0) (f : ℝ → ℂ) :
    CutoffPolynomialBound (fun R => rawIncrementLinearPolynomialConstant a ha R z q f) := by
  have hp (us) := cutoffPolynomial_rawPrefixTrace_family a ha
    (fun v R => rawIncrementDerivativeConstant a ha R v q f)
    (fun v => cutoffPolynomial_rawIncrementDerivative a ha v q f) z us
  exact (((hp _).add (hp _)).add (hp _)).add
    ((cutoffPolynomial_rawIncrementDerivative a ha z q f).mul (CutoffPolynomialBound.const _))

theorem cutoffExponential_rawIncrementLinearTrace (a : ℝ) (ha : 0 < a)
    (z : RawIncrementPowers) (q : ℝ≥0) (f : ℝ → ℂ) :
    CutoffExponentialBound (fullWeightExponent 0 / 8)
      (fun R => rawIncrementLinearTraceConstant a ha R z q f) := by
  have h₁ := (cutoffExponential_highXGain 0).mul_polynomial
    (cutoffPolynomial_rawIncrementLinear a ha z q f)
    (show 0 < fullWeightExponent 0 / 4 from div_pos (fullWeightExponent_pos 0) (by norm_num))
  rw [show fullWeightExponent 0 / 4 / 2 = fullWeightExponent 0 / 8 by ring] at h₁
  have h₂ := (cutoffExponential_rawProfileGain.const_mul
    ((q : ℝ) * rawConvexProfileTraceConstant a ha (z.val.advance fixedLowXRootPowers)
      ⟨fixedLowXRootPowers, 1, 0⟩ .damped)).mono
        (show fullWeightExponent 0 / 8 ≤ fullWeightExponent 0 / 4 by
          linarith only [fullWeightExponent_pos 0])
  simpa only [rawIncrementLinearTraceConstant, mul_comm] using h₁.add h₂

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem rawDampedNumerator_increment_linear_trace_bound {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf' : deriv f 0 = 0)
    (q : ℝ≥0) (hq : ∀ x, ‖deriv f x‖ ≤ q) (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R s : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (z : RawIncrementPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    let P := positionProjection Ω
    let A := rawConvexDampedNumerator Ω ha R τ hτ s
    let b := rawConvexReference (d := d) ha R s
    let M := (rawConvexSupportedSymbol (d := d) ha R s z.val).operator volume
    IsTraceClass (markedCyclicLinearTerm P A b M f) ∧
      ‖operatorTrace (markedCyclicLinearTerm P A b M f)‖ ≤
        rawIncrementLinearTraceConstant a ha R z q f * relativeHeatMass Ω hfinite := by
  let P := positionProjection Ω
  let A := rawConvexDampedNumerator Ω ha R τ hτ s
  let b := rawConvexReference (d := d) ha R s
  let m := rawConvexSupportedSymbol (d := d) ha R s z.val
  let M := m.operator volume
  let F := cfc (fun w : ℂ => deriv f w.re) b
  let C v := rawIncrementDerivativeConstant a ha R v q f
  let letter := rawConvexCoefficientLetter (d := d) ha hR hs hs1
  let U := rawConvexCoefficientOperator (d := d) ha R fixedLowXRootPowers s
  let L := U * dampedPositionOperator Ω τ hτ * U
  let D (us : List FixedProductPowers) :=
    P * (M * F) * projectionWord P (us.map letter) -
      P * (M * F * projectionFreeProduct (us.map letter)) * P
  have hD (us : List FixedProductPowers) : IsTraceClass (D us) ∧
      ‖operatorTrace (D us)‖ ≤ fixedProductMarkGain 0 .highX (2 * (R - 1)) *
        rawPrefixTraceBudget a ha R C z us * relativeHeatMass Ω hfinite := by
    have h := rawIncrementDerivativeWord_trace_bound hf hcomp hf' q hq Ω hfinite hpos hd
      ha hR hs hs1 z us
    exact ⟨h.1.sub h.2.1, by
      dsimp only [D]
      rw [operatorTrace_sub_traceClass h.1 h.2.1]
      exact h.2.2⟩
  have h₁ := hD [fixedLowXXRootPowers, fixedLowXRootPowers]
  have h₂ := hD [fixedLowXRootPowers, fixedLowXXRootPowers]
  have h₃ := hD [fixedLowXRootPowers, fixedLowXSquarePowers, fixedLowXRootPowers]
  have hcomm := rawReference_increment_derivative_commutator_control hf hcomp hf' q hq
    Ω hfinite hpos hd ha hR hs hs1 z
  have hL := rawConvexDamped_control Ω hfinite hpos hd ha R hs hs1 τ hτ
  let bs := rawConvexReferenceSymbol (d := d) ha R s
  let n := boundedSymbolRealTest bs (deriv f)
    (contDiff_infty_iff_deriv.mp hf).2.continuous.measurable q hq
  have hn : F = n.operator volume := by
    dsimp only [F, b]
    rw [← rawConvexReferenceSymbol_operator]
    exact boundedSymbolRealTest_cfc bs (deriv f) (contDiff_infty_iff_deriv.mp hf).2.continuous q hq
  have hfm : F * M = M * F := by
    rw [hn]
    exact boundedSymbol_operator_mul_comm volume _ _
  have hML : M * L = rawConvexProfileOperator Ω ha R s
      (z.val.advance fixedLowXRootPowers) ⟨fixedLowXRootPowers, 1, 0⟩ τ hτ .damped := by
    rw [rawConvexProfileOperator_damped_eq]
    dsimp only [M, m, L, U]
    rw [← rawConvexCoefficientOperator_symbol]
    simp only [← mul_assoc]
    rw [rawConvexSupportedSymbol_mul_letter]
  have hsingle : IsTraceClass (P * (M * F) * L) ∧
      ‖operatorTrace (P * (M * F) * L)‖ ≤
        Real.exp (-fullWeightExponent 0 * R / 4) *
          ((q : ℝ) * rawConvexProfileTraceConstant a ha (z.val.advance fixedLowXRootPowers)
            ⟨fixedLowXRootPowers, 1, 0⟩ .damped) * relativeHeatMass Ω hfinite := by
    have h := rawProfile_weighted_increment_trace Ω hfinite hpos hd ha hR hs hs1
      (z.val.advance fixedLowXRootPowers) ⟨fixedLowXRootPowers, 1, 0⟩ z.property τ hτ n
    have he : P * n.operator volume * (M * L) = P * (M * F) * L := by
      rw [← hn, ← mul_assoc, mul_assoc P F M, hfm]
    rw [← hML] at h
    exact ⟨he ▸ h.1, he ▸ h.2⟩
  have hcorner := projectionSandwich_singlePosition_trace_le (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (relativeHeatMass_nonneg Ω hfinite hpos hd)
    (mul_nonneg (fixedProductMarkGain_pos 0 .highX _).le
      (rawIncrementDerivativeConstant_nonneg ha hR z q f))
    hcomm.1 hcomm.2 hL.1 hL.2 hsingle.1 hsingle.2
  have h₄ : IsTraceClass (P * M * F * P * L * P) ∧
      ‖operatorTrace (P * M * F * P * L * P)‖ ≤
        (Real.exp (-fullWeightExponent 0 * R / 4) *
            ((q : ℝ) * rawConvexProfileTraceConstant a ha (z.val.advance fixedLowXRootPowers)
              ⟨fixedLowXRootPowers, 1, 0⟩ .damped) +
          fixedProductMarkGain 0 .highX (2 * (R - 1)) *
            (C z * rawConvexDampedConstant a ha)) * relativeHeatMass Ω hfinite := by
    refine ⟨by simpa only [P, M, m, F, b, L, U, mul_assoc] using hcorner.1, ?_⟩
    exact (show ‖operatorTrace (P * M * F * P * L * P)‖ ≤ _ from by
      simpa only [P, M, m, F, b, L, U, mul_assoc] using hcorner.2).trans_eq (by ring)
  have he : markedCyclicLinearTerm P A b M f =
      D [fixedLowXXRootPowers, fixedLowXRootPowers] +
        D [fixedLowXRootPowers, fixedLowXXRootPowers] -
          D [fixedLowXRootPowers, fixedLowXSquarePowers, fixedLowXRootPowers] +
            P * M * F * P * L * P := by
    simp only [D, List.map_cons, List.map_nil, projectionWord, projectionFreeProduct, mul_one,
      markedCyclicLinearTerm, A, b, F, rawConvexDampedNumerator, rawConvexReference,
      threeWeightNumerator, threeWeightReference, letter, rawConvexCoefficientLetter_operator,
      L, U, mul_add, mul_sub, add_mul, sub_mul, mul_assoc]
    noncomm_ring
  dsimp only
  rw [he]
  refine ⟨((h₁.1.add h₂.1).sub h₃.1).add h₄.1, ?_⟩
  rw [operatorTrace_add ((h₁.1.add h₂.1).sub h₃.1) h₄.1,
    operatorTrace_sub_traceClass (h₁.1.add h₂.1) h₃.1, operatorTrace_add h₁.1 h₂.1]
  exact ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans
      ((add_le_add (add_le_add (add_le_add h₁.2 h₂.2) h₃.2) h₄.2).trans_eq (by
        dsimp only [rawIncrementLinearTraceConstant, rawIncrementLinearPolynomialConstant, C]; ring))

def rawDerivativeLinearTraceConstant (a : ℝ) (ha : 0 < a)
    (R : ℝ) (q : ℝ≥0) (f : ℝ → ℂ) : ℝ :=
  4 * rawIncrementLinearTraceConstant a ha R rawDerivativeQuadraticPowers q f +
    3 * rawIncrementLinearTraceConstant a ha R rawDerivativeQuarticPowers q f

theorem rawDampedNumerator_derivative_linear_trace_bound {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf' : deriv f 0 = 0)
    (q : ℝ≥0) (hq : ∀ x, ‖deriv f x‖ ≤ q) (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R s : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) (τ : ℝ≥0) (hτ : 0 < τ) :
    let P := positionProjection Ω
    let A := rawConvexDampedNumerator Ω ha R τ hτ s
    let b := rawConvexReference (d := d) ha R s
    let M := (rawConvexDerivativeSymbol (d := d) ha R s).operator volume
    IsTraceClass (markedCyclicLinearTerm P A b M f) ∧
      ‖operatorTrace (markedCyclicLinearTerm P A b M f)‖ ≤
        rawDerivativeLinearTraceConstant a ha R q f * relativeHeatMass Ω hfinite := by
  have h₁ := rawDampedNumerator_increment_linear_trace_bound hf hcomp hf' q hq Ω hfinite hpos hd
    ha hR hs hs1 rawDerivativeQuadraticPowers τ hτ
  have h₂ := rawDampedNumerator_increment_linear_trace_bound hf hcomp hf' q hq Ω hfinite hpos hd
    ha hR hs hs1 rawDerivativeQuarticPowers τ hτ
  dsimp only [rawDerivativeQuadraticPowers] at h₁
  dsimp only [rawDerivativeQuarticPowers] at h₂
  dsimp only
  rw [rawConvexDerivativeSymbol, boundedSymbolSub_operator, boundedSymbolRealScale_operator,
    boundedSymbolRealScale_operator, markedCyclicLinearTerm_sub, markedCyclicLinearTerm_smul,
    markedCyclicLinearTerm_smul]
  simp only [Complex.ofReal_ofNat]
  refine ⟨(h₁.1.smul 4).sub (h₂.1.smul 3), ?_⟩
  rw [operatorTrace_sub_traceClass (h₁.1.smul 4) (h₂.1.smul 3),
    operatorTrace_smul h₁.1, operatorTrace_smul h₂.1]
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_mul, show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num,
    show ‖(3 : ℂ)‖ = (3 : ℝ) by norm_num]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁.2 (by norm_num : (0 : ℝ) ≤ 4))
    (mul_le_mul_of_nonneg_left h₂.2 (by norm_num : (0 : ℝ) ≤ 3))).trans_eq
      (by dsimp only [rawDerivativeLinearTraceConstant, rawDerivativeQuadraticPowers,
        rawDerivativeQuarticPowers]; ring)

theorem cutoffExponential_rawDerivativeLinearTrace (a : ℝ) (ha : 0 < a)
    (q : ℝ≥0) (f : ℝ → ℂ) :
    CutoffExponentialBound (fullWeightExponent 0 / 8)
      (fun R => rawDerivativeLinearTraceConstant a ha R q f) :=
  ((cutoffExponential_rawIncrementLinearTrace a ha _ q f).const_mul 4).add
    ((cutoffExponential_rawIncrementLinearTrace a ha _ q f).const_mul 3)

end HighDimensionalNeumannPolya
