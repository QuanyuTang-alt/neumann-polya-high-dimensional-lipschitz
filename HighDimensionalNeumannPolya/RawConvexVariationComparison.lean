module

public import HighDimensionalNeumannPolya.RawConvexIncrementWords
public import HighDimensionalNeumannPolya.ConvexExponentialBudgets

/-!
The literal raw numerator variation differs from the literal free
variation by an exponentially small Hilbert--Schmidt defect. The proof
keeps both damped terms and all seven pure derivative words.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def rawVariationPolynomialConstant (a : ℝ) (ha : 0 < a) (R : ℝ) : ℝ :=
  let u := fixedLowXRootPowers
  let v := fixedLowXXRootPowers
  let k := fixedLowXSquarePowers
  let C := rawIncrementCommutatorConstant a ha
  let D w := rawIncrementOpenBudget a ha R (rawIncrementPowers w)
  let b := rawCoefficientNormBound (2 * R) u
  2 * D v [] u + C ((rawIncrementPowers v).advance u) +
    2 * D u [] v + C ((rawIncrementPowers u).advance v) +
    2 * D u [k] u + C (((rawIncrementPowers u).advance k).advance u) +
    b ^ 2 * C (rawIncrementPowers k) + b * D k [] u

def rawVariationDefectConstant (a : ℝ) (ha : 0 < a) (R : ℝ) : ℝ :=
  fixedProductMarkGain 0 .highX (2 * (R - 1)) * rawVariationPolynomialConstant a ha R +
    Real.sqrt (Real.exp (-fullWeightExponent 0 * R / 4)) *
      (2 * rawIncrementDampedConstant a ha fixedLowXRootPowers fixedLowXRootPowers)

theorem cutoffPolynomial_rawVariation (a : ℝ) (ha : 0 < a) :
    CutoffPolynomialBound (rawVariationPolynomialConstant a ha) := by
  have hD (w us v) := cutoffPolynomial_rawIncrementOpen a ha (rawIncrementPowers w) us v
  have hC (z) := CutoffPolynomialBound.const (rawIncrementCommutatorConstant a ha z)
  have hb := (cutoffPolynomial_rawCoefficientNormBound fixedLowXRootPowers).double
  exact ((((((((CutoffPolynomialBound.const 2).mul (hD _ _ _)).add (hC _)).add
    ((CutoffPolynomialBound.const 2).mul (hD _ _ _))).add (hC _)).add
    ((CutoffPolynomialBound.const 2).mul (hD _ _ _))).add (hC _)).add
    ((hb.pow 2).mul (hC _))).add (hb.mul (hD _ _ _))

theorem cutoffExponential_rawProfileRootGain :
    CutoffExponentialBound (fullWeightExponent 0 / 8)
      (fun R => Real.sqrt (Real.exp (-fullWeightExponent 0 * R / 4))) := by
  refine ⟨1, by norm_num, fun R _ => le_of_eq ?_⟩
  rw [abs_of_nonneg (Real.sqrt_nonneg _), real_sqrt_exp_half, one_mul]
  congr 1
  ring

theorem cutoffExponential_rawVariation (a : ℝ) (ha : 0 < a) :
    CutoffExponentialBound (fullWeightExponent 0 / 16) (rawVariationDefectConstant a ha) := by
  have hη : 0 < fullWeightExponent 0 / 8 := div_pos (fullWeightExponent_pos 0) (by norm_num)
  have hg := (cutoffExponential_highXGain 0).mono
    (show fullWeightExponent 0 / 8 ≤ fullWeightExponent 0 / 4 by
      linarith only [fullWeightExponent_pos 0])
  have h₁ := hg.mul_polynomial (cutoffPolynomial_rawVariation a ha) hη
  have h₂ := cutoffExponential_rawProfileRootGain.mul_polynomial
    (CutoffPolynomialBound.const
      (2 * rawIncrementDampedConstant a ha fixedLowXRootPowers fixedLowXRootPowers)) hη
  rw [show fullWeightExponent 0 / 8 / 2 = fullWeightExponent 0 / 16 by ring] at h₁ h₂
  exact h₁.add h₂

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem rawConvexNumeratorVariation_defect_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R s : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) (τ : ℝ≥0) (hτ : 0 < τ) :
    let P := positionProjection Ω
    let A' := rawConvexNumeratorVariation Ω ha R τ hτ s
    let b' := (rawConvexDerivativeSymbol (d := d) ha R s).operator volume
    IsHilbertSchmidt (A' - b' * P) ∧
      hilbertSchmidtNorm (A' - b' * P) ≤
        rawVariationDefectConstant a ha R * Real.sqrt (relativeHeatMass Ω hfinite) := by
  let P := positionProjection Ω
  let S := dampedPositionOperator Ω τ hτ
  let W (w : FixedProductPowers) := rawConvexCoefficientOperator (d := d) ha R w s
  let D (w : FixedProductPowers) := rawConvexIncrementOperator (d := d) ha R w
  let U := W fixedLowXRootPowers
  let V := W fixedLowXXRootPowers
  let K := W fixedLowXSquarePowers
  let U' := D fixedLowXRootPowers
  let V' := D fixedLowXXRootPowers
  let K' := D fixedLowXSquarePowers
  let C₁ := V' * U
  let C₂ := U' * V
  let C₃ := U' * K * U
  let C₄ := U * K' * U
  let b := rawCoefficientNormBound (2 * R) fixedLowXRootPowers
  have hnU : ‖U‖ ≤ b := rawConvexCoefficientOperator_norm_le ha hR hs hs1 _
  have hsu : IsSelfAdjoint U := rawConvexCoefficientOperator_selfAdjoint ha R s _
  have hsv : IsSelfAdjoint V := rawConvexCoefficientOperator_selfAdjoint ha R s _
  have hsk : IsSelfAdjoint K := rawConvexCoefficientOperator_selfAdjoint ha R s _
  have hsu' : IsSelfAdjoint U' := rawConvexIncrementOperator_selfAdjoint ha R _
  have hsv' : IsSelfAdjoint V' := rawConvexIncrementOperator_selfAdjoint ha R _
  have hsP : IsSelfAdjoint P := positionProjection_selfAdjoint Ω
  have hsS : IsSelfAdjoint S := dampedPositionOperator_selfAdjoint Ω hτ
  have hc (v u : FixedProductPowers) : W v * D u = D u * W v := by
    dsimp only [W, D]
    rw [← rawConvexCoefficientOperator_symbol ha R s v,
      ← rawConvexIncrementOperator_symbol ha R s u]
    exact boundedSymbol_operator_mul_comm volume _ _
  have hw (v u : FixedProductPowers) : W v * W u = W u * W v := by
    dsimp only [W]
    rw [← rawConvexCoefficientOperator_symbol ha R s v,
      ← rawConvexCoefficientOperator_symbol ha R s u]
    exact boundedSymbol_operator_mul_comm volume _ _
  have htriple : U * K * U' = U' * K * U := by
    change W fixedLowXRootPowers * W fixedLowXSquarePowers * D fixedLowXRootPowers =
      D fixedLowXRootPowers * W fixedLowXSquarePowers * W fixedLowXRootPowers
    rw [mul_assoc, hc, ← mul_assoc, hc, mul_assoc, hw, ← mul_assoc]
  have hopen := rawIncrementOperator_openWord_control Ω hfinite hpos hd ha hR hs hs1
  have hfree := rawIncrementOperator_freeWord_control Ω hfinite hpos hd ha hR hs hs1
  have h₁ := hopen fixedLowXXRootPowers [] fixedLowXRootPowers
  have h₂ := hopen fixedLowXRootPowers [] fixedLowXXRootPowers
  have h₃ := hopen fixedLowXRootPowers [fixedLowXSquarePowers] fixedLowXRootPowers
  simp only [List.map_nil, List.map_cons, projectionWord, projectionFreeProduct, mul_one,
    rawConvexCoefficientLetter_operator, ← mul_assoc] at h₁ h₂ h₃
  have hc₁ := hfree fixedLowXXRootPowers [] fixedLowXRootPowers
  have hc₂ := hfree fixedLowXRootPowers [] fixedLowXXRootPowers
  have hc₃ := hfree fixedLowXRootPowers [fixedLowXSquarePowers] fixedLowXRootPowers
  simp only [List.map_nil, List.map_cons, projectionFreeProduct, mul_one,
    rawConvexCoefficientLetter_operator] at hc₁ hc₂ hc₃
  have h₁' := adjoint_openDefect_control hsP hc₁.1 h₁ hc₁.2
  have h₂' := adjoint_openDefect_control hsP hc₂.1 h₂ hc₂.2
  have h₃' := adjoint_openDefect_control hsP hc₃.1 h₃ hc₃.2
  have hadj₁ : (V' * P * U).adjoint = U * P * V' := by
    change ((V'.comp P).comp U).adjoint = _
    simp only [ContinuousLinearMap.adjoint_comp, hsu.adjoint_eq, hsv'.adjoint_eq, hsP.adjoint_eq]
    rfl
  have hadj₂ : (U' * P * V).adjoint = V * P * U' := by
    change ((U'.comp P).comp V).adjoint = _
    simp only [ContinuousLinearMap.adjoint_comp, hsv.adjoint_eq, hsu'.adjoint_eq, hsP.adjoint_eq]
    rfl
  have hadj₃ : (U' * P * K * P * U).adjoint = U * P * K * P * U' := by
    change ((((U'.comp P).comp K).comp P).comp U).adjoint = _
    simp only [ContinuousLinearMap.adjoint_comp, hsu.adjoint_eq, hsu'.adjoint_eq,
      hsP.adjoint_eq, hsk.adjoint_eq]
    rfl
  change IsHilbertSchmidt ((V' * P * U).adjoint - C₁ * P) ∧ _ at h₁'
  change IsHilbertSchmidt ((U' * P * V).adjoint - C₂ * P) ∧ _ at h₂'
  change IsHilbertSchmidt ((U' * P * K * P * U).adjoint - C₃ * P) ∧ _ at h₃'
  rw [hadj₁] at h₁'
  rw [hadj₂] at h₂'
  rw [hadj₃] at h₃'
  have hcK := rawIncrement_commutator_control Ω hfinite hpos hd ha hR hs hs1
    (rawIncrementPowers fixedLowXSquarePowers)
  dsimp only [rawIncrementPowers] at hcK
  rw [rawConvexIncrementOperator_symbol] at hcK
  have hKopen := hopen fixedLowXSquarePowers [] fixedLowXRootPowers
  simp only [List.map_nil, projectionWord, projectionFreeProduct, mul_one,
    rawConvexCoefficientLetter_operator] at hKopen
  have h₄ := middleFactor_openDefect_control (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (rawCoefficientNormBound_pos (by positivity) _).le hnU hcK hKopen
  have hL := rawIncrementOperator_damped_control Ω hfinite hpos hd ha hR hs hs1
    fixedLowXRootPowers fixedLowXRootPowers τ hτ
  change IsHilbertSchmidt (U' * S * U) ∧ _ at hL
  have heL : (U' * S * U).adjoint = U * S * U' := by
    change ((U'.comp S).comp U).adjoint = _
    simp only [ContinuousLinearMap.adjoint_comp, hsu.adjoint_eq, hsu'.adjoint_eq, hsS.adjoint_eq]
    rfl
  have hL' : IsHilbertSchmidt (U * S * U') ∧ hilbertSchmidtNorm (U * S * U') ≤
      Real.sqrt (Real.exp (-fullWeightExponent 0 * R / 4)) *
        rawIncrementDampedConstant a ha fixedLowXRootPowers fixedLowXRootPowers *
          Real.sqrt (relativeHeatMass Ω hfinite) := by
    refine ⟨by simpa only [heL] using hL.1.adjoint, ?_⟩
    simpa only [← heL, hilbertSchmidtNorm_adjoint] using hL.2
  have hsum := hilbertSchmidt_relative_add
    (hilbertSchmidt_relative_sub
      (hilbertSchmidt_relative_add (hilbertSchmidt_relative_add h₁ h₁')
        (hilbertSchmidt_relative_add h₂ h₂'))
      (hilbertSchmidt_relative_add (hilbertSchmidt_relative_add h₃ h₃') h₄))
    (hilbertSchmidt_relative_add hL hL')
  have href : threeWeightReferenceVariation U V K U' V' K' =
      C₁ + C₁ + C₂ + C₂ - (C₃ + C₃ + C₄) := by
    dsimp only [threeWeightReferenceVariation, C₁, C₂, C₃, C₄]
    rw [show U * V' = V' * U from hc _ _, show V * U' = U' * V from hc _ _, htriple]
    abel
  have he : rawConvexNumeratorVariation Ω ha R τ hτ s -
      (rawConvexDerivativeSymbol ha R s).operator volume * P =
      ((V' * P * U - C₁ * P) + (U * P * V' - C₁ * P) +
        ((U' * P * V - C₂ * P) + (V * P * U' - C₂ * P))) -
      ((U' * P * K * P * U - C₃ * P) + (U * P * K * P * U' - C₃ * P) +
        (U * P * K' * P * U - C₄ * P)) + (U' * S * U + U * S * U') := by
    rw [← rawConvexReferenceVariation_eq_derivativeSymbol ha R s]
    change threeWeightDampedVariation P S U V K U' V' K' -
      threeWeightReferenceVariation U V K U' V' K' * P = _
    rw [href]
    dsimp only [threeWeightDampedVariation]
    noncomm_ring
  dsimp only
  rw [he]
  refine ⟨hsum.1, hsum.2.trans_eq ?_⟩
  dsimp only [rawVariationDefectConstant, rawVariationPolynomialConstant, b,
    rawIncrementPowers]
  simp only [List.foldl_nil, List.foldl_cons]
  ring

end HighDimensionalNeumannPolya
