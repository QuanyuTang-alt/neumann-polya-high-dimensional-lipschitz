module

public import HighDimensionalNeumannPolya.RawConvexHighXWords
public import HighDimensionalNeumannPolya.ConvexRootFactorization
public import HighDimensionalNeumannPolya.ConvexExponentialBudgets

/-!
The actual raw numerator defect with a high-shell root. The damping norm
uses its literal bound 2/tau; tau is fixed during radial-tail removal.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def rawHighXDefectPolynomialConstant (a : ℝ) (ha : 0 < a)
    (R : ℝ) (z : ConvexRetainedPowers) (τ : ℝ≥0) : ℝ :=
  rawHighXOpenBudget a ha R z [fixedLowXXRootPowers] fixedLowXRootPowers +
    rawHighXOpenBudget a ha R z [fixedLowXRootPowers] fixedLowXXRootPowers +
    rawHighXOpenBudget a ha R z [fixedLowXRootPowers, fixedLowXSquarePowers] fixedLowXRootPowers +
    rawHighXCommutatorConstant a ha z * rawDampedCoefficientNormBound R τ

theorem rawHighXDefectPolynomialConstant_nonneg {a R : ℝ} (ha : 0 < a)
    (hR : 0 ≤ R) (z : ConvexRetainedPowers) (τ : ℝ≥0) :
    0 ≤ rawHighXDefectPolynomialConstant a ha R z τ :=
  add_nonneg (add_nonneg (add_nonneg
    (rawHighXOpenBudget_nonneg ha hR z _ _) (rawHighXOpenBudget_nonneg ha hR z _ _))
    (rawHighXOpenBudget_nonneg ha hR z _ _))
    (mul_nonneg (Real.sqrt_nonneg _) (rawDampedCoefficientNormBound_nonneg hR τ))

theorem cutoffPolynomial_rawHighXDefect (a : ℝ) (ha : 0 < a)
    (z : ConvexRetainedPowers) (τ : ℝ≥0) :
    CutoffPolynomialBound (fun R => rawHighXDefectPolynomialConstant a ha R z τ) :=
  (((cutoffPolynomial_rawHighXOpen a ha z _ _).add
    (cutoffPolynomial_rawHighXOpen a ha z _ _)).add
    (cutoffPolynomial_rawHighXOpen a ha z _ _)).add
    ((CutoffPolynomialBound.const _).mul (cutoffPolynomial_rawDampedCoefficientNorm τ))

def rawHighXDefectConstant (a : ℝ) (ha : 0 < a)
    (R H : ℝ) (z : ConvexRetainedPowers) (τ : ℝ≥0) : ℝ :=
  fixedProductMarkGain 0 .highX H * rawHighXDefectPolynomialConstant a ha R z τ +
    Real.sqrt (fixedProductMarkGain 0 .highX H) *
      Real.sqrt (rawHighXProfileSquareConstant a ha (z.advance fixedLowXRootPowers)
        ⟨fixedLowXRootPowers, 1, 0⟩)

theorem rawHighXDefectConstant_nonneg {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R)
    (H : ℝ) (z : ConvexRetainedPowers) (τ : ℝ≥0) :
    0 ≤ rawHighXDefectConstant a ha R H z τ :=
  add_nonneg (mul_nonneg (fixedProductMarkGain_pos 0 .highX H).le
    (rawHighXDefectPolynomialConstant_nonneg ha hR z τ))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem cutoffExponential_rawHighXDefect (a : ℝ) (ha : 0 < a)
    (z : ConvexRetainedPowers) (τ : ℝ≥0) :
    CutoffExponentialBound (fullWeightExponent 0 / 16)
      (fun R => rawHighXDefectConstant a ha R (2 * (R - 1)) z τ) := by
  have hη : 0 < fullWeightExponent 0 / 8 := div_pos (fullWeightExponent_pos 0) (by norm_num)
  have hg := (cutoffExponential_highXGain 0).mono
    (show fullWeightExponent 0 / 8 ≤ fullWeightExponent 0 / 4 by
      linarith only [fullWeightExponent_pos 0])
  have h₁ := hg.mul_polynomial (cutoffPolynomial_rawHighXDefect a ha z τ) hη
  have h₂ := (cutoffExponential_highXRootGain 0).mul_polynomial
    (CutoffPolynomialBound.const (Real.sqrt (rawHighXProfileSquareConstant a ha
      (z.advance fixedLowXRootPowers) ⟨fixedLowXRootPowers, 1, 0⟩))) hη
  rw [show fullWeightExponent 0 / 8 / 2 = fullWeightExponent 0 / 16 by ring] at h₁ h₂
  exact h₁.add h₂

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem rawDampedNumerator_highXDefect_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R s : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (H : ℝ) (z : ConvexRetainedPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    let P := positionProjection Ω
    let A := rawConvexDampedNumerator Ω ha R τ hτ s
    let b := rawConvexReference (d := d) ha R s
    let M := (rawHighXSymbol (d := d) ha R s H z).operator volume
    IsHilbertSchmidt ((A * P - P * b) * M) ∧
      hilbertSchmidtNorm ((A * P - P * b) * M) ≤
        rawHighXDefectConstant a ha R H z τ * Real.sqrt (relativeHeatMass Ω hfinite) := by
  let P := positionProjection Ω
  let A := rawConvexDampedNumerator Ω ha R τ hτ s
  let b := rawConvexReference (d := d) ha R s
  let letter := rawConvexCoefficientLetter (d := d) ha hR hs hs1
  let M (z : ConvexRetainedPowers) := (rawHighXSymbol (d := d) ha R s H z).operator volume
  let U := rawConvexCoefficientOperator (d := d) ha R fixedLowXRootPowers s
  let L := U * dampedPositionOperator Ω τ hτ * U
  let final (us : List FixedProductPowers) (v : FixedProductPowers) :=
    (us.foldl ConvexRetainedPowers.advance z).advance v
  let D (us : List FixedProductPowers) (v : FixedProductPowers) :=
    M z * projectionWord P (us.map letter) * (letter v).operator - M (final us v) * P
  have hm (z : ConvexRetainedPowers) (u : FixedProductPowers) :
      M (z.advance u) = M z * (letter u).operator := by
    dsimp only [M]
    rw [rawConvexCoefficientLetter_operator, ← rawConvexCoefficientOperator_symbol]
    exact (rawHighXSymbol_mul_letter ha R s H z u).symm
  have hword (us : List FixedProductPowers) (v : FixedProductPowers) :
      IsHilbertSchmidt (D us v) ∧ hilbertSchmidtNorm (D us v) ≤
        fixedProductMarkGain 0 .highX H * rawHighXOpenBudget a ha R z us v *
          Real.sqrt (relativeHeatMass Ω hfinite) :=
    rawHighX_openWord_control Ω hfinite hpos hd ha hR hs hs1 H z us v
  have h₁ := hword [fixedLowXXRootPowers] fixedLowXRootPowers
  have h₂ := hword [fixedLowXRootPowers] fixedLowXXRootPowers
  have h₃ := hword [fixedLowXRootPowers, fixedLowXSquarePowers] fixedLowXRootPowers
  have hcomm := rawHighX_commutator_control Ω hfinite hpos hd ha R H hs hs1 z
  have hML := rawHighXProfile_hilbertSchmidt_control Ω hfinite hpos hd ha R H hs hs1
    (z.advance fixedLowXRootPowers) ⟨fixedLowXRootPowers, 1, 0⟩ τ hτ
  have heML : rawHighXProfileOperator Ω ha R s H (z.advance fixedLowXRootPowers)
      ⟨fixedLowXRootPowers, 1, 0⟩ τ hτ = M z * L := by
    rw [rawHighXProfileOperator_eq, ← rawHighXSymbol_mul_letter]
    rw [rawConvexCoefficientOperator_symbol]
    simp only [M, L, U, mul_assoc]
  dsimp only at hML
  rw [heML] at hML
  have heLP : M z * P * L = (M z * P - P * M z) * L + P * (M z * L) := by
    simp only [sub_mul, mul_assoc, sub_add_cancel]
  have hLP : IsHilbertSchmidt (M z * P * L) := by
    rw [heLP]
    exact (hcomm.1.comp_right L).add (hML.1.comp_left P)
  have hnLP : hilbertSchmidtNorm (M z * P * L) ≤
      (fixedProductMarkGain 0 .highX H * rawHighXCommutatorConstant a ha z *
          rawDampedCoefficientNormBound R τ +
        Real.sqrt (fixedProductMarkGain 0 .highX H) *
          Real.sqrt (rawHighXProfileSquareConstant a ha (z.advance fixedLowXRootPowers)
            ⟨fixedLowXRootPowers, 1, 0⟩)) * Real.sqrt (relativeHeatMass Ω hfinite) := by
    rw [heLP]
    apply (hilbertSchmidtNorm_add_le (hcomm.1.comp_right L) (hML.1.comp_left P)).trans
    have hn₁ := (hilbertSchmidtNorm_comp_right_le hcomm.1 L).trans (mul_le_mul
      (norm_rawDampedCoefficient_le Ω ha hR hs hs1 τ hτ) hcomm.2 (hilbertSchmidtNorm_nonneg _)
      (rawDampedCoefficientNormBound_nonneg hR τ))
    have hn₂ := (hilbertSchmidtNorm_mul_contraction_left hML.1 (norm_positionProjection_le Ω)).trans hML.2
    exact (add_le_add hn₁ hn₂).trans_eq (by ring)
  have he : M z * (P * A - b * P) =
      D [fixedLowXXRootPowers] fixedLowXRootPowers +
        D [fixedLowXRootPowers] fixedLowXXRootPowers -
          D [fixedLowXRootPowers, fixedLowXSquarePowers] fixedLowXRootPowers + M z * P * L := by
    simp only [D, final, List.foldl_cons, List.foldl_nil, hm, List.map_cons, List.map_nil,
      projectionWord, mul_assoc]
    dsimp only [A, b, rawConvexDampedNumerator, rawConvexReference,
      threeWeightNumerator, threeWeightReference, letter, L, U]
    simp only [rawConvexCoefficientLetter_operator, mul_add, mul_sub, add_mul, sub_mul, mul_assoc]
    noncomm_ring
  have hleft : IsHilbertSchmidt (M z * (P * A - b * P)) := by
    rw [he]
    exact ((h₁.1.add h₂.1).sub h₃.1).add hLP
  have hnleft : hilbertSchmidtNorm (M z * (P * A - b * P)) ≤
      rawHighXDefectConstant a ha R H z τ * Real.sqrt (relativeHeatMass Ω hfinite) := by
    rw [he]
    apply ((hilbertSchmidtNorm_add_le ((h₁.1.add h₂.1).sub h₃.1) hLP).trans
      (add_le_add ((hilbertSchmidtNorm_sub_le (h₁.1.add h₂.1) h₃.1).trans
        (add_le_add (hilbertSchmidtNorm_add_le h₁.1 h₂.1) le_rfl)) le_rfl)).trans
    exact (add_le_add (add_le_add (add_le_add h₁.2 h₂.2) h₃.2) hnLP).trans_eq (by
      unfold rawHighXDefectConstant rawHighXDefectPolynomialConstant
      ring)
  have hsM : IsSelfAdjoint (M z) :=
    BoundedSymbol.operator_selfAdjoint _ volume (fun _ => Complex.conj_ofReal _)
  have hsA : IsSelfAdjoint A := rawConvexDampedNumerator_selfAdjoint Ω ha R τ hτ s
  have hsb : IsSelfAdjoint b := rawConvexReference_selfAdjoint ha R s
  have hsP : IsSelfAdjoint P := positionProjection_selfAdjoint Ω
  have hadj : ((A * P - P * b) * M z).adjoint = M z * (P * A - b * P) := by
    change ((A.comp P - P.comp b).comp (M z)).adjoint = _
    simp only [ContinuousLinearMap.adjoint_comp, map_sub,
      hsM.adjoint_eq, hsA.adjoint_eq, hsb.adjoint_eq, hsP.adjoint_eq]
    rfl
  dsimp only
  refine ⟨?_, ?_⟩
  · simpa only [← hadj, ContinuousLinearMap.adjoint_adjoint] using hleft.adjoint
  · simpa only [← hadj, hilbertSchmidtNorm_adjoint] using hnleft

theorem rawHighXRootSymbol_factor {a : ℝ} (ha : 0 < a) (R s H : ℝ)
    (haH : a ≤ H / 2 + 1) (m : BoundedSymbol (Point d))
    (hx : ∀ ξ, shellX d 0 ξ < H / 2 + 1 → m.symbol ξ = 0) :
    (boundedSymbolSquareRoot m).operator volume =
      (rawHighXSymbol ha R s H convexHighXRootPowers).operator volume *
        (boundedSymbolRootQuotient m (shellX d 0) (continuous_shellX d 0).measurable a ha).operator volume := by
  rw [← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  dsimp only [boundedSymbolMul]
  rw [rawHighXSymbol_value, rawPhysicalConvexProduct_symbol]
  simp only [convexHighXRootPowers, Nat.zero_add, pow_zero, pow_one, one_mul, mul_one]
  by_cases hξ : shellX d 0 ξ < H / 2 + 1
  · simp only [boundedSymbolSquareRoot, boundedSymbolRootQuotient, hx ξ hξ,
      Complex.zero_re, Real.sqrt_zero, zero_div, Complex.ofReal_zero, mul_zero]
  · have hxH : H / 2 + 1 ≤ shellX d 0 ξ := le_of_not_gt hξ
    have hax := haH.trans hxH
    have hxpos := ha.trans_le hax
    have hmark : Real.smoothTransition (shellX d 0 ξ - H / 2) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith only [hxH])
    simp only [boundedSymbolSquareRoot, boundedSymbolRootQuotient,
      FrozenTrial.cutoffRoot_eq_sqrt ha hax, hmark, max_eq_right hax, mul_one,
      ← Complex.ofReal_mul]
    congr 1
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hxpos).ne']

theorem rawDampedNumerator_highXRootWeight_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R s H : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) (haH : a ≤ H / 2 + 1)
    (τ : ℝ≥0) (hτ : 0 < τ) (m : BoundedSymbol (Point d))
    (hx : ∀ ξ, shellX d 0 ξ < H / 2 + 1 → m.symbol ξ = 0) :
    let P := positionProjection Ω
    let A := rawConvexDampedNumerator Ω ha R τ hτ s
    let b := rawConvexReference (d := d) ha R s
    let W := (boundedSymbolSquareRoot m).operator volume
    IsHilbertSchmidt ((A * P - P * b) * W) ∧
      hilbertSchmidtNorm ((A * P - P * b) * W) ≤
        (Real.sqrt m.bound / Real.sqrt a) * rawHighXDefectConstant a ha R H convexHighXRootPowers τ *
          Real.sqrt (relativeHeatMass Ω hfinite) := by
  dsimp only
  rw [rawHighXRootSymbol_factor ha R s H haH m hx, ← mul_assoc]
  have hm := rawDampedNumerator_highXDefect_control Ω hfinite hpos hd ha hR hs hs1 H
    convexHighXRootPowers τ hτ
  have hn := boundedSymbolRootQuotient_norm_le volume m (shellX d 0) (continuous_shellX d 0).measurable ha
  refine ⟨hm.1.comp_right _, ?_⟩
  exact (hilbertSchmidtNorm_comp_right_le hm.1 _).trans
    ((mul_le_mul hn hm.2 (hilbertSchmidtNorm_nonneg _)
      (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans_eq (by ring))

end HighDimensionalNeumannPolya
