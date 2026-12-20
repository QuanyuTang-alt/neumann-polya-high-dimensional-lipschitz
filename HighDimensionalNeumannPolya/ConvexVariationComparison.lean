module

public import HighDimensionalNeumannPolya.ConvexIncrementBounds
public import HighDimensionalNeumannPolya.VariationDefects

/-!
The actual derivative of the damped numerator differs from the actual
free derivative followed by the position projection by a Hilbert--Schmidt
operator. Every contribution retains the high-factor gain.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def convexVariationPolynomialConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T R : ℝ) : ℝ :=
  let u := fixedLowXRootPowers
  let v := fixedLowXXRootPowers
  let k := fixedLowXSquarePowers
  let C := convexRetainedMarkedCommutatorConstant ε a ha δ T .highX
  let D := convexIncrementOpenBudget ε a ha δ T R
  let b := fixedProductLowXBound δ (2 * R) u
  2 * D v [] u + C ((convexIncrementPowers v).advance u) +
    2 * D u [] v + C ((convexIncrementPowers u).advance v) +
    2 * D u [k] u + C (((convexIncrementPowers u).advance k).advance u) +
    b ^ 2 * C (convexIncrementPowers k) + b * D k [] u

def convexVariationDefectConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T R : ℝ) : ℝ :=
  fixedProductMarkGain ε .highX (2 * (R - 1)) *
    convexVariationPolynomialConstant ε a ha δ T R +
    Real.sqrt (fixedProductMarkGain ε .highX (2 * (R - 1))) *
      (2 * convexIncrementDampedConstant ε a ha δ T fixedLowXRootPowers fixedLowXRootPowers)

variable {d : ℕ}

set_option maxHeartbeats 800000 in
theorem convexNumeratorVariation_defect_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 1 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    let hR0 : 0 ≤ R := (by linarith)
    let P := positionProjection Ω
    let A' := convexNumeratorVariation Ω ε a ha δ t l R hδ hδt hl hR0 r hr τ hτ s
    let b' := (convexDerivativeSymbol ε a ha δ t l R s hδ hδt hl hR0 hs hs1 r hr).operator volume
    IsHilbertSchmidt (A' - b' * P) ∧
      hilbertSchmidtNorm (A' - b' * P) ≤ convexVariationDefectConstant ε a ha δ T R *
        Real.sqrt (relativeHeatMass Ω hfinite) := by
  have hR0 : 0 ≤ R := by linarith
  have ht : 0 < t := hδ.trans_le hδt
  have hp0 : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht.le]
    have hp' := hp
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)] at hp'
    linarith only [hp', sq_nonneg (ε : ℝ)]
  let P := positionProjection Ω
  let S := dampedPositionOperator Ω τ hτ
  let W (w : FixedProductPowers) := convexLowXOperator ε a ha δ t l R hδ hδt hl hR0 r hr w s
  let D (w : FixedProductPowers) := convexLowXIncrementOperator ε a ha δ t l R hδ hδt hl hR0 r hr w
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
  let b := fixedProductLowXBound δ (2 * R) fixedLowXRootPowers
  have hnU : ‖U‖ ≤ b := by
    rw [show U = (convexRetainedSymbol ε a ha δ t l R s hδ hδt hl hR0 hs hs1 r hr
      ⟨fixedLowXRootPowers, 1, 0⟩ (by norm_num)).operator volume from
        (convexLowXOperator_symbol ε ha hδ hδt hl hR0 hs hs1 r hr _).symm]
    exact convexRetainedSymbol_norm_le ε ha hδ hδt hl hR0 hs hs1 r hr _ (by norm_num)
  have hsu : IsSelfAdjoint U := convexLowXOperator_selfAdjoint ε ha hδ hδt hl hR0 r hr _ s
  have hsv : IsSelfAdjoint V := convexLowXOperator_selfAdjoint ε ha hδ hδt hl hR0 r hr _ s
  have hsk : IsSelfAdjoint K := convexLowXOperator_selfAdjoint ε ha hδ hδt hl hR0 r hr _ s
  have hsu' : IsSelfAdjoint U' := convexLowXIncrementOperator_selfAdjoint ε ha hδ hδt hl hR0 r hr _
  have hsv' : IsSelfAdjoint V' := convexLowXIncrementOperator_selfAdjoint ε ha hδ hδt hl hR0 r hr _
  have hsP : IsSelfAdjoint P := positionProjection_selfAdjoint Ω
  have hsS : IsSelfAdjoint S := dampedPositionOperator_selfAdjoint Ω hτ
  have hc (v u : FixedProductPowers) : W v * D u = D u * W v := by
    dsimp only [W, D]
    rw [← convexLowXOperator_symbol ε ha hδ hδt hl hR0 hs hs1 r hr v,
      ← convexLowXIncrementOperator_symbol ε ha hδ hδt hl hR0 hs hs1 r hr u]
    exact boundedSymbol_operator_mul_comm volume _ _
  have hw (v u : FixedProductPowers) : W v * W u = W u * W v := by
    dsimp only [W]
    rw [← convexLowXOperator_symbol ε ha hδ hδt hl hR0 hs hs1 r hr v,
      ← convexLowXOperator_symbol ε ha hδ hδt hl hR0 hs hs1 r hr u]
    exact boundedSymbol_operator_mul_comm volume _ _
  have htriple : U * K * U' = U' * K * U := by
    change W fixedLowXRootPowers * W fixedLowXSquarePowers * D fixedLowXRootPowers =
      D fixedLowXRootPowers * W fixedLowXSquarePowers * W fixedLowXRootPowers
    rw [mul_assoc, hc, ← mul_assoc, hc, mul_assoc, hw, ← mul_assoc]
  have hopen := convexLowXIncrement_openWord_control Ω hfinite hpos hd ε ha hδ hδt htT hl hl2
    hR hs hs1 hp0 r hr
  have hfree := convexLowXIncrement_freeWord_control Ω hfinite hpos hd ε ha hδ hδt htT hl hl2
    hR hs hs1 hp0 r hr
  have h₁ : IsHilbertSchmidt (V' * P * U - C₁ * P) ∧
      hilbertSchmidtNorm (V' * P * U - C₁ * P) ≤
        fixedProductMarkGain ε .highX (2 * (R - 1)) *
          convexIncrementOpenBudget ε a ha δ T R fixedLowXXRootPowers [] fixedLowXRootPowers *
            Real.sqrt (relativeHeatMass Ω hfinite) := by
    simpa only [List.map_nil, projectionWord, projectionFreeProduct, mul_one,
      convexLowXLetter, symbolProjectionLetter, convexLowXOperator_symbol] using
        hopen fixedLowXXRootPowers [] fixedLowXRootPowers
  have h₂ : IsHilbertSchmidt (U' * P * V - C₂ * P) ∧
      hilbertSchmidtNorm (U' * P * V - C₂ * P) ≤
        fixedProductMarkGain ε .highX (2 * (R - 1)) *
          convexIncrementOpenBudget ε a ha δ T R fixedLowXRootPowers [] fixedLowXXRootPowers *
            Real.sqrt (relativeHeatMass Ω hfinite) := by
    simpa only [List.map_nil, projectionWord, projectionFreeProduct, mul_one,
      convexLowXLetter, symbolProjectionLetter, convexLowXOperator_symbol] using
        hopen fixedLowXRootPowers [] fixedLowXXRootPowers
  have h₃ : IsHilbertSchmidt (U' * P * K * P * U - C₃ * P) ∧
      hilbertSchmidtNorm (U' * P * K * P * U - C₃ * P) ≤
        fixedProductMarkGain ε .highX (2 * (R - 1)) *
          convexIncrementOpenBudget ε a ha δ T R fixedLowXRootPowers [fixedLowXSquarePowers]
            fixedLowXRootPowers * Real.sqrt (relativeHeatMass Ω hfinite) := by
    simpa only [List.map_cons, List.map_nil, projectionWord, projectionFreeProduct, mul_one,
      convexLowXLetter, symbolProjectionLetter, convexLowXOperator_symbol, C₃, mul_assoc] using
        hopen fixedLowXRootPowers [fixedLowXSquarePowers] fixedLowXRootPowers
  have hc₁ := hfree fixedLowXXRootPowers [] fixedLowXRootPowers
  have hc₂ := hfree fixedLowXRootPowers [] fixedLowXXRootPowers
  have hc₃ := hfree fixedLowXRootPowers [fixedLowXSquarePowers] fixedLowXRootPowers
  simp only [List.map_nil, List.map_cons, projectionFreeProduct, mul_one,
    convexLowXLetter, symbolProjectionLetter, convexLowXOperator_symbol] at hc₁ hc₂ hc₃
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
  rw [hadj₁] at h₁'
  rw [hadj₂] at h₂'
  rw [hadj₃] at h₃'
  have hcK := convexLowXIncrementOperator_commutator_control Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hR hs hs1 hp0 r hr fixedLowXSquarePowers
  have hKopen := hopen fixedLowXSquarePowers [] fixedLowXRootPowers
  simp only [List.map_nil, projectionWord, projectionFreeProduct, mul_one,
    convexLowXLetter, symbolProjectionLetter, convexLowXOperator_symbol] at hKopen
  have h₄ := middleFactor_openDefect_control (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (fixedProductLowXBound_nonneg hδ (by positivity) _)
      hnU hcK hKopen
  have hL := convexLowXIncrement_damped_control Ω hfinite hpos hd ε ha hδ hδt htT hl hl2
    hR hs hs1 hp r hr fixedLowXRootPowers fixedLowXRootPowers τ hτ
  change IsHilbertSchmidt (U' * S * U) ∧ _ at hL
  have hL' : IsHilbertSchmidt (U * S * U') ∧ hilbertSchmidtNorm (U * S * U') ≤
      Real.sqrt (fixedProductMarkGain ε .highX (2 * (R - 1))) *
        convexIncrementDampedConstant ε a ha δ T fixedLowXRootPowers fixedLowXRootPowers *
          Real.sqrt (relativeHeatMass Ω hfinite) := by
    have he : (U' * S * U).adjoint = U * S * U' := by
      change ((U'.comp S).comp U).adjoint = _
      simp only [ContinuousLinearMap.adjoint_comp, hsu.adjoint_eq, hsu'.adjoint_eq, hsS.adjoint_eq]
      rfl
    refine ⟨by simpa only [he] using hL.1.adjoint, ?_⟩
    simpa only [← he, hilbertSchmidtNorm_adjoint] using hL.2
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
  have he : convexNumeratorVariation Ω ε a ha δ t l R hδ hδt hl hR0 r hr τ hτ s -
      (convexDerivativeSymbol ε a ha δ t l R s hδ hδt hl hR0 hs hs1 r hr).operator volume * P =
        ((V' * P * U - C₁ * P) + (U * P * V' - C₁ * P) +
          ((U' * P * V - C₂ * P) + (V * P * U' - C₂ * P))) -
          ((U' * P * K * P * U - C₃ * P) + (U * P * K * P * U' - C₃ * P) +
            (U * P * K' * P * U - C₄ * P)) + (U' * S * U + U * S * U') := by
    rw [← convexReferenceVariation_eq_derivativeSymbol ε ha hδ hδt hl hR0 hs hs1 r hr]
    change threeWeightDampedVariation P S U V K U' V' K' -
      threeWeightReferenceVariation U V K U' V' K' * P = _
    rw [href]
    dsimp only [threeWeightDampedVariation]
    noncomm_ring
  dsimp only
  rw [he]
  refine ⟨hsum.1, hsum.2.trans_eq ?_⟩
  dsimp only [convexVariationDefectConstant, convexVariationPolynomialConstant, b,
    List.foldl_nil, List.foldl_cons]
  ring

end HighDimensionalNeumannPolya
