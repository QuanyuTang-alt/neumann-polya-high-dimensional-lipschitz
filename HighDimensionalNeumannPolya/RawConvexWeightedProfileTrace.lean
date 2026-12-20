module

public import HighDimensionalNeumannPolya.RawConvexFunctionalCommutator
public import HighDimensionalNeumannPolya.WeightedMarkedPositionTrace
public import HighDimensionalNeumannPolya.ConvexIncrementSingleTrace

/-!
The actual raw damped profile with an arbitrary bounded exterior
multiplier. The increment in the left profile gives exponential decay;
the opposite corner follows by adjunction after trace finiteness.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem rawProfile_weighted_increment_trace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R s : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (z w : ConvexRetainedPowers) (hz : 0 < z.p) (τ : ℝ≥0) (hτ : 0 < τ)
    (m : BoundedSymbol (Point d)) :
    let P := positionProjection Ω
    let L := rawConvexProfileOperator Ω ha R s z w τ hτ .damped
    IsTraceClass (P * m.operator volume * L) ∧
      ‖operatorTrace (P * m.operator volume * L)‖ ≤
        Real.exp (-fullWeightExponent 0 * R / 4) *
          ((m.bound : ℝ) * rawConvexProfileTraceConstant a ha z w .damped) *
            relativeHeatMass Ω hfinite := by
  have hf := contDiff_rawPhysicalConvexProduct (d := d) ha R s z
  have hg := contDiff_rawPhysicalConvexProduct (d := d) ha R s w
  have hsf := rawPhysicalConvexProduct_supported (d := d) ha R s z
  have hsg := rawPhysicalConvexProduct_supported (d := d) ha R s w
  have hl : PhysicalLowerSupported (d := d) (physicalXSymbol 0 ((d : ℝ) / 2) 0)
      R (rawPhysicalConvexProduct a R s z) := by
    intro y hy
    exact rawPhysicalConvexProduct_increment_zero a hR s z hz y hy.le
  have hp : 2 * (|(0 : ℝ) + 800 * ((0 : ℝ≥0) : ℝ) ^ 2| + 40 * (0 : ℝ≥0) +
      1600 * ((0 : ℝ≥0) : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    simp only [NNReal.coe_zero, mul_zero, zero_pow (by decide : 2 ≠ 0), abs_zero, add_zero]
    positivity
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  have h := supportedProfile_weighted_projection_trace_highX_le Ω hfinite hpos hd m hτ
    hf hg hsf hsg hl (rawConvexEnvelopeConstant_nonneg ha z)
    (rawConvexEnvelopeConstant_nonneg ha w)
    (rawPhysicalConvexProduct_control ha R hs hs1 z)
    (rawPhysicalConvexProduct_control ha R hs hs1 w)
    (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) hp e he .damped
  dsimp only
  refine ⟨h.1, h.2.trans_eq ?_⟩
  simp only [rawConvexProfileTraceConstant, rawConvexProfileDegree,
    PositionKernelKind.amplitude, mul_one]
  ring

theorem rawProfile_weighted_increment_corner (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R s : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (z w : ConvexRetainedPowers) (hz : 0 < z.p) (τ : ℝ≥0) (hτ : 0 < τ)
    (m : BoundedSymbol (Point d)) {c : ℝ} (hc : 0 ≤ c)
    (hm : IsHilbertSchmidt (m.operator volume * positionProjection Ω -
      positionProjection Ω * m.operator volume))
    (hmc : hilbertSchmidtNorm (m.operator volume * positionProjection Ω -
      positionProjection Ω * m.operator volume) ≤ c * Real.sqrt (relativeHeatMass Ω hfinite)) :
    let P := positionProjection Ω
    let L := rawConvexProfileOperator Ω ha R s z w τ hτ .damped
    IsTraceClass (P * m.operator volume * P * L * P) ∧
      ‖operatorTrace (P * m.operator volume * P * L * P)‖ ≤
        (Real.exp (-fullWeightExponent 0 * R / 4) *
            ((m.bound : ℝ) * rawConvexProfileTraceConstant a ha z w .damped) +
          c * Real.sqrt (Real.exp (-fullWeightExponent 0 * R / 4)) *
            Real.sqrt (rawConvexProfileSquareConstant a ha z w .damped)) *
          relativeHeatMass Ω hfinite := by
  have hsingle := rawProfile_weighted_increment_trace Ω hfinite hpos hd ha hR hs hs1 z w hz τ hτ m
  have hL := rawConvexProfileOperator_increment_hilbertSchmidt_bound Ω hfinite hpos hd
    ha hR hs hs1 z w hz τ hτ .damped
  simp only [PositionKernelKind.amplitude, mul_one] at hL
  have h := projectionSandwich_singlePosition_trace_le (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (relativeHeatMass_nonneg Ω hfinite hpos hd) hc
    hm hmc hL.1 hL.2 hsingle.1 hsingle.2
  exact ⟨h.1, h.2.trans_eq (by ring)⟩

def rawIncrementSingleTraceConstant (a : ℝ) (ha : 0 < a) (v w : FixedProductPowers) : ℝ :=
  rawConvexProfileTraceConstant a ha ⟨v, 0, 1⟩ ⟨w, 1, 0⟩ .damped

theorem rawIncrement_weighted_corner_trace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R s : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (v w : FixedProductPowers) (τ : ℝ≥0) (hτ : 0 < τ)
    (m : BoundedSymbol (Point d)) {c : ℝ} (hc : 0 ≤ c)
    (hm : IsHilbertSchmidt (m.operator volume * positionProjection Ω -
      positionProjection Ω * m.operator volume))
    (hmc : hilbertSchmidtNorm (m.operator volume * positionProjection Ω -
      positionProjection Ω * m.operator volume) ≤ c * Real.sqrt (relativeHeatMass Ω hfinite)) :
    let P := positionProjection Ω
    let D := rawConvexIncrementOperator (d := d) ha R v
    let W := rawConvexCoefficientOperator (d := d) ha R w s
    let L := D * dampedPositionOperator Ω τ hτ * W
    IsTraceClass (P * m.operator volume * P * L * P) ∧
      ‖operatorTrace (P * m.operator volume * P * L * P)‖ ≤
        (Real.exp (-fullWeightExponent 0 * R / 4) *
            ((m.bound : ℝ) * rawIncrementSingleTraceConstant a ha v w) +
          c * Real.sqrt (Real.exp (-fullWeightExponent 0 * R / 4)) *
            rawIncrementDampedConstant a ha v w) * relativeHeatMass Ω hfinite := by
  have h := rawProfile_weighted_increment_corner Ω hfinite hpos hd ha hR hs hs1
    ⟨v, 0, 1⟩ ⟨w, 1, 0⟩ (by norm_num) τ hτ m hc hm hmc
  dsimp only at h ⊢
  rw [rawConvexProfileOperator_damped_eq, rawConvexIncrementOperator_symbol,
    rawConvexCoefficientOperator_symbol] at h
  exact h

set_option maxHeartbeats 800000 in
theorem rawIncrement_weighted_opposite_corner_trace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R s : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (v w : FixedProductPowers) (τ : ℝ≥0) (hτ : 0 < τ)
    (m : BoundedSymbol (Point d)) {c : ℝ} (hc : 0 ≤ c)
    (hm : IsHilbertSchmidt (m.operator volume * positionProjection Ω -
      positionProjection Ω * m.operator volume))
    (hmc : hilbertSchmidtNorm (m.operator volume * positionProjection Ω -
      positionProjection Ω * m.operator volume) ≤ c * Real.sqrt (relativeHeatMass Ω hfinite)) :
    let P := positionProjection Ω
    let D := rawConvexIncrementOperator (d := d) ha R v
    let W := rawConvexCoefficientOperator (d := d) ha R w s
    let L := W * dampedPositionOperator Ω τ hτ * D
    IsTraceClass (P * m.operator volume * P * L * P) ∧
      ‖operatorTrace (P * m.operator volume * P * L * P)‖ ≤
        (Real.exp (-fullWeightExponent 0 * R / 4) *
            ((m.bound : ℝ) * rawIncrementSingleTraceConstant a ha v w) +
          c * Real.sqrt (Real.exp (-fullWeightExponent 0 * R / 4)) *
            rawIncrementDampedConstant a ha v w) * relativeHeatMass Ω hfinite := by
  let P := positionProjection Ω
  let D := rawConvexIncrementOperator (d := d) ha R v
  let W := rawConvexCoefficientOperator (d := d) ha R w s
  let L := D * dampedPositionOperator Ω τ hτ * W
  have hP : IsSelfAdjoint P := positionProjection_selfAdjoint Ω
  have he : m.conjugate.operator volume * P - P * m.conjugate.operator volume =
      -(m.operator volume * P - P * m.operator volume).adjoint := by
    simp only [map_sub, operator_adjoint_mul, hP.adjoint_eq, m.adjoint_operator]
    abel
  have hmbar : IsHilbertSchmidt (m.conjugate.operator volume * P - P * m.conjugate.operator volume) :=
    he ▸ hm.adjoint.neg
  have hnbar : hilbertSchmidtNorm
      (m.conjugate.operator volume * P - P * m.conjugate.operator volume) ≤
        c * Real.sqrt (relativeHeatMass Ω hfinite) := by
    rw [he, hilbertSchmidtNorm_neg, hilbertSchmidtNorm_adjoint]
    exact hmc
  have hleft := rawIncrement_weighted_corner_trace Ω hfinite hpos hd ha hR hs hs1
    v w τ hτ m.conjugate hc hmbar hnbar
  have hcorner : IsTraceClass (P * L * P) := by
    have h := (rawConvexProfileOperator_increment_heat_bound Ω hfinite hpos hd ha hR hs hs1
      ⟨v, 0, 1⟩ ⟨w, 1, 0⟩ (by norm_num) τ hτ .damped).2.1.comp_right P
    rw [rawConvexProfileOperator_damped_eq, rawConvexIncrementOperator_symbol,
      rawConvexCoefficientOperator_symbol] at h
    exact h
  have hleft' : IsTraceClass (P * (m.operator volume).adjoint * P * L * P) := by
    rw [m.adjoint_operator]
    exact hleft.1
  have hnleft : ‖operatorTrace (P * (m.operator volume).adjoint * P * L * P)‖ ≤
      (Real.exp (-fullWeightExponent 0 * R / 4) *
          ((m.bound : ℝ) * rawIncrementSingleTraceConstant a ha v w) +
        c * Real.sqrt (Real.exp (-fullWeightExponent 0 * R / 4)) *
          rawIncrementDampedConstant a ha v w) * relativeHeatMass Ω hfinite := by
    rw [m.adjoint_operator]
    exact hleft.2
  have h := adjoint_corner_weighted_trace (L := L) hP (positionProjection_idempotent Ω)
    hcorner hleft' hnleft
  have hDadj : D.adjoint = D := (rawConvexIncrementOperator_selfAdjoint ha R v).adjoint_eq
  have hWadj : W.adjoint = W := (rawConvexCoefficientOperator_selfAdjoint ha R s w).adjoint_eq
  have heL : L.adjoint = W * dampedPositionOperator Ω τ hτ * D := by
    simp only [L, operator_adjoint_mul, hDadj, hWadj,
      (dampedPositionOperator_selfAdjoint Ω hτ).adjoint_eq, mul_assoc]
  dsimp only
  simpa only [heL] using h

end HighDimensionalNeumannPolya
