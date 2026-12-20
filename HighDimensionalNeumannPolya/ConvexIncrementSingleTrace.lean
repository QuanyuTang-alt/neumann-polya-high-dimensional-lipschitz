module

public import HighDimensionalNeumannPolya.ConvexIncrementBounds
public import HighDimensionalNeumannPolya.ConvexSplitTrace

/-!
The literal damped cutoff derivative, with its actual retained right
profile. The high-frequency gain is obtained directly from the two-kernel
trace estimate, without adding another cutoff letter.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem operator_adjoint_mul (A B : H →L[ℂ] H) :
    (A * B).adjoint = B.adjoint * A.adjoint := by
  change (A.comp B).adjoint = _
  rw [ContinuousLinearMap.adjoint_comp]
  rfl

theorem adjoint_corner_weighted_trace {P F L : H →L[ℂ] H}
    (hP : IsSelfAdjoint P) (hPP : P * P = P)
    (hC : IsTraceClass (P * L * P))
    (hleft : IsTraceClass (P * F.adjoint * P * L * P)) {K : ℝ}
    (hbound : ‖operatorTrace (P * F.adjoint * P * L * P)‖ ≤ K) :
    IsTraceClass (P * F * P * L.adjoint * P) ∧
      ‖operatorTrace (P * F * P * L.adjoint * P)‖ ≤ K := by
  have heC : (P * L * P).adjoint = P * L.adjoint * P := by
    simp only [operator_adjoint_mul, hP.adjoint_eq, mul_assoc]
  have heT : (P * F.adjoint * P * L * P).adjoint =
      P * L.adjoint * P * F * P := by
    simp only [operator_adjoint_mul, ContinuousLinearMap.adjoint_adjoint,
      hP.adjoint_eq, mul_assoc]
  have hcyc := operatorTrace_cyclic hC.adjoint (P * F * P)
  simp only [← ContinuousLinearMap.mul_def] at hcyc
  rw [heC] at hcyc
  simp only [mul_assoc, ← mul_assoc P P, hPP] at hcyc
  have hclass := hC.adjoint.comp_left (P * F * P)
  simp only [← ContinuousLinearMap.mul_def] at hclass
  rw [heC] at hclass
  simp only [mul_assoc, ← mul_assoc P P, hPP] at hclass
  refine ⟨hclass, ?_⟩
  change ‖operatorTrace (P * (F * (P * (L.adjoint * P))))‖ ≤ K
  rw [hcyc]
  rw [show P * (L.adjoint * (P * (F * P))) =
    (P * F.adjoint * P * L * P).adjoint by simpa only [mul_assoc] using heT.symm]
  rw [operatorTrace_adjoint hleft, norm_star]
  exact hbound

open NeumannProduct (Point)
open ComplexNeumann

def convexIncrementSingleTraceConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (v w : FixedProductPowers) : ℝ :=
  let z := convexIncrementPowers v
  (2 * convexRetainedEnvelopeConstant ε a ha δ T z * highXMarkConstant ε T) *
    convexRetainedEnvelopeConstant ε a ha δ T ⟨w, 1, 0⟩ *
      markedOverlapMassBound ε
        ((z.powers.m + (z.powers.n + 1) + z.q + z.p + 1) +
          (w.m + (w.n + 1) + 1)) T *
        displacementGaussianHeatConstant (fullWeightExponent ε / 64) 1

variable {d : ℕ}

theorem convexIncrement_left_damped_profile (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (v w : FixedProductPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    convexLowXIncrementOperator ε a ha δ t l R hδ hδt hl hR r hr v *
        dampedPositionOperator Ω τ hτ *
        convexLowXOperator ε a ha δ t l R hδ hδt hl hR r hr w s =
      supportedProfileOperator Ω hτ
        (contDiff_physicalConvexMarkedRetainedProduct ε ha (hδ.trans_le hδt) hl r hr
          R s .highX (2 * (R - 1)) (convexIncrementPowers v))
        (contDiff_physicalConvexRetainedProduct ε ha (hδ.trans_le hδt) hl r hr
          R s ⟨w, 1, 0⟩)
        (physicalConvexMarkedRetainedProduct_supported ε ha t l r
          R s .highX (2 * (R - 1)) (convexIncrementPowers v))
        (physicalConvexRetainedProduct_supported ε ha t l r R s ⟨w, 1, 0⟩) .damped := by
  rw [convexLowXIncrementOperator_marked ε ha hδ hδt hl hR hs hs1 r hr v,
    ← convexLowXOperator_symbol ε ha hδ hδt hl hR hs hs1 r hr w]
  rfl

theorem convexIncrement_weighted_single_trace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) (ε : ℝ≥0)
    {a δ T t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 1 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (v w : FixedProductPowers) (τ : ℝ≥0) (hτ : 0 < τ) (m : BoundedSymbol (Point d)) :
    let hR0 : 0 ≤ R := (by linarith)
    let P := positionProjection Ω
    let D := convexLowXIncrementOperator ε a ha δ t l R hδ hδt hl hR0 r hr v
    let W := convexLowXOperator ε a ha δ t l R hδ hδt hl hR0 r hr w s
    let L := D * dampedPositionOperator Ω τ hτ * W
    IsTraceClass (P * m.operator volume * L) ∧
      ‖operatorTrace (P * m.operator volume * L)‖ ≤
        fixedProductMarkGain ε .highX (2 * (R - 1)) *
          ((m.bound : ℝ) * convexIncrementSingleTraceConstant ε a ha δ T v w) *
            relativeHeatMass Ω hfinite := by
  have hR0 : 0 ≤ R := by linarith
  have ht : 0 < t := hδ.trans_le hδt
  have hT : 0 ≤ T := ht.le.trans htT
  let z := convexIncrementPowers v
  have hf := contDiff_physicalConvexRetainedProduct ε ha ht hl r hr R s z
  have hg := contDiff_physicalConvexRetainedProduct ε ha ht hl r hr R s ⟨w, 1, 0⟩
  have hsf := physicalConvexRetainedProduct_supported ε ha t l r R s z
  have hsg := physicalConvexRetainedProduct_supported ε ha t l r R s ⟨w, 1, 0⟩
  have hC := convexRetainedEnvelopeConstant_nonneg ε ha hδ hT z
  have hD := convexRetainedEnvelopeConstant_nonneg ε ha hδ hT ⟨w, 1, 0⟩
  have hfc := physicalConvexRetainedProduct_control hd ε ha hδ hδt htT hl hl2 r hr R hs hs1 z
  have hgc := physicalConvexRetainedProduct_control hd ε ha hδ hδt htT hl hl2 r hr R hs hs1 ⟨w, 1, 0⟩
  have hC' : 0 ≤ 2 * convexRetainedEnvelopeConstant ε a ha δ T z * highXMarkConstant ε T :=
    mul_nonneg (mul_nonneg (by norm_num) hC) (highXMarkConstant_nonneg ε hT)
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  have h := supportedProfile_weighted_projection_trace_highX_le Ω hfinite hpos hd m hτ
    (contDiff_physicalHighXCutoff t (2 * (R - 1)) hf) hg
    (hsf.highXCutoff (2 * (R - 1))) hsg
    (physicalHighXCutoff_lowerSupported ε t (2 * (R - 1)) _)
    hC' hD (hfc.highXCutoff hf hC hT htT (2 * (R - 1))) hgc ht.le htT hp e he .damped
  dsimp only
  rw [convexIncrement_left_damped_profile Ω ε ha hδ hδt hl hR0 hs hs1 r hr v w τ hτ]
  refine ⟨h.1, h.2.trans_eq ?_⟩
  simp only [fixedProductMarkGain, convexIncrementSingleTraceConstant,
    PositionKernelKind.amplitude, PositionKernelKind.degree, mul_one]
  rw [show -fullWeightExponent ε * (2 * (R - 1) / 2) / 4 =
    -fullWeightExponent ε * (2 * (R - 1)) / 8 by ring]
  simp only [Nat.add_zero, z]
  ring

theorem convexIncrement_weighted_corner_trace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) (ε : ℝ≥0)
    {a δ T t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 1 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (v w : FixedProductPowers) (τ : ℝ≥0) (hτ : 0 < τ)
    (m : BoundedSymbol (Point d)) {c : ℝ} (hc : 0 ≤ c)
    (hm : IsHilbertSchmidt (m.operator volume * positionProjection Ω -
      positionProjection Ω * m.operator volume))
    (hmc : hilbertSchmidtNorm (m.operator volume * positionProjection Ω -
      positionProjection Ω * m.operator volume) ≤ c * Real.sqrt (relativeHeatMass Ω hfinite)) :
    let hR0 : 0 ≤ R := (by linarith)
    let P := positionProjection Ω
    let D := convexLowXIncrementOperator ε a ha δ t l R hδ hδt hl hR0 r hr v
    let W := convexLowXOperator ε a ha δ t l R hδ hδt hl hR0 r hr w s
    let L := D * dampedPositionOperator Ω τ hτ * W
    IsTraceClass (P * m.operator volume * P * L * P) ∧
      ‖operatorTrace (P * m.operator volume * P * L * P)‖ ≤
        (fixedProductMarkGain ε .highX (2 * (R - 1)) *
            ((m.bound : ℝ) * convexIncrementSingleTraceConstant ε a ha δ T v w) +
          c * Real.sqrt (fixedProductMarkGain ε .highX (2 * (R - 1))) *
            convexIncrementDampedConstant ε a ha δ T v w) *
          relativeHeatMass Ω hfinite := by
  have hsingle := convexIncrement_weighted_single_trace Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hR hs hs1 hp r hr v w τ hτ m
  have hL := convexLowXIncrement_damped_control Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hR hs hs1 hp r hr v w τ hτ
  have h := projectionSandwich_singlePosition_trace_le (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (relativeHeatMass_nonneg Ω hfinite hpos hd) hc
    hm hmc hL.1 hL.2 hsingle.1 hsingle.2
  exact ⟨h.1, h.2.trans_eq (by ring)⟩

set_option maxHeartbeats 800000 in
theorem convexIncrement_weighted_opposite_corner_trace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) (ε : ℝ≥0)
    {a δ T t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 1 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (v w : FixedProductPowers) (τ : ℝ≥0) (hτ : 0 < τ)
    (m : BoundedSymbol (Point d)) {c : ℝ} (hc : 0 ≤ c)
    (hm : IsHilbertSchmidt (m.operator volume * positionProjection Ω -
      positionProjection Ω * m.operator volume))
    (hmc : hilbertSchmidtNorm (m.operator volume * positionProjection Ω -
      positionProjection Ω * m.operator volume) ≤ c * Real.sqrt (relativeHeatMass Ω hfinite)) :
    let hR0 : 0 ≤ R := (by linarith)
    let P := positionProjection Ω
    let D := convexLowXIncrementOperator ε a ha δ t l R hδ hδt hl hR0 r hr v
    let W := convexLowXOperator ε a ha δ t l R hδ hδt hl hR0 r hr w s
    let L := W * dampedPositionOperator Ω τ hτ * D
    IsTraceClass (P * m.operator volume * P * L * P) ∧
      ‖operatorTrace (P * m.operator volume * P * L * P)‖ ≤
        (fixedProductMarkGain ε .highX (2 * (R - 1)) *
            ((m.bound : ℝ) * convexIncrementSingleTraceConstant ε a ha δ T v w) +
          c * Real.sqrt (fixedProductMarkGain ε .highX (2 * (R - 1))) *
            convexIncrementDampedConstant ε a ha δ T v w) *
          relativeHeatMass Ω hfinite := by
  have hR0 : 0 ≤ R := by linarith
  let P := positionProjection Ω
  let D := convexLowXIncrementOperator ε a ha δ t l R hδ hδt hl hR0 r hr v
  let W := convexLowXOperator ε a ha δ t l R hδ hδt hl hR0 r hr w s
  let L := D * dampedPositionOperator Ω τ hτ * W
  have hP := positionProjection_selfAdjoint Ω
  have hPadj : P.adjoint = P := hP.adjoint_eq
  have he : m.conjugate.operator volume * P - P * m.conjugate.operator volume =
      -(m.operator volume * P - P * m.operator volume).adjoint := by
    simp only [map_sub, operator_adjoint_mul, hPadj, m.adjoint_operator]
    abel
  have hmbar : IsHilbertSchmidt (m.conjugate.operator volume * P - P * m.conjugate.operator volume) :=
    he ▸ hm.adjoint.neg
  have hnbar : hilbertSchmidtNorm
      (m.conjugate.operator volume * P - P * m.conjugate.operator volume) ≤
        c * Real.sqrt (relativeHeatMass Ω hfinite) := by
    rw [he, hilbertSchmidtNorm_neg, hilbertSchmidtNorm_adjoint]
    exact hmc
  have hleft := convexIncrement_weighted_corner_trace Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hR hs hs1 hp r hr v w τ hτ m.conjugate hc hmbar hnbar
  have hzero : IsHilbertSchmidt
      ((boundedSymbolOne (α := Point d)).operator volume * P -
        P * (boundedSymbolOne (α := Point d)).operator volume) := by
    simp only [boundedSymbolOne_operator, one_mul, mul_one, sub_self]
    exact isHilbertSchmidt_zero
  have hnzero : hilbertSchmidtNorm
      ((boundedSymbolOne (α := Point d)).operator volume * P -
        P * (boundedSymbolOne (α := Point d)).operator volume) ≤
      0 * Real.sqrt (relativeHeatMass Ω hfinite) := by
    simp only [boundedSymbolOne_operator, one_mul, mul_one, sub_self, zero_mul,
      hilbertSchmidtNorm, hilbertSchmidtSq_zero, ENNReal.toReal_zero, Real.sqrt_zero, le_refl]
  have hcorner := (convexIncrement_weighted_corner_trace Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hR hs hs1 hp r hr v w τ hτ boundedSymbolOne (by norm_num) hzero hnzero).1
  simp only [boundedSymbolOne_operator, mul_one, positionProjection_idempotent Ω] at hcorner
  have hleft' : IsTraceClass (P * (m.operator volume).adjoint * P * L * P) := by
    rw [m.adjoint_operator]
    exact hleft.1
  have hnleft : ‖operatorTrace (P * (m.operator volume).adjoint * P * L * P)‖ ≤
      (fixedProductMarkGain ε .highX (2 * (R - 1)) *
          ((m.bound : ℝ) * convexIncrementSingleTraceConstant ε a ha δ T v w) +
        c * Real.sqrt (fixedProductMarkGain ε .highX (2 * (R - 1))) *
          convexIncrementDampedConstant ε a ha δ T v w) *
        relativeHeatMass Ω hfinite := by
    rw [m.adjoint_operator]
    exact hleft.2
  have h := adjoint_corner_weighted_trace (L := L) hP (positionProjection_idempotent Ω)
    hcorner hleft' hnleft
  have hDadj : D.adjoint = D :=
    (convexLowXIncrementOperator_selfAdjoint ε ha hδ hδt hl hR0 r hr v).adjoint_eq
  have hWadj : W.adjoint = W :=
    (convexLowXOperator_selfAdjoint ε ha hδ hδt hl hR0 r hr w s).adjoint_eq
  have heL : L.adjoint = W * dampedPositionOperator Ω τ hτ * D := by
    simp only [L, operator_adjoint_mul,
      hDadj, hWadj,
      (dampedPositionOperator_selfAdjoint Ω hτ).adjoint_eq, mul_assoc]
  dsimp only
  simpa only [heL] using h

end HighDimensionalNeumannPolya
