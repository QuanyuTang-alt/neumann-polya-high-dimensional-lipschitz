module

public import HighDimensionalNeumannPolya.ConvexPureVariationTrace
public import HighDimensionalNeumannPolya.ConvexIncrementSingleTrace

/-!
The complete differentiated numerator corner, including both actual
damped terms, and its full relative derivative trace.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def convexVariationCornerTraceConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T R : ℝ) (q : ℝ≥0) (f : ℝ → ℂ) : ℝ :=
  fixedProductMarkGain ε .highX (2 * (R - 1)) *
    convexPureVariationTraceConstant ε a ha δ T R q f +
    2 * (fixedProductMarkGain ε .highX (2 * (R - 1)) *
        ((q : ℝ) * convexIncrementSingleTraceConstant ε a ha δ T
          fixedLowXRootPowers fixedLowXRootPowers) +
      convexReferenceDerivativeCommutatorConstant ε a ha δ T R f *
        Real.sqrt (fixedProductMarkGain ε .highX (2 * (R - 1))) *
        convexIncrementDampedConstant ε a ha δ T fixedLowXRootPowers fixedLowXRootPowers)

variable {d : ℕ}

theorem shiftedPhysicalDimensionBound_unshifted (ε : ℝ≥0) {t : ℝ} (ht : 0 < t)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2) :
    2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
  rw [abs_of_nonneg ht.le]
  rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)] at hp
  linarith only [hp, sq_nonneg (ε : ℝ)]

set_option maxHeartbeats 1000000 in
theorem convexNumeratorVariation_corner_trace_bound {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf' : deriv f 0 = 0)
    (q : ℝ≥0) (hq : ∀ x, ‖deriv f x‖ ≤ q)
    (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (hpos : 0 < volume (Ω : Set (Point d)))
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
    let b := convexReference ε a ha δ t l R hδ hδt hl hR0 r hr s
    let b' := (convexDerivativeSymbol ε a ha δ t l R s hδ hδt hl hR0 hs hs1 r hr).operator volume
    let F := cfc (fun z : ℂ => deriv f z.re) b
    IsTraceClass (derivativeCyclicCorner P F A' b') ∧
      ‖operatorTrace (derivativeCyclicCorner P F A' b')‖ ≤
        convexVariationCornerTraceConstant ε a ha δ T R q f * relativeHeatMass Ω hfinite := by
  have hR0 : 0 ≤ R := by linarith
  have hp0 := shiftedPhysicalDimensionBound_unshifted ε (hδ.trans_le hδt) hp
  let P := positionProjection Ω
  let w := convexLowXOperator ε a ha δ t l R hδ hδt hl hR0 r hr
  let v := convexLowXIncrementOperator ε a ha δ t l R hδ hδt hl hR0 r hr
  let b := convexReference ε a ha δ t l R hδ hδt hl hR0 r hr s
  let b' := (convexDerivativeSymbol ε a ha δ t l R s hδ hδt hl hR0 hs hs1 r hr).operator volume
  let F := cfc (fun z : ℂ => deriv f z.re) b
  let U := w fixedLowXRootPowers s
  let D := v fixedLowXRootPowers
  let S := dampedPositionOperator Ω τ hτ
  let V := threeWeightDampedVariation P 0
    U (w fixedLowXXRootPowers s) (w fixedLowXSquarePowers s)
    D (v fixedLowXXRootPowers) (v fixedLowXSquarePowers)
  have hpure := convexPureVariation_corner_trace_bound hf hcomp hf' q hq Ω hfinite hpos hd ε
    ha hδ hδt htT hl hl2 hR hs hs1 hp0 r hr
  have hF := convexReferenceDerivative_commutator_control hf hcomp hf' Ω hfinite hpos hd ε
    ha hδ hδt htT hl hl2 hR0 hs hs1 hp0 r hr
  obtain ⟨m, hn, hmb, _, _⟩ := convexReferenceDerivative_symbol_data hf hf' q hq Ω hfinite ε
    ha hδ hδt hl hR0 hs hs1 r hr
  have hc : 0 ≤ convexReferenceDerivativeCommutatorConstant ε a ha δ T R f :=
    mul_nonneg (smoothTraceFourierConstant_nonneg f)
      (fixedLowXReferenceCommutatorConstant_nonneg ε a ha hδ (by positivity))
  have hm : IsHilbertSchmidt (m.operator volume * P - P * m.operator volume) := by
    rw [← hn]
    exact hF.1
  have hmc : hilbertSchmidtNorm (m.operator volume * P - P * m.operator volume) ≤
      convexReferenceDerivativeCommutatorConstant ε a ha δ T R f *
        Real.sqrt (relativeHeatMass Ω hfinite) := by
    rw [← hn]
    exact hF.2
  have hleft := convexIncrement_weighted_corner_trace Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hR hs hs1 hp r hr fixedLowXRootPowers fixedLowXRootPowers τ hτ m hc hm hmc
  have hright := convexIncrement_weighted_opposite_corner_trace Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hR hs hs1 hp r hr fixedLowXRootPowers fixedLowXRootPowers τ hτ m hc hm hmc
  dsimp only at hleft hright
  rw [← hn, hmb] at hleft hright
  have he : derivativeCyclicCorner P F
      (convexNumeratorVariation Ω ε a ha δ t l R hδ hδt hl hR0 r hr τ hτ s) b' =
      derivativeCyclicCorner P F V b' + P * F * P * (D * S * U) * P +
        P * F * P * (U * S * D) * P := by
    simp only [derivativeCyclicCorner, convexNumeratorVariation, V, threeWeightDampedVariation,
      U, D, S, w, v, zero_mul, mul_zero, add_zero,
      mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
    abel
  dsimp only
  rw [he]
  refine ⟨(hpure.1.add hleft.1).add hright.1, ?_⟩
  rw [operatorTrace_add (hpure.1.add hleft.1) hright.1, operatorTrace_add hpure.1 hleft.1]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add hpure.2 hleft.2) hright.2).trans_eq (by
      dsimp only [convexVariationCornerTraceConstant]
      ring))

theorem cutoffExponential_convexVariationCornerTrace (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (q : ℝ≥0) (f : ℝ → ℂ) :
    CutoffExponentialBound (fullWeightExponent ε / 16)
      (fun R => convexVariationCornerTraceConstant ε a ha δ T R q f) := by
  have h₁ := (cutoffExponential_highXGain ε).mul_polynomial
    (cutoffPolynomial_convexPureVariationTrace ε a ha δ T q f)
    (show 0 < fullWeightExponent ε / 4 from div_pos (fullWeightExponent_pos ε) (by norm_num))
  have h₁' := h₁.mono (show fullWeightExponent ε / 16 ≤ fullWeightExponent ε / 4 / 2 by
    linarith only [fullWeightExponent_pos ε])
  have h₂ := ((cutoffExponential_highXGain ε).const_mul
    ((q : ℝ) * convexIncrementSingleTraceConstant ε a ha δ T fixedLowXRootPowers fixedLowXRootPowers)).mono
    (show fullWeightExponent ε / 16 ≤ fullWeightExponent ε / 4 by
      linarith only [fullWeightExponent_pos ε])
  have h₃ := ((cutoffExponential_highXRootGain ε).mul_polynomial
    (cutoffPolynomial_convexReferenceDerivativeCommutator ε a ha δ T f)
    (show 0 < fullWeightExponent ε / 8 from div_pos (fullWeightExponent_pos ε) (by norm_num))).const_mul
      (convexIncrementDampedConstant ε a ha δ T fixedLowXRootPowers fixedLowXRootPowers)
  rw [show fullWeightExponent ε / 8 / 2 = fullWeightExponent ε / 16 by ring] at h₃
  simpa only [convexVariationCornerTraceConstant, mul_comm, mul_left_comm, mul_assoc] using
    h₁'.add ((h₂.add h₃).const_mul 2)

def convexVariationFullTraceConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T R : ℝ) (q : ℝ≥0) (f : ℝ → ℂ) : ℝ :=
  convexVariationCornerTraceConstant ε a ha δ T R q f +
    convexReferenceDerivativeCommutatorConstant ε a ha δ T R f *
      (fixedProductMarkGain ε .highX (2 * (R - 1)) *
        convexDerivativeCommutatorConstant ε a ha δ T) +
    convexReferenceDerivativeCommutatorConstant ε a ha δ T R f *
      convexVariationDefectConstant ε a ha δ T R

theorem convexNumeratorVariation_full_trace_bound {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf' : deriv f 0 = 0)
    (q : ℝ≥0) (hq : ∀ x, ‖deriv f x‖ ≤ q)
    (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (hpos : 0 < volume (Ω : Set (Point d)))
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
    let b := convexReference ε a ha δ t l R hδ hδt hl hR0 r hr s
    let b' := (convexDerivativeSymbol ε a ha δ t l R s hδ hδt hl hR0 hs hs1 r hr).operator volume
    let F := cfc (fun z : ℂ => deriv f z.re) b
    IsTraceClass (F * P * (A' - b' * P)) ∧
      ‖operatorTrace (F * P * (A' - b' * P))‖ ≤
        convexVariationFullTraceConstant ε a ha δ T R q f * relativeHeatMass Ω hfinite := by
  have hR0 : 0 ≤ R := by linarith
  have hp0 := shiftedPhysicalDimensionBound_unshifted ε (hδ.trans_le hδt) hp
  have hcorner := convexNumeratorVariation_corner_trace_bound hf hcomp hf' q hq Ω hfinite hpos hd ε
    ha hδ hδt htT hl hl2 hR hs hs1 hp r hr τ hτ
  have hF := convexReferenceDerivative_commutator_control hf hcomp hf' Ω hfinite hpos hd ε
    ha hδ hδt htT hl hl2 hR0 hs hs1 hp0 r hr
  obtain ⟨_, _, _, _, hFP⟩ := convexReferenceDerivative_symbol_data hf hf' q hq Ω hfinite ε
    ha hδ hδt hl hR0 hs hs1 r hr
  have hE := convexNumeratorVariation_defect_control Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hR hs hs1 hp r hr τ hτ
  have hM := convexDerivative_commutator_control Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hR hs hs1 hp0 r hr
  have hc : 0 ≤ convexReferenceDerivativeCommutatorConstant ε a ha δ T R f :=
    mul_nonneg (smoothTraceFourierConstant_nonneg f)
      (fixedLowXReferenceCommutatorConstant_nonneg ε a ha hδ (by positivity))
  have h := projectionDerivative_full_trace (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (relativeHeatMass_nonneg Ω hfinite hpos hd)
    hc hFP hF.1 hF.2 hE.1 hE.2 hM.1 hM.2 hcorner.1 hcorner.2
  exact h

theorem cutoffExponential_convexVariationFullTrace (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (q : ℝ≥0) (f : ℝ → ℂ) :
    CutoffExponentialBound (fullWeightExponent ε / 32)
      (fun R => convexVariationFullTraceConstant ε a ha δ T R q f) := by
  have h₁ := (cutoffExponential_convexVariationCornerTrace ε a ha δ T q f).mono
    (show fullWeightExponent ε / 32 ≤ fullWeightExponent ε / 16 by
      linarith only [fullWeightExponent_pos ε])
  have h₂ := ((cutoffExponential_highXGain ε).mul_polynomial
    (cutoffPolynomial_convexReferenceDerivativeCommutator ε a ha δ T f)
    (show 0 < fullWeightExponent ε / 4 from div_pos (fullWeightExponent_pos ε) (by norm_num))).const_mul
      (convexDerivativeCommutatorConstant ε a ha δ T)
  have h₂' := h₂.mono (show fullWeightExponent ε / 32 ≤ fullWeightExponent ε / 4 / 2 by
    linarith only [fullWeightExponent_pos ε])
  have h₃ := (cutoffExponential_convexVariation ε a ha δ T).mul_polynomial
    (cutoffPolynomial_convexReferenceDerivativeCommutator ε a ha δ T f)
    (show 0 < fullWeightExponent ε / 16 from div_pos (fullWeightExponent_pos ε) (by norm_num))
  rw [show fullWeightExponent ε / 16 / 2 = fullWeightExponent ε / 32 by ring] at h₃
  simpa only [convexVariationFullTraceConstant, mul_comm, mul_left_comm, mul_assoc] using
    (h₁.add h₂').add h₃

end HighDimensionalNeumannPolya
