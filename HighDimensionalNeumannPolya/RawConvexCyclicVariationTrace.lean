module

public import HighDimensionalNeumannPolya.RawConvexPureVariationTrace
public import HighDimensionalNeumannPolya.RawConvexWeightedProfileTrace
public import HighDimensionalNeumannPolya.RawConvexVariationTrace

/-!
The full raw derivative corner includes the seven pure terms and both
literal damped terms. Its full cyclic relative trace retains exponential
decay with no cutoff-dependent dimension requirement.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def rawVariationCornerTraceConstant (a : ℝ) (ha : 0 < a)
    (R : ℝ) (q : ℝ≥0) (f : ℝ → ℂ) : ℝ :=
  fixedProductMarkGain 0 .highX (2 * (R - 1)) * rawPureVariationTraceConstant a ha R q f +
    2 * (Real.exp (-fullWeightExponent 0 * R / 4) *
        ((q : ℝ) * rawIncrementSingleTraceConstant a ha fixedLowXRootPowers fixedLowXRootPowers) +
      rawReferenceDerivativeCommutatorConstant a ha R f *
        Real.sqrt (Real.exp (-fullWeightExponent 0 * R / 4)) *
          rawIncrementDampedConstant a ha fixedLowXRootPowers fixedLowXRootPowers)

theorem cutoffExponential_rawProfileGain :
    CutoffExponentialBound (fullWeightExponent 0 / 4)
      (fun R => Real.exp (-fullWeightExponent 0 * R / 4)) := by
  refine ⟨1, by norm_num, fun R _ => le_of_eq ?_⟩
  rw [abs_of_pos (Real.exp_pos _), one_mul]
  congr 1
  ring

theorem cutoffExponential_rawVariationCornerTrace (a : ℝ) (ha : 0 < a)
    (q : ℝ≥0) (f : ℝ → ℂ) :
    CutoffExponentialBound (fullWeightExponent 0 / 16)
      (fun R => rawVariationCornerTraceConstant a ha R q f) := by
  have h₁ := ((cutoffExponential_highXGain 0).mul_polynomial
    (cutoffPolynomial_rawPureVariationTrace a ha q f)
    (show 0 < fullWeightExponent 0 / 4 from div_pos (fullWeightExponent_pos 0) (by norm_num))).mono
      (show fullWeightExponent 0 / 16 ≤ fullWeightExponent 0 / 4 / 2 by
        linarith only [fullWeightExponent_pos 0])
  have h₂ := (cutoffExponential_rawProfileGain.const_mul
    ((q : ℝ) * rawIncrementSingleTraceConstant a ha fixedLowXRootPowers fixedLowXRootPowers)).mono
      (show fullWeightExponent 0 / 16 ≤ fullWeightExponent 0 / 4 by
        linarith only [fullWeightExponent_pos 0])
  have h₃ := (cutoffExponential_rawProfileRootGain.mul_polynomial
    (cutoffPolynomial_rawReferenceDerivativeCommutator a ha f)
    (show 0 < fullWeightExponent 0 / 8 from div_pos (fullWeightExponent_pos 0) (by norm_num))).const_mul
      (rawIncrementDampedConstant a ha fixedLowXRootPowers fixedLowXRootPowers)
  rw [show fullWeightExponent 0 / 8 / 2 = fullWeightExponent 0 / 16 by ring] at h₃
  simpa only [rawVariationCornerTraceConstant, mul_comm, mul_left_comm, mul_assoc] using
    h₁.add ((h₂.add h₃).const_mul 2)

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem rawNumeratorVariation_corner_trace_bound {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf' : deriv f 0 = 0)
    (q : ℝ≥0) (hq : ∀ x, ‖deriv f x‖ ≤ q) (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R s : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) (τ : ℝ≥0) (hτ : 0 < τ) :
    let P := positionProjection Ω
    let A' := rawConvexNumeratorVariation Ω ha R τ hτ s
    let b := rawConvexReference (d := d) ha R s
    let b' := (rawConvexDerivativeSymbol (d := d) ha R s).operator volume
    let F := cfc (fun z : ℂ => deriv f z.re) b
    IsTraceClass (derivativeCyclicCorner P F A' b') ∧
      ‖operatorTrace (derivativeCyclicCorner P F A' b')‖ ≤
        rawVariationCornerTraceConstant a ha R q f * relativeHeatMass Ω hfinite := by
  let P := positionProjection Ω
  let w := rawConvexCoefficientOperator (d := d) ha R
  let v := rawConvexIncrementOperator (d := d) ha R
  let b := rawConvexReference (d := d) ha R s
  let b' := (rawConvexDerivativeSymbol (d := d) ha R s).operator volume
  let F := cfc (fun z : ℂ => deriv f z.re) b
  let U := w fixedLowXRootPowers s
  let D := v fixedLowXRootPowers
  let S := dampedPositionOperator Ω τ hτ
  let V := threeWeightDampedVariation P 0
    U (w fixedLowXXRootPowers s) (w fixedLowXSquarePowers s)
    D (v fixedLowXXRootPowers) (v fixedLowXSquarePowers)
  have hpure := rawPureVariation_corner_trace_bound hf hcomp hf' q hq Ω hfinite hpos hd
    ha hR hs hs1
  have hF := rawReferenceDerivative_commutator_control hf hcomp hf' Ω hfinite hpos hd ha hR hs hs1
  obtain ⟨m, hn, hmb, _, _⟩ := rawReferenceDerivative_symbol_data hf hf' q hq Ω hfinite ha R s
  have hc := rawReferenceDerivativeCommutatorConstant_nonneg ha hR f
  have hm : IsHilbertSchmidt (m.operator volume * P - P * m.operator volume) := by
    rw [← hn]
    exact hF.1
  have hmc : hilbertSchmidtNorm (m.operator volume * P - P * m.operator volume) ≤
      rawReferenceDerivativeCommutatorConstant a ha R f *
        Real.sqrt (relativeHeatMass Ω hfinite) := by
    rw [← hn]
    exact hF.2
  have hleft := rawIncrement_weighted_corner_trace Ω hfinite hpos hd ha hR hs hs1
    fixedLowXRootPowers fixedLowXRootPowers τ hτ m hc hm hmc
  have hright := rawIncrement_weighted_opposite_corner_trace Ω hfinite hpos hd ha hR hs hs1
    fixedLowXRootPowers fixedLowXRootPowers τ hτ m hc hm hmc
  dsimp only at hleft hright
  rw [← hn, hmb] at hleft hright
  have he : derivativeCyclicCorner P F (rawConvexNumeratorVariation Ω ha R τ hτ s) b' =
      derivativeCyclicCorner P F V b' + P * F * P * (D * S * U) * P +
        P * F * P * (U * S * D) * P := by
    simp only [derivativeCyclicCorner, rawConvexNumeratorVariation, V, threeWeightDampedVariation,
      U, D, S, w, v, zero_mul, mul_zero, add_zero, mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
    abel
  dsimp only
  rw [he]
  refine ⟨(hpure.1.add hleft.1).add hright.1, ?_⟩
  rw [operatorTrace_add (hpure.1.add hleft.1) hright.1, operatorTrace_add hpure.1 hleft.1]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add hpure.2 hleft.2) hright.2).trans_eq (by
      dsimp only [rawVariationCornerTraceConstant]; ring))

def rawVariationFullTraceConstant (a : ℝ) (ha : 0 < a)
    (R : ℝ) (q : ℝ≥0) (f : ℝ → ℂ) : ℝ :=
  rawVariationCornerTraceConstant a ha R q f +
    rawReferenceDerivativeCommutatorConstant a ha R f *
      (fixedProductMarkGain 0 .highX (2 * (R - 1)) * rawDerivativeCommutatorConstant a ha) +
    rawReferenceDerivativeCommutatorConstant a ha R f * rawVariationDefectConstant a ha R

theorem rawNumeratorVariation_full_trace_bound {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf' : deriv f 0 = 0)
    (q : ℝ≥0) (hq : ∀ x, ‖deriv f x‖ ≤ q) (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R s : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) (τ : ℝ≥0) (hτ : 0 < τ) :
    let P := positionProjection Ω
    let A' := rawConvexNumeratorVariation Ω ha R τ hτ s
    let b := rawConvexReference (d := d) ha R s
    let b' := (rawConvexDerivativeSymbol (d := d) ha R s).operator volume
    let F := cfc (fun z : ℂ => deriv f z.re) b
    IsTraceClass (F * P * (A' - b' * P)) ∧
      ‖operatorTrace (F * P * (A' - b' * P))‖ ≤
        rawVariationFullTraceConstant a ha R q f * relativeHeatMass Ω hfinite := by
  have hcorner := rawNumeratorVariation_corner_trace_bound hf hcomp hf' q hq Ω hfinite hpos hd
    ha hR hs hs1 τ hτ
  have hF := rawReferenceDerivative_commutator_control hf hcomp hf' Ω hfinite hpos hd ha hR hs hs1
  obtain ⟨_, _, _, _, hFP⟩ := rawReferenceDerivative_symbol_data hf hf' q hq Ω hfinite ha R s
  have hE := rawConvexNumeratorVariation_defect_control Ω hfinite hpos hd ha hR hs hs1 τ hτ
  have hM := rawConvexDerivative_commutator_control Ω hfinite hpos hd ha hR hs hs1
  exact projectionDerivative_full_trace (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (relativeHeatMass_nonneg Ω hfinite hpos hd)
    (rawReferenceDerivativeCommutatorConstant_nonneg ha hR f)
    hFP hF.1 hF.2 hE.1 hE.2 hM.1 hM.2 hcorner.1 hcorner.2

theorem cutoffExponential_rawVariationFullTrace (a : ℝ) (ha : 0 < a)
    (q : ℝ≥0) (f : ℝ → ℂ) :
    CutoffExponentialBound (fullWeightExponent 0 / 32)
      (fun R => rawVariationFullTraceConstant a ha R q f) := by
  have h₁ := (cutoffExponential_rawVariationCornerTrace a ha q f).mono
    (show fullWeightExponent 0 / 32 ≤ fullWeightExponent 0 / 16 by
      linarith only [fullWeightExponent_pos 0])
  have h₂ := (((cutoffExponential_highXGain 0).mul_polynomial
    (cutoffPolynomial_rawReferenceDerivativeCommutator a ha f)
    (show 0 < fullWeightExponent 0 / 4 from div_pos (fullWeightExponent_pos 0) (by norm_num))).const_mul
      (rawDerivativeCommutatorConstant a ha)).mono
        (show fullWeightExponent 0 / 32 ≤ fullWeightExponent 0 / 4 / 2 by
          linarith only [fullWeightExponent_pos 0])
  have h₃ := (cutoffExponential_rawVariation a ha).mul_polynomial
    (cutoffPolynomial_rawReferenceDerivativeCommutator a ha f)
    (show 0 < fullWeightExponent 0 / 16 from div_pos (fullWeightExponent_pos 0) (by norm_num))
  rw [show fullWeightExponent 0 / 16 / 2 = fullWeightExponent 0 / 32 by ring] at h₃
  simpa only [rawVariationFullTraceConstant, mul_comm, mul_left_comm, mul_assoc] using
    (h₁.add h₂).add h₃

end HighDimensionalNeumannPolya
