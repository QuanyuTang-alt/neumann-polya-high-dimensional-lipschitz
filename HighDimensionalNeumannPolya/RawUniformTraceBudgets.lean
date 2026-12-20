module

public import HighDimensionalNeumannPolya.RawRadialTraceTail
public import HighDimensionalNeumannPolya.UniformCutoffBounds

/-!
The actual raw relative derivative budget is uniformly exponentially small
for every test family with two uniformly bounded Fourier trace constants.
No choice of a dimension-dependent or test-dependent decay constant occurs.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal ContDiff

namespace HighDimensionalNeumannPolya

variable {ι : Type*}

theorem uniformCutoffPolynomial_rawPrefixTrace (a : ℝ) (ha : 0 < a)
    (C : ι → RawIncrementPowers → ℝ → ℝ)
    (hC : ∀ z, UniformCutoffPolynomialBound (fun i R => C i z R))
    (z : RawIncrementPowers) (us : List FixedProductPowers) :
    UniformCutoffPolynomialBound
      (fun i R => rawPrefixTraceBudget a ha R (fun v => C i v R) z us) := by
  induction us generalizing z with
  | nil => exact UniformCutoffPolynomialBound.of_scalar (CutoffPolynomialBound.const 0)
  | cons u us ih =>
    exact (((hC z).mul
      (UniformCutoffPolynomialBound.of_scalar (CutoffPolynomialBound.const _))).mul
        (UniformCutoffPolynomialBound.of_scalar (cutoffPolynomial_rawWordProduct us))).add
          (ih (z.advance u))

theorem uniformCutoffPolynomial_rawReferenceDerivative (a : ℝ) (ha : 0 < a)
    (f : ι → ℝ → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ i, smoothTraceFourierConstant (f i) ≤ K) :
    UniformCutoffPolynomialBound
      (fun i R => rawReferenceDerivativeCommutatorConstant a ha R (f i)) :=
  (UniformCutoffPolynomialBound.param hK
    (fun i => by rw [abs_of_nonneg (smoothTraceFourierConstant_nonneg _)]; exact hF i)).mul
      (UniformCutoffPolynomialBound.of_scalar (cutoffPolynomial_rawConvexReferenceCommutator a ha))

theorem uniformCutoffPolynomial_rawIncrementDerivative (a : ℝ) (ha : 0 < a)
    (f : ι → ℝ → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ i, smoothTraceFourierConstant (f i) ≤ K)
    (q : ℝ≥0) (z : RawIncrementPowers) :
    UniformCutoffPolynomialBound (fun i R => rawIncrementDerivativeConstant a ha R z q (f i)) :=
  (UniformCutoffPolynomialBound.of_scalar (CutoffPolynomialBound.const _)).add
    ((UniformCutoffPolynomialBound.param hK (fun i => by
      rw [abs_of_nonneg (smoothTraceFourierConstant_nonneg _)]; exact hF i)).mul
        (UniformCutoffPolynomialBound.of_scalar
          ((CutoffPolynomialBound.const _).add
            (cutoffPolynomial_rawReferenceNorm.mul (CutoffPolynomialBound.const _)))))

theorem uniformCutoffPolynomial_rawSplitTrace (a : ℝ) (ha : 0 < a)
    (f : ι → ℝ → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ i, smoothTraceFourierConstant (f i) ≤ K)
    (q : ℝ≥0) (z : RawIncrementPowers) (us vs : List FixedProductPowers) :
    UniformCutoffPolynomialBound (fun i R => rawSplitTraceConstant a ha R z us vs q (f i)) := by
  have href := uniformCutoffPolynomial_rawReferenceDerivative a ha f hK hF
  have hder (v) := uniformCutoffPolynomial_rawIncrementDerivative a ha f hK hF q v
  exact (((UniformCutoffPolynomialBound.of_scalar
    ((CutoffPolynomialBound.const _).mul (cutoffPolynomial_rawPrefixTrace a ha _ z us))).add
      ((UniformCutoffPolynomialBound.of_scalar (CutoffPolynomialBound.const _)).mul href)).mul
        (UniformCutoffPolynomialBound.of_scalar (cutoffPolynomial_rawWordProduct vs))).add
          (uniformCutoffPolynomial_rawPrefixTrace a ha
            (fun i v R => rawIncrementDerivativeConstant a ha R v q (f i)) hder
              (us.foldl RawIncrementPowers.advance z) vs)

theorem uniformCutoffPolynomial_rawPureVariation (a : ℝ) (ha : 0 < a)
    (f : ι → ℝ → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ i, smoothTraceFourierConstant (f i) ≤ K) (q : ℝ≥0) :
    UniformCutoffPolynomialBound (fun i R => rawPureVariationTraceConstant a ha R q (f i)) := by
  have h (w us vs) := uniformCutoffPolynomial_rawSplitTrace a ha f hK hF q
    (rawIncrementPowers w) us vs
  exact (((h _ _ _).add (h _ _ _)).add (h _ _ _)).add (h _ _ _) |>.add
    (((h _ _ _).add (h _ _ _)).add (h _ _ _))

theorem uniformCutoffPolynomial_rawLinear (a : ℝ) (ha : 0 < a)
    (f : ι → ℝ → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ i, smoothTraceFourierConstant (f i) ≤ K)
    (q : ℝ≥0) (z : RawIncrementPowers) :
    UniformCutoffPolynomialBound
      (fun i R => rawIncrementLinearPolynomialConstant a ha R z q (f i)) := by
  have hd (v) := uniformCutoffPolynomial_rawIncrementDerivative a ha f hK hF q v
  have hp (us) := uniformCutoffPolynomial_rawPrefixTrace a ha
    (fun i v R => rawIncrementDerivativeConstant a ha R v q (f i)) hd z us
  exact (((hp _).add (hp _)).add (hp _)).add
    ((hd z).mul (UniformCutoffPolynomialBound.of_scalar (CutoffPolynomialBound.const _)))

theorem uniformCutoffExponential_rawLinearTrace (a : ℝ) (ha : 0 < a)
    (f : ι → ℝ → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ i, smoothTraceFourierConstant (f i) ≤ K)
    (q : ℝ≥0) (z : RawIncrementPowers) :
    UniformCutoffExponentialBound (fullWeightExponent 0 / 8)
      (fun i R => rawIncrementLinearTraceConstant a ha R z q (f i)) := by
  have h₁ := (UniformCutoffExponentialBound.of_scalar (cutoffExponential_highXGain 0)).mul_polynomial
    (uniformCutoffPolynomial_rawLinear a ha f hK hF q z)
    (show 0 < fullWeightExponent 0 / 4 from div_pos (fullWeightExponent_pos 0) (by norm_num))
  rw [show fullWeightExponent 0 / 4 / 2 = fullWeightExponent 0 / 8 by ring] at h₁
  have h₂ := (UniformCutoffExponentialBound.of_scalar (ι := ι)
    (cutoffExponential_rawProfileGain.const_mul
      ((q : ℝ) * rawConvexProfileTraceConstant a ha (z.val.advance fixedLowXRootPowers)
        ⟨fixedLowXRootPowers, 1, 0⟩ .damped))).mono
          (show fullWeightExponent 0 / 8 ≤ fullWeightExponent 0 / 4 by
            linarith only [fullWeightExponent_pos 0])
  simpa only [rawIncrementLinearTraceConstant, mul_comm] using h₁.add h₂

theorem uniformCutoffExponential_rawCornerTrace (a : ℝ) (ha : 0 < a)
    (f : ι → ℝ → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ i, smoothTraceFourierConstant (f i) ≤ K) (q : ℝ≥0) :
    UniformCutoffExponentialBound (fullWeightExponent 0 / 16)
      (fun i R => rawVariationCornerTraceConstant a ha R q (f i)) := by
  have h₁ := ((UniformCutoffExponentialBound.of_scalar
    (cutoffExponential_highXGain 0)).mul_polynomial
      (uniformCutoffPolynomial_rawPureVariation a ha f hK hF q)
      (show 0 < fullWeightExponent 0 / 4 from div_pos (fullWeightExponent_pos 0) (by norm_num))).mono
        (show fullWeightExponent 0 / 16 ≤ fullWeightExponent 0 / 4 / 2 by
          linarith only [fullWeightExponent_pos 0])
  have h₂ := (UniformCutoffExponentialBound.of_scalar (ι := ι)
    (cutoffExponential_rawProfileGain.const_mul
      ((q : ℝ) * rawIncrementSingleTraceConstant a ha fixedLowXRootPowers fixedLowXRootPowers))).mono
        (show fullWeightExponent 0 / 16 ≤ fullWeightExponent 0 / 4 by
          linarith only [fullWeightExponent_pos 0])
  have h₃ := ((UniformCutoffExponentialBound.of_scalar
    cutoffExponential_rawProfileRootGain).mul_polynomial
      (uniformCutoffPolynomial_rawReferenceDerivative a ha f hK hF)
      (show 0 < fullWeightExponent 0 / 8 from div_pos (fullWeightExponent_pos 0) (by norm_num))).const_mul
        (rawIncrementDampedConstant a ha fixedLowXRootPowers fixedLowXRootPowers)
  rw [show fullWeightExponent 0 / 8 / 2 = fullWeightExponent 0 / 16 by ring] at h₃
  simpa only [rawVariationCornerTraceConstant, mul_comm, mul_left_comm, mul_assoc] using
    h₁.add ((h₂.add h₃).const_mul 2)

theorem uniformCutoffExponential_rawFullTrace (a : ℝ) (ha : 0 < a)
    (f : ι → ℝ → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ i, smoothTraceFourierConstant (f i) ≤ K) (q : ℝ≥0) :
    UniformCutoffExponentialBound (fullWeightExponent 0 / 32)
      (fun i R => rawVariationFullTraceConstant a ha R q (f i)) := by
  have href := uniformCutoffPolynomial_rawReferenceDerivative a ha f hK hF
  have h₁ := (uniformCutoffExponential_rawCornerTrace a ha f hK hF q).mono
    (show fullWeightExponent 0 / 32 ≤ fullWeightExponent 0 / 16 by
      linarith only [fullWeightExponent_pos 0])
  have h₂ := (((UniformCutoffExponentialBound.of_scalar
    (cutoffExponential_highXGain 0)).mul_polynomial href
      (show 0 < fullWeightExponent 0 / 4 from div_pos (fullWeightExponent_pos 0) (by norm_num))).const_mul
        (rawDerivativeCommutatorConstant a ha)).mono
          (show fullWeightExponent 0 / 32 ≤ fullWeightExponent 0 / 4 / 2 by
            linarith only [fullWeightExponent_pos 0])
  have h₃ := (UniformCutoffExponentialBound.of_scalar
    (cutoffExponential_rawVariation a ha)).mul_polynomial href
      (show 0 < fullWeightExponent 0 / 16 from div_pos (fullWeightExponent_pos 0) (by norm_num))
  rw [show fullWeightExponent 0 / 16 / 2 = fullWeightExponent 0 / 32 by ring] at h₃
  simpa only [rawVariationFullTraceConstant, mul_comm, mul_left_comm, mul_assoc] using
    (h₁.add h₂).add h₃

theorem uniformCutoffPolynomial_rawSmoothDerivativeDefect (a : ℝ) (ha : 0 < a)
    (f : ι → ℝ → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ i, smoothTraceFourierConstant (f i) ≤ K) :
    UniformCutoffPolynomialBound (fun i R => rawConvexSmoothDefectConstant a ha R (deriv (f i))) := by
  have hp := (UniformCutoffPolynomialBound.of_scalar
    (CutoffPolynomialBound.const 3)).mul
      (UniformCutoffPolynomialBound.param hK (fun i => by
        rw [abs_of_nonneg (smoothTraceFourierConstant_nonneg _)]; exact hF i))
  have hg := UniformCutoffPolynomialBound.of_scalar (ι := ι)
    (((CutoffPolynomialBound.const 2).mul (cutoffPolynomial_rawConvexDefect a ha)).add
      (cutoffPolynomial_rawConvexReferenceCommutator a ha))
  simpa only [rawConvexSmoothDefectConstant, smoothTraceFourierConstant, mul_assoc] using hp.mul hg

theorem uniformCutoffExponential_rawDerivativeTaylor (a : ℝ) (ha : 0 < a)
    (τ : ℝ≥0) (q : ℝ≥0) (f : ι → ℝ → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ i, smoothTraceFourierConstant (f i) ≤ K) :
    UniformCutoffExponentialBound (fullWeightExponent 0 / 16)
      (fun i R => rawDerivativeTaylorConstant a ha R τ q (f i)) := by
  have hη : 0 < fullWeightExponent 0 / 8 := div_pos (fullWeightExponent_pos 0) (by norm_num)
  have hroot := (cutoffExponential_rawHighXDefect a ha convexHighXRootPowers τ).sq
  rw [show 2 * (fullWeightExponent 0 / 16) = fullWeightExponent 0 / 8 by ring] at hroot
  have hp := ((cutoffPolynomial_rawDerivativeNorm.sqrt).mul
    (CutoffPolynomialBound.const (Real.sqrt a)⁻¹)).pow 2
  have hparam := UniformCutoffPolynomialBound.param hK (fun i => by
    rw [abs_of_nonneg (smoothTraceFourierConstant_nonneg _)]; exact hF i)
  have h₁ := (UniformCutoffExponentialBound.of_scalar hroot).mul_polynomial
    (hparam.mul (UniformCutoffPolynomialBound.of_scalar hp)) hη
  have hl := ((uniformCutoffExponential_rawLinearTrace a ha f hK hF q
    rawDerivativeQuadraticPowers).const_mul 4).add
      ((uniformCutoffExponential_rawLinearTrace a ha f hK hF q
        rawDerivativeQuarticPowers).const_mul 3)
  have h₂ := hl.mono (show fullWeightExponent 0 / 16 ≤ fullWeightExponent 0 / 8 by
    linarith only [fullWeightExponent_pos 0])
  rw [show fullWeightExponent 0 / 8 / 2 = fullWeightExponent 0 / 16 by ring] at h₁
  simpa only [rawDerivativeTaylorConstant, rawDerivativeLinearTraceConstant, div_eq_mul_inv,
    mul_pow, mul_comm, mul_left_comm, mul_assoc] using h₁.add h₂

theorem uniformCutoffExponential_rawRelativeDerivative (a : ℝ) (ha : 0 < a)
    (τ : ℝ≥0) (p q : ℝ≥0) (f : ι → ℝ → ℂ) {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hF : ∀ i, smoothTraceFourierConstant (f i) ≤ K)
    (hDF : ∀ i, smoothTraceFourierConstant (deriv (f i)) ≤ L) :
    UniformCutoffExponentialBound (fullWeightExponent 0 / 32)
      (fun i R => rawRelativeDerivativeConstant a ha R τ p q (f i)) := by
  have hgeom := uniformCutoffPolynomial_rawSmoothDerivativeDefect a ha f hK hF
  have h₁ := (UniformCutoffExponentialBound.of_scalar
    (cutoffExponential_rawVariation a ha)).mul_polynomial hgeom
      (show 0 < fullWeightExponent 0 / 16 from div_pos (fullWeightExponent_pos 0) (by norm_num))
  have h₂ := uniformCutoffExponential_rawFullTrace a ha f hK hF p
  have h₃ := ((UniformCutoffExponentialBound.of_scalar
    (cutoffExponential_highXGain 0)).mul_polynomial
      (hgeom.mul (UniformCutoffPolynomialBound.of_scalar
        (CutoffPolynomialBound.const (rawDerivativeCommutatorConstant a ha))))
      (show 0 < fullWeightExponent 0 / 4 from div_pos (fullWeightExponent_pos 0) (by norm_num))).mono
        (show fullWeightExponent 0 / 32 ≤ fullWeightExponent 0 / 4 / 2 by
          linarith only [fullWeightExponent_pos 0])
  have h₄ := (uniformCutoffExponential_rawDerivativeTaylor a ha τ q
    (fun i => deriv (f i)) hL hDF).mono
      (show fullWeightExponent 0 / 32 ≤ fullWeightExponent 0 / 16 by
        linarith only [fullWeightExponent_pos 0])
  rw [show fullWeightExponent 0 / 16 / 2 = fullWeightExponent 0 / 32 by ring] at h₁
  exact ((h₁.add h₂).add h₃).add h₄

end HighDimensionalNeumannPolya
