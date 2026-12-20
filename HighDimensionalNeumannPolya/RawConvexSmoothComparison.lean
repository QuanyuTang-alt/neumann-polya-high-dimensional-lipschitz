module

public import HighDimensionalNeumannPolya.RawConvexReferenceSymbols
public import HighDimensionalNeumannPolya.RawConvexPositionProfiles

/-!
The raw numerator has two actual Hilbert--Schmidt defects and a smooth
functional comparison. All scalar budgets are independent of the domain,
dimension and interpolation parameter. Only d >= 4 is needed.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def rawCoefficientCommutatorBound (a : ℝ) (ha : 0 < a) (z : FixedProductPowers) : ℝ :=
  Real.sqrt (rawConvexCommutatorSquareConstant a ha ⟨z, 1, 0⟩)

def rawConvexDampedConstant (a : ℝ) (ha : 0 < a) : ℝ :=
  Real.sqrt (rawConvexProfileSquareConstant a ha
    ⟨fixedLowXRootPowers, 1, 0⟩ ⟨fixedLowXRootPowers, 1, 0⟩ .damped)

def rawConvexDefectConstant (a : ℝ) (ha : 0 < a) (R : ℝ) : ℝ :=
  let b := rawCoefficientNormBound (2 * R)
  let c := rawCoefficientCommutatorBound a ha
  ((b fixedLowXRootPowers * b fixedLowXSquarePowers + b fixedLowXXRootPowers) *
    c fixedLowXRootPowers) +
    b fixedLowXRootPowers * c fixedLowXXRootPowers +
    b fixedLowXRootPowers ^ 2 * c fixedLowXSquarePowers + rawConvexDampedConstant a ha

def rawConvexReferenceCommutatorConstant (a : ℝ) (ha : 0 < a) (R : ℝ) : ℝ :=
  let b := rawCoefficientNormBound (2 * R)
  let c := rawCoefficientCommutatorBound a ha
  2 * (b fixedLowXXRootPowers * c fixedLowXRootPowers +
    c fixedLowXXRootPowers * b fixedLowXRootPowers) +
    2 * b fixedLowXRootPowers * b fixedLowXSquarePowers * c fixedLowXRootPowers +
    b fixedLowXRootPowers ^ 2 * c fixedLowXSquarePowers

def rawConvexSmoothDefectConstant (a : ℝ) (ha : 0 < a) (R : ℝ) (f : ℝ → ℂ) : ℝ :=
  (3 * (2 * Real.pi)⁻¹ * (∫ u : ℝ, ‖angularFourierTransform (deriv f) u‖)) *
    (2 * rawConvexDefectConstant a ha R + rawConvexReferenceCommutatorConstant a ha R)

theorem cutoffPolynomial_rawConvexDefect (a : ℝ) (ha : 0 < a) :
    CutoffPolynomialBound (rawConvexDefectConstant a ha) := by
  have hb (z) := (cutoffPolynomial_rawCoefficientNormBound z).double
  have hc (z) := CutoffPolynomialBound.const (rawCoefficientCommutatorBound a ha z)
  exact (((((hb _).mul (hb _)).add (hb _)).mul (hc _)).add
    ((hb _).mul (hc _)) |>.add (((hb _).pow 2).mul (hc _))).add
      (CutoffPolynomialBound.const (rawConvexDampedConstant a ha))

theorem cutoffPolynomial_rawConvexReferenceCommutator (a : ℝ) (ha : 0 < a) :
    CutoffPolynomialBound (rawConvexReferenceCommutatorConstant a ha) := by
  have hb (z) := (cutoffPolynomial_rawCoefficientNormBound z).double
  have hc (z) := CutoffPolynomialBound.const (rawCoefficientCommutatorBound a ha z)
  exact (((CutoffPolynomialBound.const 2).mul
    (((hb _).mul (hc _)).add ((hc _).mul (hb _)))).add
    ((((CutoffPolynomialBound.const 2).mul (hb _)).mul (hb _)).mul (hc _))).add
      (((hb _).pow 2).mul (hc _))

theorem cutoffPolynomial_rawConvexSmoothDefect (a : ℝ) (ha : 0 < a) (f : ℝ → ℂ) :
    CutoffPolynomialBound (fun R => rawConvexSmoothDefectConstant a ha R f) :=
  (CutoffPolynomialBound.const _).mul
    (((CutoffPolynomialBound.const 2).mul (cutoffPolynomial_rawConvexDefect a ha)).add
      (cutoffPolynomial_rawConvexReferenceCommutator a ha))

variable {d : ℕ}

theorem rawConvexNumerator_budgets {a R s : ℝ} (ha : 0 < a)
    (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    let letter := rawConvexCoefficientLetter (d := d) ha hR hs hs1
    threeWeightDefectBudget (letter fixedLowXRootPowers) (letter fixedLowXXRootPowers)
      (letter fixedLowXSquarePowers) (rawConvexDampedConstant a ha) =
        rawConvexDefectConstant a ha R ∧
    threeWeightReferenceBudget (letter fixedLowXRootPowers) (letter fixedLowXXRootPowers)
      (letter fixedLowXSquarePowers) = rawConvexReferenceCommutatorConstant a ha R := by
  dsimp only
  constructor
  · simp only [threeWeightDefectBudget, rawConvexCoefficientLetter_bound,
      rawConvexCoefficientLetter_commutatorBound, rawConvexDefectConstant,
      rawCoefficientCommutatorBound]
  · simp only [threeWeightReferenceBudget, projectionCommutatorBudget, projectionProductBudget,
      rawConvexCoefficientLetter_bound, rawConvexCoefficientLetter_commutatorBound,
      rawConvexReferenceCommutatorConstant, rawCoefficientCommutatorBound]
    ring

theorem rawConvexDamped_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a s : ℝ}
    (ha : 0 < a) (R : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) (τ : ℝ≥0) (hτ : 0 < τ) :
    let U := rawConvexCoefficientOperator (d := d) ha R fixedLowXRootPowers s
    IsHilbertSchmidt (U * dampedPositionOperator Ω τ hτ * U) ∧
      hilbertSchmidtNorm (U * dampedPositionOperator Ω τ hτ * U) ≤
        rawConvexDampedConstant a ha * Real.sqrt (relativeHeatMass Ω hfinite) := by
  have h := rawConvexProfileOperator_hilbertSchmidt_bound Ω hfinite hpos hd ha R hs hs1
    ⟨fixedLowXRootPowers, 1, 0⟩ ⟨fixedLowXRootPowers, 1, 0⟩ τ hτ .damped
  dsimp only at h ⊢
  rw [rawConvexProfileOperator_damped_eq, rawConvexCoefficientOperator_symbol] at h
  simpa only [rawConvexDampedConstant, PositionKernelKind.amplitude, mul_one] using h

theorem rawConvexDampedNumerator_defect_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R s : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) (τ : ℝ≥0) (hτ : 0 < τ) :
    let A := rawConvexDampedNumerator Ω ha R τ hτ s
    let b := rawConvexReference (d := d) ha R s
    IsHilbertSchmidt (A - b * positionProjection Ω) ∧
      hilbertSchmidtNorm (A - b * positionProjection Ω) ≤
        rawConvexDefectConstant a ha R * Real.sqrt (relativeHeatMass Ω hfinite) := by
  let letter := rawConvexCoefficientLetter (d := d) ha hR hs hs1
  have hc := rawConvexCoefficientLetter_controlled Ω hfinite hpos hd ha hR hs hs1
  have hL := rawConvexDamped_control Ω hfinite hpos hd ha R hs hs1 τ hτ
  have h := threeWeight_defect_control (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (relativeHeatMass_nonneg Ω hfinite hpos hd)
    (letter fixedLowXRootPowers) (letter fixedLowXXRootPowers) (letter fixedLowXSquarePowers)
    (hc _) (hc _) (hc _) hL.1 hL.2
  have hb := rawConvexNumerator_budgets (d := d) ha hR hs hs1
  dsimp only at hb
  dsimp only [letter] at h
  rw [hb.1] at h
  simpa only [rawConvexCoefficientLetter_operator, rawConvexDampedNumerator,
    rawConvexReference] using h

theorem rawConvexReference_commutator_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R s : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    let P := positionProjection Ω
    let b := rawConvexReference (d := d) ha R s
    IsHilbertSchmidt (b * P - P * b) ∧ hilbertSchmidtNorm (b * P - P * b) ≤
      rawConvexReferenceCommutatorConstant a ha R * Real.sqrt (relativeHeatMass Ω hfinite) := by
  let letter := rawConvexCoefficientLetter (d := d) ha hR hs hs1
  have hc := rawConvexCoefficientLetter_controlled Ω hfinite hpos hd ha hR hs hs1
  have h := threeWeight_reference_commutator_control (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (relativeHeatMass_nonneg Ω hfinite hpos hd)
    (letter fixedLowXRootPowers) (letter fixedLowXXRootPowers) (letter fixedLowXSquarePowers)
    (hc _) (hc _) (hc _)
  have hb := rawConvexNumerator_budgets (d := d) ha hR hs hs1
  dsimp only at hb
  dsimp only [letter] at h
  rw [hb.2] at h
  simpa only [rawConvexCoefficientLetter_operator, rawConvexReference] using h

set_option maxHeartbeats 800000 in
theorem rawConvexDampedNumerator_smooth_control {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf₀ : f 0 = 0)
    (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R s : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) (τ : ℝ≥0) (hτ : 0 < τ) :
    let P := positionProjection Ω
    let A := rawConvexDampedNumerator Ω ha R τ hτ s
    let b := rawConvexReference (d := d) ha R s
    IsHilbertSchmidt (cfc (fun z : ℂ => f z.re) A - cfc (fun z : ℂ => f z.re) b * P) ∧
      hilbertSchmidtNorm (cfc (fun z : ℂ => f z.re) A -
        cfc (fun z : ℂ => f z.re) b * P) ≤
          rawConvexSmoothDefectConstant a ha R f * Real.sqrt (relativeHeatMass Ω hfinite) := by
  let letter := rawConvexCoefficientLetter (d := d) ha hR hs hs1
  have hc := rawConvexCoefficientLetter_controlled Ω hfinite hpos hd ha hR hs hs1
  have hL := rawConvexDamped_control Ω hfinite hpos hd ha R hs hs1 τ hτ
  have hsa z : IsSelfAdjoint (letter z).operator := by
    rw [rawConvexCoefficientLetter_operator]
    exact rawConvexCoefficientOperator_selfAdjoint ha R s z
  have hsL := (dampedPositionOperator_selfAdjoint Ω hτ).conjugate_self
    (rawConvexCoefficientOperator_selfAdjoint (d := d) ha R s fixedLowXRootPowers)
  have h := threeWeight_smooth_control hf hcomp hf₀ (positionProjection_selfAdjoint Ω)
    (positionProjection_idempotent Ω) (norm_positionProjection_le Ω)
    (norm_positionComplement_le Ω) (relativeHeatMass_nonneg Ω hfinite hpos hd)
    (letter fixedLowXRootPowers) (letter fixedLowXXRootPowers) (letter fixedLowXSquarePowers)
    (hc _) (hc _) (hc _) (hsa _) (hsa _) (hsa _) hsL hL.1 hL.2
  have hb := rawConvexNumerator_budgets (d := d) ha hR hs hs1
  dsimp only at hb
  dsimp only [letter] at h
  rw [hb.1, hb.2] at h
  simpa only [rawConvexCoefficientLetter_operator, rawConvexDampedNumerator,
    rawConvexReference, rawConvexSmoothDefectConstant] using h

theorem rawConvexDampedNumerator_isHilbertSchmidt (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R s : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) (τ : ℝ≥0) (hτ : 0 < τ) :
    IsHilbertSchmidt (rawConvexDampedNumerator Ω ha R τ hτ s) := by
  have hD := rawConvexDampedNumerator_defect_control Ω hfinite hpos hd ha hR hs hs1 τ hτ
  have hM := supportedSymbol_position_isHilbertSchmidt Ω hfinite
    (rawConvexReferenceSymbol ha R s) (frozenFrequencyRadius 0 ((d : ℝ) / 2) 0)
    (rawConvexReferenceSymbol_supported ha R s)
  rw [rawConvexReferenceSymbol_operator] at hM
  simpa only [sub_add_cancel] using hD.1.add hM

end HighDimensionalNeumannPolya
