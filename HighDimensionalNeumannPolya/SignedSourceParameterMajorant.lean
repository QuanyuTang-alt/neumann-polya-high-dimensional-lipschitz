module

public import HighDimensionalNeumannPolya.SignedRelativeParameterBounds
public import HighDimensionalNeumannPolya.SignedRelativeSourceFactors
public import HighDimensionalNeumannPolya.ControlledSignedSourceModels

/-!
A single explicit majorant for the five literal signed source factors.
The majorant is independent of dimension, angular derivative budget,
and the positive imaginary parameter.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

def signedSourceInverseRootBudget (η D : ℝ) : ℝ :=
  η⁻¹ + η⁻¹ ^ 3 * D

def signedSourceEndpointBudget (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) (η D : ℝ) : ℝ :=
  4 * sourcePhysicalRootConstant ε a ha * signedSourceInverseRootBudget η D

def signedSourceXEndpointBudget (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) (η D : ℝ) : ℝ :=
  2 * (1 + (40 * ε + 2)) * signedSourceEndpointBudget ε ha η D

def signedSourceCommonConstant (ε : ℝ≥0) {a : ℝ} (ha : 0 < a)
    (η D k Λ₀ : ℝ) : ℝ :=
  1 + signedSourceEndpointBudget ε ha η D +
    signedSourceXEndpointBudget ε ha η D +
    2 * sourcePhysicalRootConstant ε a ha ^ 2 + sourceWeightPartConstant ε +
    signedRelativeParameterConstant ε ha η D k Λ₀

def signedSourceParameterWeight (M u : ℝ) : ℝ :=
  (1 + M) ^ 2 * u⁻¹ ^ 2

theorem signedSourceParameterWeight_one_le {M u : ℝ} (hM : 0 ≤ M)
    (hu : 0 < u) (hu1 : u ≤ 1) :
    1 ≤ signedSourceParameterWeight M u := by
  have hM2 : 1 ≤ (1 + M) ^ 2 := by nlinarith only [hM, sq_nonneg M]
  have hi : 1 ≤ u⁻¹ := by
    simpa only [one_div, inv_one] using one_div_le_one_div_of_le hu hu1
  have hi2 : 1 ≤ u⁻¹ ^ 2 := by nlinarith only [hi]
  simpa only [signedSourceParameterWeight, one_mul] using
    mul_le_mul hM2 hi2 zero_le_one (zero_le_one.trans hM2)

theorem signedSourceParameterWeight_angular_le {M u : ℝ} (hM : 0 ≤ M)
    (hu : 0 < u) (hu1 : u ≤ 1) :
    1 + M ≤ signedSourceParameterWeight M u := by
  have hi : 1 ≤ u⁻¹ := by
    simpa only [one_div, inv_one] using one_div_le_one_div_of_le hu hu1
  have hi2 : 1 ≤ u⁻¹ ^ 2 := by nlinarith only [hi]
  have hM2 : 1 + M ≤ (1 + M) ^ 2 := by nlinarith only [hM, sq_nonneg M]
  exact hM2.trans (by
    simpa only [mul_one, signedSourceParameterWeight] using
      mul_le_mul_of_nonneg_left hi2 (sq_nonneg (1 + M)))

theorem signedSourceCommonConstant_bounds (ε : ℝ≥0) {a η D k Λ₀ : ℝ}
    (ha : 0 < a) (hη : 0 < η) (hD : 0 ≤ D) (hk : 0 < k) (hΛ₀ : 0 < Λ₀) :
    1 ≤ signedSourceCommonConstant ε ha η D k Λ₀ ∧
      signedSourceEndpointBudget ε ha η D ≤ signedSourceCommonConstant ε ha η D k Λ₀ ∧
      signedSourceXEndpointBudget ε ha η D ≤ signedSourceCommonConstant ε ha η D k Λ₀ ∧
      2 * sourcePhysicalRootConstant ε a ha ^ 2 ≤
        signedSourceCommonConstant ε ha η D k Λ₀ ∧
      sourceWeightPartConstant ε ≤ signedSourceCommonConstant ε ha η D k Λ₀ ∧
      signedRelativeParameterConstant ε ha η D k Λ₀ ≤
        signedSourceCommonConstant ε ha η D k Λ₀ := by
  have hR := sourcePhysicalRootConstant_nonneg ε ha
  have hJ : 0 ≤ signedSourceInverseRootBudget η D := by
    unfold signedSourceInverseRootBudget
    positivity
  have hA : 0 ≤ signedSourceEndpointBudget ε ha η D := by
    unfold signedSourceEndpointBudget
    positivity
  have hX : 0 ≤ signedSourceXEndpointBudget ε ha η D := by
    unfold signedSourceXEndpointBudget
    positivity
  have hH : 0 ≤ 2 * sourcePhysicalRootConstant ε a ha ^ 2 := by positivity
  have hF : 0 ≤ sourceWeightPartConstant ε :=
    (physicalSourceWeightPartFactor (d := 2) ε 0).bound_nonneg
  have hV := signedRelativeParameterConstant_nonneg ε ha hD hk hΛ₀ (η := η)
  unfold signedSourceCommonConstant
  constructor
  · linarith only [hA, hX, hH, hF, hV]
  constructor
  · linarith only [hX, hH, hF, hV]
  constructor
  · linarith only [hA, hH, hF, hV]
  constructor
  · linarith only [hA, hX, hF, hV]
  constructor
  · linarith only [hA, hX, hH, hV]
  · linarith only [hA, hX, hH, hF]

variable {d : ℕ}

theorem controlledSigned_parameter_bounds (ε : ℝ≥0) {a η D k Λ₀ M u : ℝ}
    (ha : 0 < a) (hη : 0 < η) (hD : 0 ≤ D) (hk : 0 < k) (hΛ₀ : 0 < Λ₀)
    (hM : 0 ≤ M) (hu : 0 < u) (hu1 : u ≤ 1)
    (t : ℝ) (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (J : ComplexSourceFactor ε t d) (hJ : J.bound ≤ signedSourceInverseRootBudget η D) :
    let C := signedSourceCommonConstant ε ha η D k Λ₀ * signedSourceParameterWeight M u
    1 ≤ C ∧
      (controlledSignedEndpoint ε ha t b hM hb hv hd J).factor.bound ≤ C ∧
      (controlledSignedXEndpoint ε ha t b hM hb hv hd J).factor.bound ≤ C ∧
      (controlledSignedH (d := d) ε ha t).factor.bound ≤ C ∧
      (controlledSignedWeightPart (d := d) ε t).factor.bound ≤ C ∧
      signedScalarRelativeControlConstant ε a ha M η D (k * u) Λ₀ + 1 ≤ C := by
  let A := signedSourceCommonConstant ε ha η D k Λ₀
  let B := signedSourceParameterWeight M u
  obtain ⟨hA1, hAA, hAX, hAH, hAF, hAV⟩ :=
    signedSourceCommonConstant_bounds ε ha hη hD hk hΛ₀
  have hB1 : 1 ≤ B := signedSourceParameterWeight_one_le hM hu hu1
  have hBa : 1 + M ≤ B := signedSourceParameterWeight_angular_le hM hu hu1
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  have hR := sourcePhysicalRootConstant_nonneg ε ha
  have hX : 0 ≤ 1 + (40 * (ε : ℝ) + 2) := by positivity
  have hendpoint :
      (controlledSignedEndpoint ε ha t b hM hb hv hd J).factor.bound ≤
        signedSourceEndpointBudget ε ha η D * (1 + M) := by
    change 2 * (2 * sourcePhysicalRootConstant ε a ha * (1 + M)) * J.bound ≤ _
    calc
      _ ≤ 2 * (2 * sourcePhysicalRootConstant ε a ha * (1 + M)) *
          signedSourceInverseRootBudget η D :=
        mul_le_mul_of_nonneg_left hJ (by positivity)
      _ = _ := by unfold signedSourceEndpointBudget; ring
  have hxendpoint :
      (controlledSignedXEndpoint ε ha t b hM hb hv hd J).factor.bound ≤
        signedSourceXEndpointBudget ε ha η D * (1 + M) := by
    change 2 * (1 + (40 * (ε : ℝ) + 2)) *
      (controlledSignedEndpoint ε ha t b hM hb hv hd J).factor.bound ≤ _
    exact (mul_le_mul_of_nonneg_left hendpoint (by positivity)).trans_eq (by
      unfold signedSourceXEndpointBudget
      ring)
  have hrel := signedScalarRelativeControlConstant_parameter_bound ε ha hM hD hk hu hu1 hΛ₀
    (η := η)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [one_mul] using mul_le_mul hA1 hB1 zero_le_one hA0
  · exact hendpoint.trans (mul_le_mul hAA hBa (by positivity) hA0)
  · exact hxendpoint.trans (mul_le_mul hAX hBa (by positivity) hA0)
  · change 2 * sourcePhysicalRootConstant ε a ha ^ 2 ≤ A * B
    exact hAH.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hB1 hA0)
  · change sourceWeightPartConstant ε ≤ A * B
    exact hAF.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hB1 hA0)
  · exact hrel.trans (by
      simpa only [B, signedSourceParameterWeight, mul_assoc] using
        mul_le_mul_of_nonneg_right hAV hB0)

end HighDimensionalNeumannPolya
