module

public import HighDimensionalNeumannPolya.CompactSeparatedApproximation

/-!
A globally C1-small scalar error supported in the original radial band
gives an actual multiplier of norm at most eta and a position commutator
of Hilbert--Schmidt norm at most C eta sqrt(B). The constant is independent
of physical dimension, domain, frame, translation and scalar parameter.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Polynomial ContDiff InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def physicalScalarPullback (ε : ℝ≥0) (t : ℝ) (r : Point d)
    (F : (Fin 5 → ℝ) → ℝ) (y : Point d) : ℝ :=
  F (physicalScalarCoordinates ε ((d : ℝ) / 2) t r y)

theorem contDiff_physicalScalarPullback (ε : ℝ≥0) (t : ℝ) (r : Point d)
    {F : (Fin 5 → ℝ) → ℝ} (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (physicalScalarPullback ε t r F) :=
  hF.comp ((contDiff_physicalScalarCoordinates ε ((d : ℝ) / 2) t r).of_le (by norm_num))

theorem physicalScalarPullback_supported (ε : ℝ≥0) (t H : ℝ) (r : Point d)
    {F : (Fin 5 → ℝ) → ℝ} (hF : ∀ v, v 0 < -H → F v = 0) :
    PhysicalSupported 0 H (physicalScalarPullback ε t r F) := by
  intro y hy
  apply hF
  change (d : ℝ) / 2 - ‖y‖ ^ 2 < -H
  have hz : physicalRegularization (0 : ℝ≥0) y = 0 := by
    simp only [physicalRegularization, regularization, NNReal.coe_zero, mul_zero, zero_mul]
  rw [physicalXSymbol, hz, add_zero] at hy
  linarith only [hy]

theorem physicalScalarPullback_polynomial_control (ε : ℝ≥0) (t H : ℝ)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    {F : (Fin 5 → ℝ) → ℝ} (hF : ContDiff ℝ 1 F) {η : ℝ} (hη : 0 ≤ η)
    (hval : ∀ v, |F v| ≤ η) (hder : ∀ v, ‖fderiv ℝ F v‖ ≤ η) :
    PhysicalPolynomialControl 0 H 1 (η * (2 + 42 * ε))
      (physicalScalarPullback ε t r F) := by
  intro e he ξ _
  let B := endpointPolynomialBase (0 : ℝ≥0) e ξ
  have hB : 1 ≤ B := endpointPolynomialBase_one_le 0 e ξ
  have hcoord : |⟪physicalMomentum ξ, e⟫_ℝ| ≤ B := by
    unfold B endpointPolynomialBase
    linarith only [abs_nonneg (shellX d 0 ξ), regularization_nonneg 0 ξ]
  have hrn := norm_translation_le ε r hr
  have hcoef : 2 * |⟪physicalMomentum ξ, e⟫_ℝ| + 40 * ε + ‖r‖ ≤
      (2 + 42 * ε) * B := by
    have heps := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 42 * (ε : ℝ))
    nlinarith only [hcoord, hrn, heps]
  have hCB : 1 ≤ (2 + 42 * ε) * B := by
    have heps : 0 ≤ 42 * (ε : ℝ) * B :=
      mul_nonneg (by positivity) (le_trans zero_le_one hB)
    nlinarith only [hB, heps]
  simp only [pow_one]
  constructor
  · exact (hval _).trans (by
      change η ≤ η * (2 + 42 * ε) * B
      nlinarith only [mul_le_mul_of_nonneg_left hCB hη])
  · have hd := physicalScalarApproximation_direction_le ε ((d : ℝ) / 2) t r
      (physicalMomentum ξ) e he (hF.differentiable (by norm_num) _) hη (hder _)
    exact hd.trans ((mul_le_mul_of_nonneg_left hcoef hη).trans_eq (by ring))

def physicalScalarPullbackSymbol (ε : ℝ≥0) (t : ℝ) (r : Point d)
    (F : (Fin 5 → ℝ) → ℝ) (hF : ContDiff ℝ 1 F) (η : ℝ≥0)
    (hval : ∀ v, |F v| ≤ η) : BoundedSymbol (Point d) where
  symbol ξ := (physicalScalarPullback ε t r F (physicalMomentum ξ) : ℂ)
  measurable := Complex.continuous_ofReal.measurable.comp
    (contDiff_physicalRealSymbol (contDiff_physicalScalarPullback ε t r hF)).continuous.measurable
  bound := η
  norm_le ξ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hval _

def scalarPullbackHeatConstant (ε : ℝ≥0) (H : ℝ) : ℝ :=
  (6 + 4 / tailHeatDeficit 1) * supportedPolynomialMassBound 0 1 (2 + 42 * ε) H

theorem scalarPullbackHeatConstant_nonneg (ε : ℝ≥0) (H : ℝ) :
    0 ≤ scalarPullbackHeatConstant ε H :=
  mul_nonneg (add_nonneg (by norm_num)
    (div_nonneg (by norm_num) (tailHeatDeficit_pos (by norm_num : (0 : ℝ) < 1)).le))
      (supportedPolynomialMassBound_nonneg 0 1 _ H)

theorem physicalScalarPullbackSymbol_commutator_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) (t : ℝ) {H : ℝ} (hH : 0 ≤ H)
    (hp : 2 * |H| ≤ (d : ℝ) / 2) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (F : (Fin 5 → ℝ) → ℝ) (hF : ContDiff ℝ 1 F) (η : ℝ≥0)
    (hval : ∀ v, |F v| ≤ η) (hder : ∀ v, ‖fderiv ℝ F v‖ ≤ η)
    (hs : ∀ v, v 0 < -H → F v = 0) :
    IsHilbertSchmidt (positionCommutator Ω
      (physicalScalarPullbackSymbol ε t r F hF η hval)) ∧
      hilbertSchmidtNorm (positionCommutator Ω
        (physicalScalarPullbackSymbol ε t r F hF η hval)) ≤
          η * Real.sqrt (scalarPullbackHeatConstant ε H) *
            Real.sqrt (relativeHeatMass Ω hfinite) := by
  have hf := contDiff_physicalScalarPullback ε t r hF
  have hsupport := physicalScalarPullback_supported ε t H r hs
  have hC : 0 ≤ (η : ℝ) * (2 + 42 * ε) := by positivity
  have hcontrol := physicalScalarPullback_polynomial_control ε t H r hr hF
    η.coe_nonneg hval hder
  have hp' : 2 * (|H| + 40 * (0 : ℝ≥0) + 1600 * ((0 : ℝ≥0) : ℝ) ^ 2) ≤
      (d : ℝ) / 2 := by simpa only [NNReal.coe_zero, mul_zero, zero_pow (by decide : 2 ≠ 0),
        add_zero] using hp
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  let C := supportedPolynomialMassBound 0 1 ((η : ℝ) * (2 + 42 * ε)) H
  have hCn : 0 ≤ C := supportedPolynomialMassBound_nonneg 0 1 _ H
  have hheat := physicalRealSymbolCommutator_heat_le Ω hfinite hpos (by omega : 0 < d)
    hf (hsupport.integrable_squares hf hC hcontrol hp' e he).1
    (physicalScalarPullbackSymbol ε t r F hF η hval) (fun _ => rfl) hCn hCn
    (hsupport.normalized_squares_le hd hf hC hcontrol hH le_rfl hp' e he).1
    (fun e he => ⟨(hsupport.integrable_squares hf hC hcontrol hp' e he).2,
      (hsupport.normalized_squares_le hd hf hC hcontrol hH le_rfl hp' e he).2⟩)
  have hheat' : hilbertSchmidtSq (positionCommutator Ω
      (physicalScalarPullbackSymbol ε t r F hF η hval)) ≤
        ENNReal.ofReal ((η : ℝ) ^ 2 * scalarPullbackHeatConstant ε H *
          relativeHeatMass Ω hfinite) := by
    apply hheat.trans_eq
    congr 1
    dsimp only [C, scalarPullbackHeatConstant, supportedPolynomialMassBound, relativeHeatMass]
    ring
  have hK := scalarPullbackHeatConstant_nonneg ε H
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd
  refine ⟨hheat'.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  apply hilbertSchmidtNorm_le_scale_sqrt (mul_nonneg η.coe_nonneg (Real.sqrt_nonneg _))
  have h := hilbertSchmidtNorm_sq_le_of_bound
    (mul_nonneg (mul_nonneg (sq_nonneg (η : ℝ)) hK) hB) hheat'
  simpa only [mul_pow, Real.sq_sqrt hK, mul_assoc] using h

end HighDimensionalNeumannPolya
