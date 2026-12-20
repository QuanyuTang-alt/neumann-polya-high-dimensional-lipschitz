module

public import HighDimensionalNeumannPolya.ScalarApproximationCommutator
public import HighDimensionalNeumannPolya.FrameCompactRadialWeights

/-!
The actual scalar error pulled back by an orthogonal frame. Its radial
support and directional polynomial estimate use the original constants.
The resulting position commutator has a dimension independent heat bound.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Polynomial ContDiff InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def framePhysicalScalarPullback (ε : ℝ≥0) (t : ℝ) (r : Point d)
    (F : (Fin 5 → ℝ) → ℝ) (U : OrthogonalFrame d) (y : Point d) : ℝ :=
  physicalScalarPullback ε t r F (frameIsometry U y)

theorem contDiff_framePhysicalScalarPullback (ε : ℝ≥0) (t : ℝ)
    (r : Point d) {F : (Fin 5 → ℝ) → ℝ} (hF : ContDiff ℝ 1 F)
    (U : OrthogonalFrame d) :
    ContDiff ℝ 1 (framePhysicalScalarPullback ε t r F U) :=
  (contDiff_physicalScalarPullback ε t r hF).comp
    (frameIsometry U).toContinuousLinearMap.contDiff

theorem framePhysicalScalarPullback_supported (ε : ℝ≥0) (t H : ℝ)
    (r : Point d) {F : (Fin 5 → ℝ) → ℝ}
    (hF : ∀ v, v 0 < -H → F v = 0) (U : OrthogonalFrame d) :
    PhysicalSupported 0 H (framePhysicalScalarPullback ε t r F U) := by
  intro y hy
  apply hF
  change (d : ℝ) / 2 - ‖frameIsometry U y‖ ^ 2 < -H
  rw [(frameIsometry U).norm_map]
  have hz : physicalRegularization (0 : ℝ≥0) y = 0 := by
    simp only [physicalRegularization, regularization, NNReal.coe_zero, mul_zero, zero_mul]
  rw [physicalXSymbol, hz, add_zero] at hy
  linarith only [hy]

theorem framePhysicalScalarPullback_direction_le (ε : ℝ≥0) (t : ℝ)
    (r y e : Point d) (he : ‖e‖ = 1) {F : (Fin 5 → ℝ) → ℝ}
    (hF : ContDiff ℝ 1 F) {η : ℝ} (hη : 0 ≤ η)
    (hder : ∀ v, ‖fderiv ℝ F v‖ ≤ η) (U : OrthogonalFrame d) :
    |fderiv ℝ (framePhysicalScalarPullback ε t r F U) y e| ≤
      η * (2 * |⟪y, e⟫_ℝ| + 40 * ε + ‖r‖) := by
  have hf := contDiff_physicalScalarPullback ε t r hF
  have hc := (hf.differentiable (by norm_num) (frameIsometry U y)).hasFDerivAt.comp y
    (frameIsometry U).toContinuousLinearMap.hasFDerivAt
  change HasFDerivAt (framePhysicalScalarPullback ε t r F U) _ y at hc
  rw [hc.fderiv, ContinuousLinearMap.comp_apply]
  have h := physicalScalarApproximation_direction_le ε ((d : ℝ) / 2) t r
    (frameIsometry U y) (frameIsometry U e)
    (by rw [(frameIsometry U).norm_map, he])
    (hF.differentiable (by norm_num) _) hη (hder _)
  rw [(frameIsometry U).inner_map_map] at h
  exact h

theorem framePhysicalScalarPullback_polynomial_control (ε : ℝ≥0)
    (t H : ℝ) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    {F : (Fin 5 → ℝ) → ℝ} (hF : ContDiff ℝ 1 F) {η : ℝ} (hη : 0 ≤ η)
    (hval : ∀ v, |F v| ≤ η) (hder : ∀ v, ‖fderiv ℝ F v‖ ≤ η)
    (U : OrthogonalFrame d) :
    PhysicalPolynomialControl 0 H 1 (η * (2 + 42 * ε))
      (framePhysicalScalarPullback ε t r F U) := by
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
  · exact (framePhysicalScalarPullback_direction_le ε t r (physicalMomentum ξ) e
      he hF hη hder U).trans
        ((mul_le_mul_of_nonneg_left hcoef hη).trans_eq (by ring))

def framePhysicalScalarPullbackSymbol (ε : ℝ≥0) (t : ℝ) (r : Point d)
    (F : (Fin 5 → ℝ) → ℝ) (hF : ContDiff ℝ 1 F) (η : ℝ≥0)
    (hval : ∀ v, |F v| ≤ η) (U : OrthogonalFrame d) : BoundedSymbol (Point d) where
  symbol ξ := (framePhysicalScalarPullback ε t r F U (physicalMomentum ξ) : ℂ)
  measurable := Complex.continuous_ofReal.measurable.comp
    (contDiff_physicalRealSymbol
      (contDiff_framePhysicalScalarPullback ε t r hF U)).continuous.measurable
  bound := η
  norm_le ξ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hval _

theorem framePhysicalScalarPullbackSymbol_commutator_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) (t : ℝ) {H : ℝ} (hH : 0 ≤ H)
    (hp : 2 * |H| ≤ (d : ℝ) / 2) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (F : (Fin 5 → ℝ) → ℝ) (hF : ContDiff ℝ 1 F) (η : ℝ≥0)
    (hval : ∀ v, |F v| ≤ η) (hder : ∀ v, ‖fderiv ℝ F v‖ ≤ η)
    (hs : ∀ v, v 0 < -H → F v = 0) (U : OrthogonalFrame d) :
    IsHilbertSchmidt (positionCommutator Ω
      (framePhysicalScalarPullbackSymbol ε t r F hF η hval U)) ∧
      hilbertSchmidtNorm (positionCommutator Ω
        (framePhysicalScalarPullbackSymbol ε t r F hF η hval U)) ≤
          η * Real.sqrt (scalarPullbackHeatConstant ε H) *
            Real.sqrt (relativeHeatMass Ω hfinite) := by
  have hf := contDiff_framePhysicalScalarPullback ε t r hF U
  have hsupport := framePhysicalScalarPullback_supported ε t H r hs U
  have hC : 0 ≤ (η : ℝ) * (2 + 42 * ε) := by positivity
  have hcontrol := framePhysicalScalarPullback_polynomial_control ε t H r hr hF
    η.coe_nonneg hval hder U
  have hp' : 2 * (|H| + 40 * (0 : ℝ≥0) + 1600 * ((0 : ℝ≥0) : ℝ) ^ 2) ≤
      (d : ℝ) / 2 := by simpa only [NNReal.coe_zero, mul_zero, zero_pow (by decide : 2 ≠ 0),
        add_zero] using hp
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  let C := supportedPolynomialMassBound 0 1 ((η : ℝ) * (2 + 42 * ε)) H
  have hCn : 0 ≤ C := supportedPolynomialMassBound_nonneg 0 1 _ H
  have hheat := physicalRealSymbolCommutator_heat_le Ω hfinite hpos (by omega : 0 < d)
    hf (hsupport.integrable_squares hf hC hcontrol hp' e he).1
    (framePhysicalScalarPullbackSymbol ε t r F hF η hval U) (fun _ => rfl) hCn hCn
    (hsupport.normalized_squares_le hd hf hC hcontrol hH le_rfl hp' e he).1
    (fun e he => ⟨(hsupport.integrable_squares hf hC hcontrol hp' e he).2,
      (hsupport.normalized_squares_le hd hf hC hcontrol hH le_rfl hp' e he).2⟩)
  have hheat' : hilbertSchmidtSq (positionCommutator Ω
      (framePhysicalScalarPullbackSymbol ε t r F hF η hval U)) ≤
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
