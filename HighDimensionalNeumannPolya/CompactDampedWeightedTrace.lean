module

public import HighDimensionalNeumannPolya.SmallMultiplierSingleDampedTrace

/-!
Actual compact damped factors with angular weights at both endpoints.
Their Hilbert--Schmidt and exterior-weighted projection trace bounds
retain the domain's relative heat mass.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def FrameCompactEdge.dampedNormConstant (T : ℝ) (s : FrameCompactEdge) : ℝ :=
  ‖s.left.angular‖ * ‖s.right.angular‖ *
    Real.sqrt (radialDampedSquareConstant T s.left.radial s.right.radial)

def FrameCompactEdge.dampedSingleConstant (ε : ℝ≥0) (T : ℝ) (s : FrameCompactEdge) : ℝ :=
  s.left.controlConstant ε * s.right.controlConstant ε * frozenOverlapMassBound 0 2 T *
    displacementGaussianHeatConstant (fullWeightExponent 0 / 32) 1

theorem FrameCompactEdge.dampedNormConstant_nonneg (T : ℝ) (s : FrameCompactEdge) :
    0 ≤ s.dampedNormConstant T :=
  mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.sqrt_nonneg _)

theorem FrameCompactEdge.dampedSingleConstant_nonneg (ε : ℝ≥0) (T : ℝ) (s : FrameCompactEdge) :
    0 ≤ s.dampedSingleConstant ε T :=
  mul_nonneg (mul_nonneg (mul_nonneg (s.left.controlConstant_nonneg ε)
    (s.right.controlConstant_nonneg ε)) (frozenOverlapMassBound_nonneg 0 2 T))
      (displacementGaussianHeatConstant_pos _ _).le

variable {d : ℕ}

theorem FrameCompactEdge.damped_hilbertSchmidtNorm_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) (r : Point d) (s : FrameCompactEdge) (hk : s.kind = .damped)
    {v t T : ℝ} (hs : s.Enclosed v t) (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * |t| ≤ (d : ℝ) / 2) {τ : ℝ≥0} (hτ : 0 < τ) (U : OrthogonalFrame d) :
    IsHilbertSchmidt (s.operator Ω v τ hτ ε r U) ∧
      hilbertSchmidtNorm (s.operator Ω v τ hτ ε r U) ≤
        s.dampedNormConstant T * Real.sqrt (relativeHeatMass Ω hfinite) := by
  have hS := radialDampedOperator_hilbertSchmidtNorm_le Ω hfinite hpos hd
    s.left.radial s.right.radial hs.1 hs.2 ht htT hp hτ
  have he : s.radial.operator Ω v τ hτ =
      radialDampedOperator Ω v s.left.radial s.right.radial τ hτ := by
    change (s.left.radial.symbol v).operator volume * s.kind.operator Ω τ hτ *
      (s.right.radial.symbol v).operator volume = _
    rw [hk]
    rfl
  rw [s.operator_factor, he]
  have h₁ := hS.1.comp_left ((frameAngularSymbol ε r s.left.angular U).operator volume)
  refine ⟨h₁.comp_right _, ?_⟩
  apply (hilbertSchmidtNorm_comp_right_le h₁ _).trans
  apply (mul_le_mul
    ((frameAngularSymbol ε r s.right.angular U).norm_operator_le volume)
    ((hilbertSchmidtNorm_comp_left_le hS.1 _).trans
      (mul_le_mul ((frameAngularSymbol ε r s.left.angular U).norm_operator_le volume)
        hS.2 (hilbertSchmidtNorm_nonneg _) (norm_nonneg _)))
    (hilbertSchmidtNorm_nonneg _) (norm_nonneg _)).trans_eq
  dsimp only [dampedNormConstant]
  change ‖s.right.angular‖ * (‖s.left.angular‖ *
    (Real.sqrt (radialDampedSquareConstant T s.left.radial s.right.radial) *
      Real.sqrt (relativeHeatMass Ω hfinite))) = _
  ring

theorem FrameCompactEdge.damped_eq_supportedProfile (Ω : Opens (Point d))
    (ε : ℝ≥0) (r : Point d) (s : FrameCompactEdge) (hk : s.kind = .damped)
    {v t : ℝ} (hs : s.Enclosed v t) {τ : ℝ≥0} (hτ : 0 < τ) (U : OrthogonalFrame d) :
    s.operator Ω v τ hτ ε r U =
      supportedProfileOperator Ω hτ (s.left.physical_contDiff ε r v U)
        (s.right.physical_contDiff ε r v U) (s.left.physical_supported ε r hs.1 U)
          (s.right.physical_supported ε r hs.2 U) .damped := by
  have hl := BoundedSymbol.operator_eq_of_symbol_eq (s.left.symbol ε r v U) volume
    (supportedPolynomialBoundedSymbol (s.left.physical_contDiff ε r v U)
      (s.left.physical_supported ε r hs.1 U))
    (s.left.symbol_eq_physical ε r v U)
  have hr := BoundedSymbol.operator_eq_of_symbol_eq (s.right.symbol ε r v U) volume
    (supportedPolynomialBoundedSymbol (s.right.physical_contDiff ε r v U)
      (s.right.physical_supported ε r hs.2 U))
    (s.right.symbol_eq_physical ε r v U)
  change _ = supportedDampedOperator Ω hτ (s.left.physical_contDiff ε r v U)
    (s.right.physical_contDiff ε r v U) (s.left.physical_supported ε r hs.1 U)
      (s.right.physical_supported ε r hs.2 U)
  unfold operator supportedDampedOperator
  rw [hk, hl, hr]
  rfl

theorem FrameCompactEdge.damped_weighted_projection_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (m : BoundedSymbol (Point d)) (s : FrameCompactEdge) (hk : s.kind = .damped)
    {v t T : ℝ} (hs : s.Enclosed v t) (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * |t| ≤ (d : ℝ) / 2) {τ : ℝ≥0} (hτ : 0 < τ) (U : OrthogonalFrame d) :
    IsTraceClass (positionProjection Ω * m.operator volume * s.operator Ω v τ hτ ε r U) ∧
      ‖operatorTrace (positionProjection Ω * m.operator volume * s.operator Ω v τ hτ ε r U)‖ ≤
        m.bound * s.dampedSingleConstant ε T * relativeHeatMass Ω hfinite := by
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  have hp' : 2 * (|t + 800 * ((0 : ℝ≥0) : ℝ) ^ 2| + 40 * (0 : ℝ≥0) +
      1600 * ((0 : ℝ≥0) : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by simpa using hp
  rw [s.damped_eq_supportedProfile Ω ε r hk hs hτ U]
  have h := supportedProfile_weighted_projection_trace_heat_le Ω hfinite hpos hd m hτ
    (s.left.physical_contDiff ε r v U) (s.right.physical_contDiff ε r v U)
    (s.left.physical_supported ε r hs.1 U) (s.right.physical_supported ε r hs.2 U)
    (s.left.controlConstant_nonneg ε) (s.right.controlConstant_nonneg ε)
    (s.left.physical_polynomialControl ε r hr v t U)
    (s.right.physical_polynomialControl ε r hr v t U) ht htT hp' e he .damped
  refine ⟨h.1, h.2.trans_eq ?_⟩
  dsimp only [dampedSingleConstant, PositionKernelKind.amplitude, PositionKernelKind.degree]
  ring

end HighDimensionalNeumannPolya
