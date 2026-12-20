module

public import HighDimensionalNeumannPolya.SharpRadialMoment
public import HighDimensionalNeumannPolya.WholeSpaceSelfAdjoint
public import HighDimensionalNeumannPolya.LocalizedMultiplierTrace
public import HighDimensionalNeumannPolya.GeneralShellDoubleCommutator
public import HighDimensionalNeumannPolya.ProjectionSandwich

/-!
The unregularized operators of Sections 13 and 14, acting on the full
frequency space. The multiplier for momentum in the double commutator
is cut off to the open frequency ball.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def sharpRootSymbol (d : ℕ) : BoundedSymbol (Point d) :=
  shellProfileSymbol Real.sqrt 1 0 sharpRoot_edgeBounds Real.continuous_sqrt.measurable 0

def sharpK (d : ℕ) : FreeL2 d →L[ℂ] FreeL2 d := (sharpRootSymbol d).operator volume

def sharpX (d : ℕ) : FreeL2 d →L[ℂ] FreeL2 d := (shellPositiveSymbol 0).operator volume

def sharpC (Ω : Opens (Point d)) : FreeL2 d →L[ℂ] FreeL2 d :=
  sharpK d * positionProjection Ω * sharpK d

def sharpH (Ω : Opens (Point d)) : FreeL2 d →L[ℂ] FreeL2 d :=
  positionProjection Ω * sharpX d * positionProjection Ω

def sharpZ (Ω : Opens (Point d)) : FreeL2 d →L[ℂ] FreeL2 d :=
  wholeSpaceNumerator Ω .inside sharpRoot_edgeBounds Real.continuous_sqrt.measurable 0

theorem sharpK_selfAdjoint (d : ℕ) : IsSelfAdjoint (sharpK d) :=
  shellProfileMultiplier_selfAdjoint sharpRoot_edgeBounds Real.continuous_sqrt.measurable 0

theorem sharpX_selfAdjoint (d : ℕ) : IsSelfAdjoint (sharpX d) :=
  (shellPositiveSymbol 0).operator_selfAdjoint volume
    (fun ξ => by simp only [shellPositiveSymbol, Complex.conj_ofReal])

theorem sharpX_eq_square (d : ℕ) :
    sharpX d = edgeShellMultiplier sharpRoot_edgeBounds Real.continuous_sqrt.measurable 0 .square := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [(shellPositiveSymbol 0).operator_coeFn volume f,
    edgeShellMultiplier_coeFn sharpRoot_edgeBounds Real.continuous_sqrt.measurable 0 .square f]
    with ξ h₁ h₂
  rw [sharpX, h₁, h₂]
  simp only [shellPositiveSymbol, edgeProfile, ← sq, Real.sq_sqrt']

theorem sharpX_eq_mul (d : ℕ) : sharpX d = sharpK d * sharpK d :=
  (sharpX_eq_square d).trans (edgeShellMultiplier_square _ _ _)

theorem sharp_xroot_eq_mul (d : ℕ) :
    edgeShellMultiplier sharpRoot_edgeBounds Real.continuous_sqrt.measurable 0 .xroot =
      sharpX d * sharpK d := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [edgeShellMultiplier_coeFn sharpRoot_edgeBounds Real.continuous_sqrt.measurable
    0 .xroot f, (shellPositiveSymbol 0).operator_coeFn volume (sharpK d f),
    (sharpRootSymbol d).operator_coeFn volume f] with ξ h₁ h₂ h₃
  change _ = (shellPositiveSymbol 0).operator volume (sharpK d f) ξ
  rw [h₁, h₂, sharpK, h₃]
  simp only [edgeProfile, shellPositiveSymbol, sharpRootSymbol, shellProfileSymbol,
    Complex.ofReal_mul, mul_assoc]
  rcases le_total 0 (shellX d 0 ξ) with h|h
  · rw [max_eq_left h]
  · simp only [Real.sqrt_eq_zero_of_nonpos h, Complex.ofReal_zero, zero_mul, mul_zero]

theorem sharp_adjoint_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A B : E →L[ℂ] E) :
    (A * B).adjoint = B.adjoint * A.adjoint :=
  ContinuousLinearMap.adjoint_comp A B

theorem sharpC_gram (Ω : Opens (Point d)) :
    sharpC Ω = (positionProjection Ω * sharpK d).adjoint * (positionProjection Ω * sharpK d) := by
  rw [sharp_adjoint_mul,
    (positionProjection_selfAdjoint Ω).adjoint_eq, (sharpK_selfAdjoint d).adjoint_eq]
  simp only [sharpC, ← mul_assoc]
  rw [mul_assoc (sharpK d) (positionProjection Ω) (positionProjection Ω), positionProjection_idempotent]

theorem sharpH_gram (Ω : Opens (Point d)) :
    sharpH Ω = (sharpK d * positionProjection Ω).adjoint * (sharpK d * positionProjection Ω) := by
  rw [sharp_adjoint_mul,
    (positionProjection_selfAdjoint Ω).adjoint_eq, (sharpK_selfAdjoint d).adjoint_eq]
  simp only [sharpH, sharpX_eq_mul, mul_assoc]

theorem sharpC_positive (Ω : Opens (Point d)) : (sharpC Ω).IsPositive := by
  rw [sharpC_gram]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self _

theorem sharpH_positive (Ω : Opens (Point d)) : (sharpH Ω).IsPositive := by
  rw [sharpH_gram]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self _

theorem sharpX_sub_sharpC_positive (Ω : Opens (Point d)) :
    (sharpX d - sharpC Ω).IsPositive := by
  have heq : sharpX d - sharpC Ω =
      (positionComplement Ω * sharpK d).adjoint * (positionComplement Ω * sharpK d) := by
    rw [sharp_adjoint_mul,
      (positionComplement_selfAdjoint Ω).adjoint_eq, (sharpK_selfAdjoint d).adjoint_eq]
    simp only [sharpC, sharpX_eq_mul, ← mul_assoc]
    rw [mul_assoc (sharpK d) (positionComplement Ω), positionComplement_idempotent]
    change _ = sharpK d * (1 - positionProjection Ω) * sharpK d
    rw [mul_sub, mul_one, sub_mul]
  rw [heq]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self _

theorem sharpK_positionProjection_hs (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) :
    IsHilbertSchmidt (sharpK d * positionProjection Ω) :=
  positionLocalizedMultiplier_isHilbertSchmidt Ω hfinite (sharpRootSymbol d)
    (shellProfileSymbol_norm_sq_integrable _ _ _)

theorem positionProjection_sharpK_hs (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) :
    IsHilbertSchmidt (positionProjection Ω * sharpK d) := by
  simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
    (positionProjection_selfAdjoint Ω).adjoint_eq, (sharpK_selfAdjoint d).adjoint_eq] using
    (sharpK_positionProjection_hs Ω hfinite).adjoint

theorem sharpC_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) : IsTraceClass (sharpC Ω) := by
  rw [sharpC_gram]
  have h := positionProjection_sharpK_hs Ω hfinite
  exact hilbertSchmidt_adjoint_comp_isTraceClass h h

theorem sharpH_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) : IsTraceClass (sharpH Ω) := by
  rw [sharpH_gram]
  have h := sharpK_positionProjection_hs Ω hfinite
  exact hilbertSchmidt_adjoint_comp_isTraceClass h h

theorem sharpZ_selfAdjoint (Ω : Opens (Point d)) : IsSelfAdjoint (sharpZ Ω) :=
  wholeSpaceNumerator_selfAdjoint Ω .inside _ _ _

theorem sharpZ_eq (Ω : Opens (Point d)) :
    sharpZ Ω = sharpX d * sharpC Ω + sharpC Ω * sharpX d - sharpC Ω * sharpC Ω +
      momentumDoubleCommutator 0 (sharpC Ω) := by
  have hd : channelRootDoubleCommutator Ω .inside sharpRoot_edgeBounds
      Real.continuous_sqrt.measurable 0 = momentumDoubleCommutator 0 (sharpC Ω) :=
    momentumDoubleCommutator_sandwich 0 (sharpRootSymbol d) (sharpRootSymbol d)
      (positionProjection Ω)
  rw [sharpZ, wholeSpaceNumerator, hd, sharp_xroot_eq_mul, ← sharpX_eq_square]
  change sharpX d * sharpK d * positionProjection Ω * sharpK d +
      sharpK d * positionProjection Ω * (sharpX d * sharpK d) -
      sharpK d * positionProjection Ω * sharpX d * positionProjection Ω * sharpK d + _ = _
  simp only [sharpX_eq_mul, sharpC, mul_assoc]

theorem sharpZ_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) : IsTraceClass (sharpZ Ω) := by
  have hc := sharpC_isTraceClass Ω hfinite
  rw [sharpZ_eq]
  exact (((hc.comp_left _).add (hc.comp_right _)).sub (hc.comp_right _)).add
    (momentumDoubleCommutator_trace_zero 0 hc).1

end HighDimensionalNeumannPolya
