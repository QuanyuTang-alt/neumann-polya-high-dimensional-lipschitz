module

public import HighDimensionalNeumannPolya.ShellDoubleCommutator
public import HighDimensionalNeumannPolya.FrequencyCompression

/-!
The genuine complementary position channel. Its commutator and double
commutator have the opposite sign, and both position channels contract
the ambient Hilbert norm.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point)

variable {d : ℕ}

def positionComplementSymbol (Ω : Opens (Point d)) : BoundedSymbol (Point d) where
  symbol := (Ω : Set (Point d))ᶜ.indicator (fun _ => (1 : ℂ))
  measurable := measurable_const.indicator Ω.isOpen.measurableSet.compl
  bound := 1
  norm_le x := by
    by_cases hx : x ∈ (Ω : Set (Point d))ᶜ <;> simp [hx]

def positionComplement (Ω : Opens (Point d)) : FreeL2 d →L[ℂ] FreeL2 d :=
  ContinuousLinearMap.id ℂ (FreeL2 d) - positionProjection Ω

theorem positionMultiplier_add_complement (Ω : Opens (Point d)) :
    positionMultiplier Ω + (positionComplementSymbol Ω).operator volume =
      ContinuousLinearMap.id ℂ (FreeL2 d) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (positionMultiplier Ω f)
      ((positionComplementSymbol Ω).operator volume f),
    (positionSymbol Ω).operator_coeFn volume f,
    (positionComplementSymbol Ω).operator_coeFn volume f] with x hs hp hq
  change (positionMultiplier Ω f + (positionComplementSymbol Ω).operator volume f) x = f x
  rw [hs]
  change positionMultiplier Ω f x + (positionComplementSymbol Ω).operator volume f x = f x
  change (positionSymbol Ω).operator volume f x +
    (positionComplementSymbol Ω).operator volume f x = f x
  rw [hp, hq]
  by_cases hx : x ∈ (Ω : Set (Point d)) <;>
    simp only [positionSymbol, positionComplementSymbol, mem_compl_iff, hx,
      indicator_of_mem, indicator_of_notMem, one_mul, zero_mul, zero_add, add_zero,
      not_true_eq_false, not_false_eq_true]

theorem positionComplement_eq_fourier (Ω : Opens (Point d)) :
    positionComplement Ω =
      (fourierCLM ℂ (FreeL2 d)).comp
        (((positionComplementSymbol Ω).operator volume).comp
          (fourierInvCLM ℂ (FreeL2 d))) := by
  apply ContinuousLinearMap.ext
  intro f
  have hsum := congrArg (fun A : FreeL2 d →L[ℂ] FreeL2 d => A (𝓕⁻ f))
    (positionMultiplier_add_complement Ω)
  change positionMultiplier Ω (𝓕⁻ f) +
    (positionComplementSymbol Ω).operator volume (𝓕⁻ f) = 𝓕⁻ f at hsum
  have hq : (positionComplementSymbol Ω).operator volume (𝓕⁻ f) =
      𝓕⁻ f - positionMultiplier Ω (𝓕⁻ f) := by
    exact eq_sub_of_add_eq' hsum
  change f - positionProjection Ω f = 𝓕
    ((positionComplementSymbol Ω).operator volume (𝓕⁻ f))
  rw [hq, FourierTransform.fourier_sub, fourier_fourierInv_eq, positionProjection_apply]

theorem norm_positionComplement_apply_le (Ω : Opens (Point d)) (f : FreeL2 d) :
    ‖positionComplement Ω f‖ ≤ ‖f‖ := by
  rw [positionComplement_eq_fourier]
  change ‖𝓕 ((positionComplementSymbol Ω).operator volume (𝓕⁻ f))‖ ≤ ‖f‖
  rw [Lp.norm_fourier_eq]
  exact ((positionComplementSymbol Ω).norm_applyL2_le volume (𝓕⁻ f)).trans_eq
    (by
      change (1 : ℝ) * ‖𝓕⁻ f‖ = ‖f‖
      rw [one_mul, ← Lp.norm_fourier_eq (𝓕⁻ f), fourier_fourierInv_eq])

theorem positionComplement_selfAdjoint (Ω : Opens (Point d)) :
    IsSelfAdjoint (positionComplement Ω) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  change ⟪f - positionProjection Ω f, g⟫_ℂ =
    ⟪f, g - positionProjection Ω g⟫_ℂ
  have hs := (positionProjection_selfAdjoint Ω).isSymmetric f g
  change ⟪positionProjection Ω f, g⟫_ℂ = ⟪f, positionProjection Ω g⟫_ℂ at hs
  rw [inner_sub_left, inner_sub_right, hs]

theorem positionComplement_idempotent (Ω : Opens (Point d)) :
    positionComplement Ω * positionComplement Ω = positionComplement Ω := by
  change (1 - positionProjection Ω) * (1 - positionProjection Ω) = 1 - positionProjection Ω
  rw [mul_sub, sub_mul, sub_mul, one_mul, one_mul, mul_one,
    positionProjection_idempotent]
  abel

theorem positionProjection_mul_complement (Ω : Opens (Point d)) :
    positionProjection Ω * positionComplement Ω = 0 := by
  change positionProjection Ω * (1 - positionProjection Ω) = 0
  rw [mul_sub, mul_one, positionProjection_idempotent, sub_self]

theorem positionComplement_mul_projection (Ω : Opens (Point d)) :
    positionComplement Ω * positionProjection Ω = 0 := by
  change (1 - positionProjection Ω) * positionProjection Ω = 0
  rw [sub_mul, one_mul, positionProjection_idempotent, sub_self]

end HighDimensionalNeumannPolya.ComplexNeumann

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem multiplierCommutator_sub (m : BoundedSymbol (Point d))
    (A B : FreeL2 d →L[ℂ] FreeL2 d) :
    multiplierCommutator m (A - B) =
      multiplierCommutator m A - multiplierCommutator m B := by
  simp only [multiplierCommutator, ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.sub_comp]
  abel

theorem multiplierCommutator_neg (m : BoundedSymbol (Point d))
    (A : FreeL2 d →L[ℂ] FreeL2 d) :
    multiplierCommutator m (-A) = -multiplierCommutator m A := by
  simp only [multiplierCommutator, ContinuousLinearMap.comp_neg,
    ContinuousLinearMap.neg_comp]
  abel

theorem multiplierCommutator_id (m : BoundedSymbol (Point d)) :
    multiplierCommutator m (ContinuousLinearMap.id ℂ (FreeL2 d)) = 0 := by
  rw [multiplierCommutator, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.id_comp, sub_self]

theorem multiplierCommutator_positionComplement (Ω : Opens (Point d))
    (m : BoundedSymbol (Point d)) :
    multiplierCommutator m (positionComplement Ω) =
      -multiplierCommutator m (positionProjection Ω) := by
  rw [positionComplement, multiplierCommutator_sub, multiplierCommutator_id, zero_sub]

theorem shellDoubleCommutator_positionComplement (Ω : Opens (Point d)) (t : ℝ) :
    (∑ i : Fin d, multiplierCommutator (shellMomentumSymbol t i)
      (multiplierCommutator (shellMomentumSymbol t i) (positionComplement Ω))) =
        -shellDoubleCommutator Ω t := by
  simp only [multiplierCommutator_positionComplement, multiplierCommutator_neg,
    Finset.sum_neg_distrib, shellDoubleCommutator]

end HighDimensionalNeumannPolya
