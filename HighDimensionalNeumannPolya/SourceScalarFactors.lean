module

public import HighDimensionalNeumannPolya.SourceThreeWeightFiniteProducts
public import HighDimensionalNeumannPolya.HilbertSchmidtPolynomial

/-!
Literal scalar multiples of supported source factors. Normalization
preserves the degree and both physical supports, and scales the actual
Fourier multiplier rather than a separately supplied operator.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem ComplexSourcePolynomialControl.smul {ε : ℝ≥0} {t C : ℝ} {N : ℕ}
    {f : Point d → ℂ} (hc : ComplexSourcePolynomialControl ε t N C f)
    (hf : Differentiable ℝ f) (z : ℂ) :
    ComplexSourcePolynomialControl ε t N (‖z‖ * C) (fun y => z * f y) := by
  intro e he ξ hx
  obtain ⟨hv, hd⟩ := hc e he ξ hx
  constructor
  · rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hv (norm_nonneg z)).trans_eq (by ring)
  · have h := (hf (physicalMomentum ξ)).hasFDerivAt.const_smul z
    change HasFDerivAt (fun y => z * f y) _ (physicalMomentum ξ) at h
    rw [h.fderiv]
    simp only [smul_apply, smul_eq_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left hd (norm_nonneg z)).trans_eq (by ring)

def SupportedComplexSourceFactor.scale {ε : ℝ≥0} {t : ℝ}
    (a : SupportedComplexSourceFactor ε t d) (z : ℂ) :
    SupportedComplexSourceFactor ε t d where
  factor := {
    value := fun y => z * a.factor.value y
    degree := a.factor.degree
    bound := ‖z‖ * a.factor.bound
    bound_nonneg := mul_nonneg (norm_nonneg z) a.factor.bound_nonneg
    smooth := contDiff_const.mul a.factor.smooth
    control := a.factor.control.smul (a.factor.smooth.differentiable (by norm_num)) z }
  source := by
    intro y hy
    change z * a.factor.value y = 0
    rw [a.source y hy, mul_zero]

theorem SupportedComplexSourceFactor.scale_band {ε : ℝ≥0} {t : ℝ}
    (a : SupportedComplexSourceFactor ε t d) (z : ℂ) {s : Finset (Fin d)}
    (ha : ComplexPhysicalBandSupported s a.factor.value) :
    ComplexPhysicalBandSupported s (a.scale z).factor.value := by
  intro y hy
  change z * a.factor.value y = 0
  rw [ha y hy, mul_zero]

theorem SupportedComplexSourceFactor.scale_operator {ε : ℝ≥0} {t : ℝ}
    (a : SupportedComplexSourceFactor ε t d) (z : ℂ) :
    (a.scale z).symbol.operator volume = z • a.symbol.operator volume := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [(a.scale z).symbol.operator_coeFn volume u,
    a.symbol.operator_coeFn volume u, Lp.coeFn_smul z (a.symbol.operator volume u)]
      with ξ hz ha hs
  change (a.scale z).symbol.operator volume u ξ = (z • a.symbol.operator volume u) ξ
  rw [hz, hs]
  change (z * a.factor.value (physicalMomentum ξ)) * u ξ =
    z * (a.symbol.operator volume u ξ)
  rw [ha]
  exact mul_assoc _ _ _

theorem SupportedComplexSourceFactor.normalized_bound {ε : ℝ≥0} {t C : ℝ}
    (a : SupportedComplexSourceFactor ε t d) (hC : 0 < C)
    (ha : a.factor.bound ≤ C) :
    (a.scale ((C⁻¹ : ℝ) : ℂ)).factor.bound ≤ 1 := by
  change ‖((C⁻¹ : ℝ) : ℂ)‖ * a.factor.bound ≤ 1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hC)]
  exact (mul_le_mul_of_nonneg_left ha (inv_nonneg.mpr hC.le)).trans_eq
    (inv_mul_cancel₀ hC.ne')

theorem SupportedComplexSourceFactor.normalized_scale_operator
    {ε : ℝ≥0} {t C : ℝ} (a : SupportedComplexSourceFactor ε t d) (hC : 0 < C) :
    (C : ℂ) • (a.scale ((C⁻¹ : ℝ) : ℂ)).symbol.operator volume =
      a.symbol.operator volume := by
  rw [a.scale_operator, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hC.ne',
    Complex.ofReal_one, one_smul]

theorem complexSourcePosition_square_scale (Ω : Opens (Point d))
    {τ : ℝ≥0} (hτ : 0 < τ) {ε : ℝ≥0} {t : ℝ}
    (a b : SupportedComplexSourceFactor ε t d) (z w : ℂ) :
    complexSourcePositionOperator Ω hτ
      (a.scale z).factor.smooth (b.scale w).factor.smooth
        (a.scale z).source (b.scale w).source .square =
      (z * w) • complexSourcePositionOperator Ω hτ
        a.factor.smooth b.factor.smooth a.source b.source .square := by
  change (a.scale z).symbol.operator volume *
    (_ * (b.scale w).symbol.operator volume) = _
  rw [a.scale_operator, b.scale_operator]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm w z]
  rfl

end HighDimensionalNeumannPolya
