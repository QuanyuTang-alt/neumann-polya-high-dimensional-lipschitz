module

public import HighDimensionalNeumannPolya.GridSourceSpectra

/-! Pointwise and integrated defects for the position coefficient. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
namespace GridSource
variable (C : GridSource d)
open scoped ComplexConjugate

theorem χ_real (x : Point d) : conj (C.χ x) = C.χ x := by
  by_cases h : x ∈ (C.Ω : Set (Point d)) <;> simp [χ,positionIndicator,h]

theorem err_real (x : Point d) : conj (C.err x) = C.err x := by
  rw [err_eq,Pi.sub_apply,map_sub,C.p_real,C.χ_real]

theorem err_le_price : (∫ x, ‖C.err x‖) ≤ C.price := by
  rw [err_eq]
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) C.S_nonneg)).trans
    C.error_le

theorem int_p_sq : Integrable (fun x => ‖C.p x‖^2) := by
  have hh := integrableBoundedSymbol_memLp (spatialCutoffPositionSymbol C.cut) C.int_p
  exact (integrable_norm_sq (hh.toLp _)).congr (hh.coeFn_toLp.fun_comp fun z => ‖z‖^2)

theorem int_err_sq : Integrable (fun x => ‖C.err x‖^2) := by
  have hh := integrableBoundedSymbol_memLp (spatialCutoffErrorSymbol C.cut) C.int_err
  exact (integrable_norm_sq (hh.toLp _)).congr (hh.coeFn_toLp.fun_comp fun z => ‖z‖^2)

theorem err_sq_le : (∫ x, ‖C.err x‖^2) ≤ C.price := by
  refine (integral_mono C.int_err_sq C.int_err.norm fun x => ?_).trans C.err_le_price
  rw [sq]
  exact mul_le_of_le_one_right (norm_nonneg _) ((spatialCutoffErrorSymbol C.cut).norm_le x)

theorem p_nonneg (x : Point d) : 0 ≤ (C.p x).re := by
  by_cases h : x ∈ (C.Ω : Set (Point d))
  · simp only [p,spatialCutoffPositionSymbol,indicator_of_mem h,Complex.ofReal_re]
    exact sq_nonneg _
  · simp [p,spatialCutoffPositionSymbol,h]

theorem p_le_one (x : Point d) : ‖C.p x‖ ≤ 1 := (spatialCutoffPositionSymbol C.cut).norm_le x

theorem p_loss (x : Point d) : (C.p x).re - ‖C.p x‖^2 ≤ ‖C.err x‖ := by
  rw [err_eq,Pi.sub_apply]
  by_cases h : x ∈ (C.Ω : Set (Point d))
  · simp only [p,spatialCutoffPositionSymbol,h,indicator_of_mem,Complex.ofReal_re,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,χ,positionIndicator,← Complex.ofReal_one,← Complex.ofReal_sub]
    exact le_trans (by nlinarith only [sq_nonneg (C.f x^2 - 1)] :
      C.f x^2 - (C.f x^2)^2 ≤ -(C.f x^2-1)) (neg_le_abs _)
  · simp [p,spatialCutoffPositionSymbol,h,χ,positionIndicator]

theorem p_defect_le :
    (∫ x, (C.p x).re) - (∫ x, ‖C.p x‖^2) ≤ C.price := by
  have hi : Integrable (fun x => (C.p x).re) := C.int_p.re
  rw [← integral_sub hi C.int_p_sq]
  exact (integral_mono (hi.sub C.int_p_sq) C.int_err.norm C.p_loss).trans C.err_le_price

end GridSource
end HighDimensionalNeumannPolya
