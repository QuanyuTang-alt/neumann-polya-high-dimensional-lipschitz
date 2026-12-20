module

public import HighDimensionalNeumannPolya.SharpMultiplierTrace
public import HighDimensionalNeumannPolya.TruncatedMomentTaylor

/-! The bounded Fourier multiplier Ψq(X²) / X, set to zero where X vanishes. -/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {q : ℝ}

def momentQuotient (q x : ℝ) : ℝ := truncatedMoment q (x ^ 2) / x

theorem momentQuotient_bound (hq : 0 < q) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ momentQuotient q x ∧ momentQuotient q x ≤ x := by
  refine ⟨div_nonneg (truncatedMoment_nonneg hq _) hx, ?_⟩
  rcases hx.eq_or_lt with h|h
  · simp [momentQuotient, ← h]
  rw [momentQuotient, div_le_iff₀ h, ← sq]
  exact truncatedMoment_le (sq_nonneg x)

theorem mul_momentQuotient (q x : ℝ) :
    x * momentQuotient q x = truncatedMoment q (x ^ 2) := by
  by_cases hx : x = 0
  · simp [hx, truncatedMoment_at_zero]
  exact mul_div_cancel₀ _ hx

def momentSymbol (d : ℕ) (hq : 0 < q) : BoundedSymbol (Point d) where
  symbol ξ := (momentQuotient q (positiveShell d 0 ξ) : ℂ)
  measurable := Complex.measurable_ofReal.comp
    (((truncatedMoment_smooth q).continuous.measurable.comp
      ((continuous_positiveShell d 0).pow 2).measurable).div
        (continuous_positiveShell d 0).measurable)
  bound := ⟨(d : ℝ) / 2, by positivity⟩
  norm_le ξ := by
    have h := momentQuotient_bound hq (positiveShell_nonneg 0 ξ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h.1]
    change momentQuotient q (positiveShell d 0 ξ) ≤ (d : ℝ) / 2
    exact h.2.trans (max_le (by simpa only [add_zero] using shellX_le d 0 ξ) (by positivity))

def momentMultiplier (d : ℕ) (hq : 0 < q) : FreeL2 d →L[ℂ] FreeL2 d :=
  (momentSymbol d hq).operator volume

theorem operatorTrace_sharpC_moment (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hq : 0 < q) :
    (operatorTrace (sharpC Ω * momentMultiplier d hq)).re =
      domainVolume (Ω : Set (Point d)) * ∫ ξ, truncatedMoment q (positiveShell d 0 ξ ^ 2) := by
  rw [momentMultiplier, operatorTrace_sharpC_multiplier Ω hfinite]
  simp only [momentSymbol, ← Complex.ofReal_mul, mul_momentQuotient, integral_complex_ofReal,
    Complex.ofReal_re]

theorem momentMultiplier_sandwich (hq : 0 < q) (v : FreeL2 d) :
    Integrable (fun ξ => truncatedMoment q (positiveShell d 0 ξ ^ 2) * ‖v ξ‖ ^ 2) ∧
      realDiagonal (momentMultiplier d hq) (sharpK d v) =
        ∫ ξ, truncatedMoment q (positiveShell d 0 ξ ^ 2) * ‖v ξ‖ ^ 2 := by
  have h := (momentSymbol d hq).realDiagonal_integral (sharpK d v)
  have heq : (fun ξ => ((momentSymbol d hq).symbol ξ).re * ‖sharpK d v ξ‖ ^ 2) =ᵐ[volume]
      fun ξ => truncatedMoment q (positiveShell d 0 ξ ^ 2) * ‖v ξ‖ ^ 2 := by
    filter_upwards [(sharpRootSymbol d).operator_coeFn volume v] with ξ hξ
    rw [sharpK, hξ, norm_mul, mul_pow]
    have hk : ‖(sharpRootSymbol d).symbol ξ‖ ^ 2 = positiveShell d 0 ξ := by
      simp only [sharpRootSymbol, shellProfileSymbol, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, Real.sq_sqrt', positiveShell]
    rw [hk, ← mul_assoc]
    change momentQuotient q (positiveShell d 0 ξ) * positiveShell d 0 ξ * _ = _
    rw [mul_comm (momentQuotient _ _), mul_momentQuotient]
  exact ⟨h.1.congr heq, h.2.trans (integral_congr_ae heq)⟩

end HighDimensionalNeumannPolya
