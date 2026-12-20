module

public import HighDimensionalNeumannPolya.HeatScale
public import HighDimensionalNeumannPolya.FrozenSymbols
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The dimensional factor in the average directional derivative is
obtained by summing squared differences before taking a square root. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform
open scoped NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}

theorem translationPhase_distance (e ξ : Point d) (t : ℝ) :
    ‖translationPhase (t • e) ξ - 1‖ ^ 2 ≤ t ^ 2 * ⟪e,physicalMomentum ξ⟫_ℝ ^ 2 := by
  have he : translationPhase (t • e) ξ =
      Complex.exp (Complex.I * ((t*⟪e,physicalMomentum ξ⟫_ℝ : ℝ) : ℂ)) := by
    simp only [translationPhase,Real.fourierChar_apply,physicalMomentum,
      real_inner_smul_left,real_inner_smul_right]
    congr 1
    push_cast
    ring
  rw [he,← mul_pow,← sq_abs (t * ⟪e,physicalMomentum ξ⟫_ℝ),← Real.norm_eq_abs]
  exact pow_le_pow_left₀ (norm_nonneg _) Real.norm_exp_I_mul_ofReal_sub_one_le 2

theorem heat_scalar_derivative {x : ℝ} (hx : 0 ≤ x) :
    x * Real.exp (-x) ^ 2 ≤ 1 - Real.exp (-x) := by
  have h : x * Real.exp (-x) ≤ 1 - Real.exp (-x) := by
    have h₁ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h₁
    linarith only [h₁]
  exact le_trans (mul_le_mul_of_nonneg_left
    (pow_le_of_le_one (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith)) (by decide)) hx) h

theorem heatSymbol_derivative_bound {s : ℝ≥0} (hs : 0 < s) (ht : s ≤ 1/4) (ξ : Point d) :
    ‖physicalMomentum ξ‖ ^ 2 * heatSymbol s ξ ^ 2 ≤
    (s:ℝ)⁻¹ * (1 - heatSymbol (1/4) ξ) := by
  have hs' : 0 < (s:ℝ) := hs
  rw [le_inv_mul_iff₀ hs',← mul_assoc]
  refine le_trans ?_ (sub_le_sub_left (heatSymbol_antitone ht ξ) _)
  have he : heatSymbol s ξ = Real.exp (-(s * ‖physicalMomentum ξ‖^2 : ℝ)) := by
    rw [heatSymbol,norm_physicalMomentum]
    congr 1
    ring
  rw [he]
  exact heat_scalar_derivative (by positivity)

def heatDirectionFunction (f : FreeL2 d) (s : ℝ≥0) (e ξ : Point d) :=
  ⟪e,physicalMomentum ξ⟫_ℝ^2 * ‖(𝓕 (freeHeat s f)) ξ‖ ^ 2

def heatDirectionEnergy (f : FreeL2 d) (s : ℝ≥0) (e : Point d) :=
  ∫ ξ, heatDirectionFunction f s e ξ

theorem heatDirection_nonneg (f : FreeL2 d) (s : ℝ≥0) (e : Point d) :
    0 ≤ heatDirectionEnergy f s e :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem heatDirection_sum (f : FreeL2 d) (s : ℝ≥0)
    (b : OrthonormalBasis (Fin d) ℝ (Point d)) (ξ : Point d) :
    ∑ k, heatDirectionFunction f s (b k) ξ =
      ‖physicalMomentum ξ‖ ^ 2 * ‖(𝓕 (freeHeat s f)) ξ‖ ^ 2 := by
  simp only [heatDirectionFunction,← Finset.sum_mul]
  congr 1
  simpa only [Real.norm_eq_abs,sq_abs] using b.sum_sq_norm_inner_right (physicalMomentum ξ)

end HighDimensionalNeumannPolya
