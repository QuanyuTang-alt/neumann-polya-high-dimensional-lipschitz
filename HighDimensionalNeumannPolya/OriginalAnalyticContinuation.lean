module

public import HighDimensionalNeumannPolya.AnalyticDenominatorNorm

/-!
The actual analytic continuation of the frozen translation: the
quadratic term is the sum of coordinate squares, without conjugation.
Its restriction to a real row is the manuscript's frozen D, and its
single-coordinate continuation is exactly the ordinary polynomial.
-/

@[expose] public noncomputable section

open scoped NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def analyticFrozenD (ε : ℝ≥0) (t : ℝ) (r : Fin d → ℂ) (ξ : Point d) : ℂ :=
  Complex.ofReal (t + regularization ε ξ) +
    2 * ∑ i : Fin d, (physicalMomentum ξ i : ℂ) * r i +
      ∑ i : Fin d, r i ^ 2

theorem analyticFrozenD_real (ε : ℝ≥0) (t : ℝ) (r ξ : Point d) :
    analyticFrozenD ε t (fun i => (r i : ℂ)) ξ = (frozenDSymbol ε t r ξ : ℂ) := by
  have hin : ⟪physicalMomentum ξ, r⟫_ℝ =
      ∑ i : Fin d, physicalMomentum ξ i * r i := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  unfold analyticFrozenD frozenDSymbol
  rw [hin, EuclideanSpace.real_norm_sq_eq]
  push_cast
  ring

def analyticCoordinateShift (r : Point d) (j : Fin d) (σ : ℝ) (z : ℂ) : Fin d → ℂ :=
  fun i => (r i : ℂ) + if i = j then (σ : ℂ) * z else 0

theorem analyticFrozenD_coordinateShift (ε : ℝ≥0) (t : ℝ)
    (r ξ : Point d) (j : Fin d) (σ : ℝ) (z : ℂ) :
    analyticFrozenD ε t (analyticCoordinateShift r j σ z) ξ =
      analyticFrozenD ε t (fun i => (r i : ℂ)) ξ +
        2 * ((σ * (physicalMomentum ξ j + r j) : ℝ) : ℂ) * z +
          (σ : ℂ) ^ 2 * z ^ 2 := by
  have hlin : (∑ i : Fin d, (physicalMomentum ξ i : ℂ) *
      ((analyticCoordinateShift r j σ z) i - (r i : ℂ))) =
        (physicalMomentum ξ j : ℂ) * (σ : ℂ) * z := by
    rw [Finset.sum_eq_single j]
    · simp only [analyticCoordinateShift, ↓reduceIte, add_sub_cancel_left]
      ring
    · intro i _ hij
      simp only [analyticCoordinateShift, ite_eq_right hij, add_zero, sub_self, mul_zero]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  have hsq : (∑ i : Fin d, ((analyticCoordinateShift r j σ z i) ^ 2 - (r i : ℂ) ^ 2)) =
      2 * (r j : ℂ) * (σ : ℂ) * z + (σ : ℂ) ^ 2 * z ^ 2 := by
    rw [Finset.sum_eq_single j]
    · simp only [analyticCoordinateShift, ↓reduceIte]
      ring
    · intro i _ hij
      simp only [analyticCoordinateShift, ite_eq_right hij, add_zero, sub_self]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  simp only [mul_sub, Finset.sum_sub_distrib] at hlin
  rw [Finset.sum_sub_distrib] at hsq
  unfold analyticFrozenD
  push_cast
  linear_combination 2 * hlin + hsq

def analyticFrozenDenominator (ε : ℝ≥0) (t l : ℝ) (r : Fin d → ℂ)
    (ξ : Point d) : ℂ :=
  analyticFrozenD ε t r ξ ^ 2 +
    Complex.ofReal (l * physicalCentralCutoff ((d : ℝ) / 2) (physicalMomentum ξ))

theorem analyticFrozenDenominator_coordinateShift (ε : ℝ≥0) (t l : ℝ)
    (r ξ : Point d) (j : Fin d) {σ : ℝ} (hσ : |σ| = 1) (z : ℂ) :
    analyticFrozenDenominator ε t l (analyticCoordinateShift r j σ z) ξ =
      ordinaryFrozenDenominatorPolynomial ε t l r ξ j σ z := by
  have hσsq : σ ^ 2 = 1 := by rw [← sq_abs, hσ]; norm_num
  have hσC : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσsq
  unfold analyticFrozenDenominator
  rw [analyticFrozenD_coordinateShift, analyticFrozenD_real, hσC, one_mul]
  unfold ordinaryFrozenDenominatorPolynomial ordinaryDenominatorPolynomial
  rfl

theorem differentiable_originalCoordinateDenominator (ε : ℝ≥0) (t l : ℝ)
    (r ξ : Point d) (j : Fin d) {σ : ℝ} (hσ : |σ| = 1) :
    Differentiable ℂ (fun z =>
      analyticFrozenDenominator ε t l (analyticCoordinateShift r j σ z) ξ) := by
  have he : (fun z => analyticFrozenDenominator ε t l (analyticCoordinateShift r j σ z) ξ) =
      ordinaryFrozenDenominatorPolynomial ε t l r ξ j σ := by
    funext z
    exact analyticFrozenDenominator_coordinateShift ε t l r ξ j hσ z
  rw [he]
  exact differentiable_ordinaryDenominatorPolynomial _ _ _ _

end HighDimensionalNeumannPolya
