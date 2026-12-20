module

public import HighDimensionalNeumannPolya.SmoothFrameComparison
public import HighDimensionalNeumannPolya.TailApproximation

/-!
# Neumann Pólya inequalities for Lipschitz domains in high dimension

The statements below expand the targets in `SharpStatements`. All
auxiliary estimates, including the small-variance tail estimate, are
proved in this project.
-/

@[expose] public section

namespace HighDimensionalNeumannPolya

theorem smallVarianceTail : SmallVarianceTail :=
  smallTail_of_approximateCommutator approximateCommutator

/-- Theorem 1.2 (`sharp:goal`). The dimension threshold depends only
on c. The count includes multiplicities and excludes the endpoint E. -/
theorem sharpGoal :
    ∀ c : ℝ, 0 < c → c < 1 → ∃ d₀ : ℕ, 2 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : LipschitzDomain d, ∀ E : ℝ, ∀ hE : 0 < E,
        (1 + c * Ω.alpha E hE) * Ω.W E ≤ (Ω.N E : ℝ) ∧
        Ω.W E < (1 + c * Ω.alpha E hE) * Ω.W E :=
  sharpGoal_of_smallVarianceTail smallVarianceTail

/-- Theorem 1.1 (`sharp:indices`). One threshold works for all domains
and all positive indices. The constant eigenfunction has index zero. -/
theorem sharpIndices :
    ∃ dStar : ℕ, 2 ≤ dStar ∧ ∀ d : ℕ, dStar ≤ d → ∀ Ω : LipschitzDomain d,
      ∀ j : ℕ, 1 ≤ j →
        Ω.mu j < 4 * Real.pi ^ 2 * ((j : ℝ) / (omega d * Ω.vol)) ^ (2 / (d : ℝ)) :=
  sharpIndices_of_sharpGoal sharpGoal

end HighDimensionalNeumannPolya
