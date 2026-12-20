module

public import HighDimensionalNeumannPolya.AlmostAnalyticAreaBound
public import HighDimensionalNeumannPolya.CutoffPolynomialBounds
public import HighDimensionalNeumannPolya.OrdinaryAnalyticDenominator

/-!
The exact almost-analytic height factor costs at most the pole order.
For the manuscript's indexed ordinary strip height this is a polynomial
in the index, absorbed by half of any positive exponential rate.
-/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

open ComplexNeumann

def almostAnalyticAreaHeightFactor (N q : ℕ) (U : ℝ) : ℝ :=
  (U ^ (N + 1))⁻¹ * (U ^ (N - q + 1) / ((N - q : ℕ) + 1 : ℝ))

theorem almostAnalyticAreaHeightFactor_eq {U : ℝ} (hU : U ≠ 0)
    {N q : ℕ} (hq : q ≤ N) :
    almostAnalyticAreaHeightFactor N q U = U⁻¹ ^ q / ((N - q : ℕ) + 1 : ℝ) := by
  have he : N + 1 = (N - q + 1) + q := by omega
  have hc : (U ^ (N + 1))⁻¹ * U ^ (N - q + 1) = U⁻¹ ^ q := by
    rw [he, pow_add, mul_inv_rev]
    calc
      _ = (U ^ q)⁻¹ * ((U ^ (N - q + 1))⁻¹ * U ^ (N - q + 1)) := by ring
      _ = U⁻¹ ^ q := by
        rw [inv_mul_cancel₀ (pow_ne_zero _ hU), mul_one, inv_pow]
  unfold almostAnalyticAreaHeightFactor
  rw [← mul_div_assoc, hc]

theorem almostAnalyticAreaHeightFactor_nonneg {U : ℝ} (hU : 0 ≤ U) (N q : ℕ) :
    0 ≤ almostAnalyticAreaHeightFactor N q U := by
  unfold almostAnalyticAreaHeightFactor
  positivity

theorem almostAnalyticAreaHeightFactor_le {U : ℝ} (hU : 0 < U)
    {N q : ℕ} (hq : q ≤ N) :
    almostAnalyticAreaHeightFactor N q U ≤ U⁻¹ ^ q := by
  rw [almostAnalyticAreaHeightFactor_eq hU.ne' hq]
  exact div_le_self (pow_nonneg (inv_nonneg.mpr hU.le) _)
    (by have h : (0 : ℝ) ≤ (N - q : ℕ) := Nat.cast_nonneg _; linarith)

theorem indexed_strip_inverse_height (ε : ℝ) (n q : ℕ) :
    (ε * decayWeight n)⁻¹ ^ q = ε⁻¹ ^ q * (1 + (n : ℝ)) ^ (2 * q) := by
  unfold decayWeight
  simp only [one_div, mul_inv_rev, inv_inv, mul_pow, ← pow_mul]
  ring

theorem exists_indexed_strip_height_absorption {ε c : ℝ}
    (hε : 0 < ε) (hc : 0 < c) (q : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n N : ℕ, q ≤ N →
      almostAnalyticAreaHeightFactor N q (ε * decayWeight n) * Real.exp (-c * (n : ℝ)) ≤
        K * Real.exp (-c * (n : ℝ) / 2) := by
  have hpoly : CutoffPolynomialBound (fun R : ℝ => (1 + R) ^ (2 * q)) :=
    ((CutoffPolynomialBound.const 1).add CutoffPolynomialBound.id).pow (2 * q)
  obtain ⟨K, hK, hbnd⟩ := hpoly.exponential_absorption hc
  refine ⟨ε⁻¹ ^ q * K, mul_nonneg (pow_nonneg (inv_nonneg.mpr hε.le) _) hK, ?_⟩
  intro n N hq
  have hp : (1 + (n : ℝ)) ^ (2 * q) * Real.exp (-c * (n : ℝ)) ≤
      K * Real.exp (-c * (n : ℝ) / 2) := by
    simpa only [abs_of_nonneg (pow_nonneg (by positivity : 0 ≤ 1 + (n : ℝ)) _)]
      using hbnd n (Nat.cast_nonneg n)
  calc
    _ ≤ (ε * decayWeight n)⁻¹ ^ q * Real.exp (-c * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right
        (almostAnalyticAreaHeightFactor_le (mul_pos hε (decayWeight_pos n)) hq)
        (Real.exp_pos _).le
    _ = ε⁻¹ ^ q * ((1 + (n : ℝ)) ^ (2 * q) * Real.exp (-c * (n : ℝ))) := by
      rw [indexed_strip_inverse_height]
      ring
    _ ≤ ε⁻¹ ^ q * (K * Real.exp (-c * (n : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left hp (pow_nonneg (inv_nonneg.mpr hε.le) _)
    _ = _ := by ring

end HighDimensionalNeumannPolya
