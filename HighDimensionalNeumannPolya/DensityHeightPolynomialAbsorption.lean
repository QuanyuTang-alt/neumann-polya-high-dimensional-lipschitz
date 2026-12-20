module

public import HighDimensionalNeumannPolya.IndexedStripHeightAbsorption

/-!
One exponential absorbs the density derivative budget and the strip
height together. Constants precede the index, density budget and Taylor
order; both ordinary indexed heights and the central fixed height occur.
-/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

open ComplexNeumann

theorem exists_polynomial_density_absorption {c D₀ : ℝ}
    (hc : 0 < c) (hD₀ : 0 ≤ D₀) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ∀ D : ℝ,
      D ≤ D₀ * (1 + (n : ℝ)) ^ m →
        D * Real.exp (-c * (n : ℝ)) ≤ K * Real.exp (-c * (n : ℝ) / 2) := by
  have hpoly : CutoffPolynomialBound (fun R : ℝ => (1 + R) ^ m) :=
    ((CutoffPolynomialBound.const 1).add CutoffPolynomialBound.id).pow m
  obtain ⟨K, hK, hbnd⟩ := hpoly.exponential_absorption hc
  refine ⟨D₀ * K, mul_nonneg hD₀ hK, ?_⟩
  intro n D hD
  have hp : (1 + (n : ℝ)) ^ m * Real.exp (-c * (n : ℝ)) ≤
      K * Real.exp (-c * (n : ℝ) / 2) := by
    simpa only [abs_of_nonneg (pow_nonneg (by positivity : 0 ≤ 1 + (n : ℝ)) _)]
      using hbnd n (Nat.cast_nonneg n)
  calc
    _ ≤ (D₀ * (1 + (n : ℝ)) ^ m) * Real.exp (-c * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le
    _ = D₀ * ((1 + (n : ℝ)) ^ m * Real.exp (-c * (n : ℝ))) := by ring
    _ ≤ D₀ * (K * Real.exp (-c * (n : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left hp hD₀
    _ = _ := by ring

theorem exists_density_indexed_height_absorption {ε c D₀ : ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hD₀ : 0 ≤ D₀) (m q : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n N : ℕ, q ≤ N →
      ∀ D : ℝ, 0 ≤ D → D ≤ D₀ * (1 + (n : ℝ)) ^ m →
        D * almostAnalyticAreaHeightFactor N q (ε * decayWeight n) *
          Real.exp (-c * (n : ℝ)) ≤ K * Real.exp (-c * (n : ℝ) / 2) := by
  obtain ⟨K, hK, hbnd⟩ := exists_polynomial_density_absorption hc
    (mul_nonneg hD₀ (pow_nonneg (inv_nonneg.mpr hε.le) q)) (m + 2 * q)
  refine ⟨K, hK, ?_⟩
  intro n N hq D hD hpoly
  apply hbnd n
  calc
    _ ≤ D * (ε * decayWeight n)⁻¹ ^ q :=
      mul_le_mul_of_nonneg_left
        (almostAnalyticAreaHeightFactor_le (mul_pos hε (decayWeight_pos n)) hq) hD
    _ ≤ (D₀ * (1 + (n : ℝ)) ^ m) * (ε * decayWeight n)⁻¹ ^ q :=
      mul_le_mul_of_nonneg_right hpoly
        (pow_nonneg (inv_nonneg.mpr (mul_pos hε (decayWeight_pos n)).le) _)
    _ = _ := by rw [indexed_strip_inverse_height, pow_add]; ring

theorem exists_density_fixed_height_absorption {U c D₀ : ℝ}
    (hU : 0 < U) (hc : 0 < c) (hD₀ : 0 ≤ D₀) (m q : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n N : ℕ, q ≤ N →
      ∀ D : ℝ, 0 ≤ D → D ≤ D₀ * (1 + (n : ℝ)) ^ m →
        D * almostAnalyticAreaHeightFactor N q U *
          Real.exp (-c * (n : ℝ)) ≤ K * Real.exp (-c * (n : ℝ) / 2) := by
  obtain ⟨K, hK, hbnd⟩ := exists_polynomial_density_absorption hc
    (mul_nonneg hD₀ (pow_nonneg (inv_nonneg.mpr hU.le) q)) m
  refine ⟨K, hK, ?_⟩
  intro n N hq D hD hpoly
  apply hbnd n
  calc
    _ ≤ D * U⁻¹ ^ q :=
      mul_le_mul_of_nonneg_left (almostAnalyticAreaHeightFactor_le hU hq) hD
    _ ≤ (D₀ * (1 + (n : ℝ)) ^ m) * U⁻¹ ^ q :=
      mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ = _ := by ring

theorem abs_le_of_density_height_estimate
    {A F C C' D H E E' K : ℝ}
    (hF : 0 ≤ F) (hC : 0 ≤ C) (hCC' : C ≤ C')
    (hK : 0 ≤ K) (hE' : 0 ≤ E')
    (h : |A| ≤ F * C * D * E * H)
    (habs : D * H * E ≤ K * E') :
    |A| ≤ F * (C' * K) * E' := by
  calc
    _ ≤ F * C * D * E * H := h
    _ = (F * C) * (D * H * E) := by ring
    _ ≤ (F * C) * (K * E') :=
      mul_le_mul_of_nonneg_left habs (mul_nonneg hF hC)
    _ ≤ (F * C') * (K * E') :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCC' hF) (mul_nonneg hK hE')
    _ = _ := by ring

end HighDimensionalNeumannPolya
