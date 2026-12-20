module

public import HighDimensionalNeumannPolya.DensityCountNormalization
public import HighDimensionalNeumannPolya.DensityHeightPolynomialAbsorption

/-!
The manuscript numbers ordinary regions from one and the central region
by `d + 1`. These estimates absorb the shifted polynomial density budget,
remove the boundary pi factor and choose one positive constant for both
the count error and its spectral-threshold difference.
-/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

theorem successor_density_budget_le {D₀ : ℝ} (hD₀ : 0 ≤ D₀) (m n : ℕ) :
    D₀ * (2 + (n : ℝ)) ^ m ≤ (D₀ * 2 ^ m) * (1 + (n : ℝ)) ^ m := by
  calc
    _ ≤ D₀ * (2 * (1 + (n : ℝ))) ^ m :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity)
          (by have := Nat.cast_nonneg (α := ℝ) n; linarith) m)
        hD₀
    _ = _ := by rw [mul_pow]; ring

theorem exists_normalized_successor_count_constant {Λ₀ C c : ℝ}
    (hΛ₀ : 0 < Λ₀) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, ∀ S B Λ₁ Λ₂ A₁ A₂ : ℝ,
      0 ≤ S → 0 ≤ B → Λ₀ ≤ Λ₁ →
        |Real.pi * A₁| ≤ Λ₁⁻¹ * C * S * Real.exp (-c * (n : ℝ) / 2) * B →
          |Real.pi * (A₁ - A₂)| ≤
            |Λ₁ - Λ₂| * Λ₀⁻¹ ^ 2 * C * S * Real.exp (-c * (n : ℝ) / 2) * B →
            |A₁| ≤ K * S * Real.exp (-c * ((n + 1 : ℕ) : ℝ) / 2) * B ∧
              |A₁ - A₂| ≤ |Λ₁ - Λ₂| * K * S *
                Real.exp (-c * ((n + 1 : ℕ) : ℝ) / 2) * B := by
  let F : ℝ := (Λ₀⁻¹ + Λ₀⁻¹ ^ 2) * (C + 1)
  let K : ℝ := F / Real.pi * Real.exp (c / 2)
  have hF : 0 < F := by dsimp only [F]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  have hC₀ : C ≤ C + 1 := by linarith
  have hcoeff₀ : Λ₀⁻¹ * C ≤ F :=
    mul_le_mul (le_add_of_nonneg_right (sq_nonneg _)) hC₀ hC
      (by positivity)
  have hcoeff₂ : Λ₀⁻¹ ^ 2 * C ≤ F :=
    mul_le_mul (le_add_of_nonneg_left (inv_nonneg.mpr hΛ₀.le)) hC₀ hC
      (by positivity)
  refine ⟨K, hK, ?_⟩
  intro n S B Λ₁ Λ₂ A₁ A₂ hS hB hΛ₁ h₁ h₂
  have hΛ₁pos : 0 < Λ₁ := hΛ₀.trans_le hΛ₁
  have hcoeff₁ : Λ₁⁻¹ * C ≤ F :=
    (mul_le_mul_of_nonneg_right (inv_le_inv₀ hΛ₁pos hΛ₀ |>.mpr hΛ₁) hC).trans hcoeff₀
  have hshift : Real.exp (-c * (n : ℝ) / 2) =
      Real.exp (c / 2) * Real.exp (-c * ((n + 1 : ℕ) : ℝ) / 2) := by
    rw [← Real.exp_add, Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  constructor
  · calc
      |A₁| ≤ (Λ₁⁻¹ * C * S * Real.exp (-c * (n : ℝ) / 2) * B) / Real.pi :=
        abs_le_div_pi_of_pi_mul_bound h₁
      _ ≤ (F * S * Real.exp (-c * (n : ℝ) / 2) * B) / Real.pi :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcoeff₁ hS) (Real.exp_pos _).le) hB)
          Real.pi_pos.le
      _ = K * S * Real.exp (-c * ((n + 1 : ℕ) : ℝ) / 2) * B := by
        rw [hshift]
        dsimp only [K]
        ring
  · calc
      |A₁ - A₂| ≤
          (|Λ₁ - Λ₂| * Λ₀⁻¹ ^ 2 * C * S * Real.exp (-c * (n : ℝ) / 2) * B) /
            Real.pi := abs_le_div_pi_of_pi_mul_bound h₂
      _ = (|Λ₁ - Λ₂| * (Λ₀⁻¹ ^ 2 * C) * S *
          Real.exp (-c * (n : ℝ) / 2) * B) / Real.pi := by ring
      _ ≤ (|Λ₁ - Λ₂| * F * S * Real.exp (-c * (n : ℝ) / 2) * B) / Real.pi :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hcoeff₂ (abs_nonneg _)) hS)
              (Real.exp_pos _).le) hB) Real.pi_pos.le
      _ = |Λ₁ - Λ₂| * K * S *
          Real.exp (-c * ((n + 1 : ℕ) : ℝ) / 2) * B := by
        rw [hshift]
        dsimp only [K]
        ring

end HighDimensionalNeumannPolya
