module

public import HighDimensionalNeumannPolya.ConditionalRow

/-! All density losses for a single coordinate are polynomial
in its index and independent of the number of momentum cells. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
namespace HighDimensionalNeumannPolya
open ComplexNeumann

variable {δ b κ h ε : ℝ}

theorem lineDensityCost_nonneg (δ b : ℝ) (hk : 0 < κ) (hh : 0 < h) :
    0 ≤ lineDensityCost δ b κ h :=
  mul_nonneg (by positivity) (scaledDensityDerivativeCost_nonneg _ _ hh.le)

theorem lineDensityCost_le (hk : 0 < κ) (hh : 0 < h) (hh' : h ≤ 1)
    {B : ℝ} (hb : ∀ k ≤ 24, densityDerivativeL1 (fun x => (frozenDensity δ b x : ℂ)) k ≤ B) :
    lineDensityCost δ b κ h ≤ (κ*h)⁻¹ * (4*B) := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold scaledDensityDerivativeCost
  refine (Finset.sum_le_sum (g := fun _ => B) ?_).trans_eq ?_
  · intro k hkr
    have hl := Finset.mem_range.mp hkr
    exact (mul_le_of_le_one_left (densityDerivativeL1_nonneg _ _)
      (pow_le_one₀ hh.le hh')).trans (hb k (by omega))
  · simp

theorem baseLineCost_le (hε : 0 < ε) (i : ℕ) (hk : 0 < κ) (hh : 0 < h) (hh' : h ≤ 1) :
    lineDensityCost (baseWidth ε i) 0 κ h ≤
      (κ*h)⁻¹ * (4*primaryDensityCost ε) * (2 + (i : ℝ))^48 := by
  rw [mul_assoc, mul_assoc]
  exact lineDensityCost_le hk hh hh' (fun _ hk => baseDensity_derivativeL1 hε i 0 hk)

theorem penaltyLineCost_le :
    lineDensityCost (1/2) (3/2) (1/2) 1 ≤ 8*primaryDensityCost 1 := by
  apply (lineDensityCost_le (by norm_num : (0:ℝ) < 1/2) one_pos le_rfl
    (fun _ hk => penaltyDensity_derivativeL1 (3/2) hk)).trans_eq
  ring

end HighDimensionalNeumannPolya
