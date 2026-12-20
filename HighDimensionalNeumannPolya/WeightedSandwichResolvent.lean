module

public import HighDimensionalNeumannPolya.ImaginaryCoerciveInverse
public import HighDimensionalNeumannPolya.ResolventCompressionAlgebra

/-!
Exact denominator conjugation for the analytic sandwich resolvent, and
its weighted norm bound from the positive imaginary numerical range.
The middle inverse and relative resolvent are actual ring inverses.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

section Algebra

variable {A : Type*} [Ring A]

theorem denominatorSandwich_factorization (D Z : A) (hD : IsUnit D) :
    1 - Ring.inverse D * Z * Ring.inverse D =
      Ring.inverse D * (D * D - Z) * Ring.inverse D := by
  rw [mul_sub, sub_mul]
  simp only [← mul_assoc, Ring.inverse_mul_cancel _ hD, one_mul]
  rw [Ring.mul_inverse_cancel D hD]

theorem denominatorSandwich_isUnit (D Z : A) (hD : IsUnit D)
    (hM : IsUnit (D * D - Z)) :
    IsUnit (1 - Ring.inverse D * Z * Ring.inverse D) := by
  rw [denominatorSandwich_factorization D Z hD]
  exact (hD.ringInverse.mul hM).mul hD.ringInverse

theorem denominatorSandwich_relativeResolvent (D Z : A) (hD : IsUnit D)
    (hM : IsUnit (D * D - Z)) :
    relativeResolvent (Ring.inverse D * Z * Ring.inverse D) =
      D * Ring.inverse (D * D - Z) * D := by
  unfold relativeResolvent
  rw [denominatorSandwich_factorization D Z hD,
    Ring.inverse_mul (Or.inl (hD.ringInverse.mul hM)),
    Ring.inverse_mul (Or.inl hD.ringInverse),
    Ring.inverse_inverse hD]
  simp only [mul_assoc]

end Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem weightedDenominatorSandwich_inverse_bound (D Z F : H →L[ℂ] H)
    (hD : IsUnit D) (hZ : IsSelfAdjoint Z)
    {c : ℝ≥0} (hc : 0 < c)
    (hM : ∀ v, (c : ℝ) * ‖v‖ ^ 2 ≤ (⟪v, (D * D) v⟫_ℂ).im) :
    IsUnit (1 - Ring.inverse D * Z * Ring.inverse D) ∧
      ‖Ring.inverse F *
          relativeResolvent (Ring.inverse D * Z * Ring.inverse D) * Ring.inverse F‖ ≤
        ‖Ring.inverse F * D‖ * (c : ℝ)⁻¹ * ‖D * Ring.inverse F‖ := by
  have hmid := imaginaryCoercivity_selfAdjoint_perturbation_inverse (D * D) Z hZ hc hM
  refine ⟨denominatorSandwich_isUnit D Z hD hmid.1, ?_⟩
  rw [denominatorSandwich_relativeResolvent D Z hD hmid.1]
  have he : Ring.inverse F * (D * Ring.inverse (D * D - Z) * D) * Ring.inverse F =
      (Ring.inverse F * D) * Ring.inverse (D * D - Z) * (D * Ring.inverse F) := by
    noncomm_ring
  rw [he]
  exact (norm_mul_le _ _).trans
    ((mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmid.2 (norm_nonneg _)) (norm_nonneg _)))

theorem weightedDenominatorSandwich_inverse_uniform (D Z F : H →L[ℂ] H)
    (hD : IsUnit D) (hZ : IsSelfAdjoint Z)
    {c : ℝ≥0} (hc : 0 < c)
    (hM : ∀ v, (c : ℝ) * ‖v‖ ^ 2 ≤ (⟪v, (D * D) v⟫_ℂ).im)
    {C : ℝ} (hC : 0 ≤ C)
    (hleft : ‖Ring.inverse F * D‖ ≤ C) (hright : ‖D * Ring.inverse F‖ ≤ C) :
    IsUnit (1 - Ring.inverse D * Z * Ring.inverse D) ∧
      ‖Ring.inverse F *
          relativeResolvent (Ring.inverse D * Z * Ring.inverse D) * Ring.inverse F‖ ≤
        C ^ 2 / c := by
  have h := weightedDenominatorSandwich_inverse_bound D Z F hD hZ hc hM
  refine ⟨h.1, h.2.trans ?_⟩
  calc
    _ ≤ C * (c : ℝ)⁻¹ * C := mul_le_mul
      (mul_le_mul_of_nonneg_right hleft (by positivity)) hright (norm_nonneg _)
      (mul_nonneg hC (by positivity))
    _ = _ := by ring

end HighDimensionalNeumannPolya
