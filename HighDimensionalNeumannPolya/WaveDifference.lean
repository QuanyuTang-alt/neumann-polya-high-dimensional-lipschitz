module

public import HighDimensionalNeumannPolya.TestTraceExpansion

/-! The unitary Duhamel bound for two self-adjoint generators. -/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem norm_operatorWave_sub_le {A B : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (u : ℝ) :
    ‖operatorWave B u - operatorWave A u‖ ≤ |u| * ‖B - A‖ := by
  have hb (r : ℝ) :
      ‖operatorWave B ((1 - r) * u) * (B - A) * operatorWave A (r * u)‖ ≤ ‖B - A‖ := by
    calc
      _ ≤ ‖operatorWave B ((1 - r) * u) * (B - A)‖ * ‖operatorWave A (r * u)‖ :=
        norm_mul_le _ _
      _ ≤ (1 * ‖B - A‖) * 1 := by
        gcongr
        · exact (norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (norm_operatorWave_le hB _) (norm_nonneg _))
        · exact norm_operatorWave_le hA _
      _ = _ := by ring
  have hi : ‖∫ r in (0 : ℝ)..1,
      operatorWave B ((1 - r) * u) * (B - A) * operatorWave A (r * u)‖ ≤ ‖B - A‖ := by
    simpa only [sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (fun r _ => hb r)
  rw [operatorWave_duhamel B A u, norm_smul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_I, mul_one]
  exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)

theorem norm_operatorWave_sub_le_two {A B : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (u : ℝ) :
    ‖operatorWave B u - operatorWave A u‖ ≤ 2 := by
  exact (norm_sub_le _ _).trans
    ((add_le_add (norm_operatorWave_le hB u) (norm_operatorWave_le hA u)).trans_eq (by norm_num))

theorem norm_operatorWave_sub_le_min {A B : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (u : ℝ) :
    ‖operatorWave B u - operatorWave A u‖ ≤ min 2 (|u| * ‖B - A‖) :=
  le_min (norm_operatorWave_sub_le_two hA hB u) (norm_operatorWave_sub_le hA hB u)

end HighDimensionalNeumannPolya
