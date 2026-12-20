module

public import HighDimensionalNeumannPolya.PrimaryGrid

/-! In a shifted row the parametrix pays the trace norm of the
diagonal shift only, even if the original numerator has large trace. -/

@[expose] public noncomputable section
namespace HighDimensionalNeumannPolya
variable {d : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {U W M Y : H →L[ℂ] H}

theorem sideCost_shift (hu : ‖U‖ ≤ 1) (W M Y : H →L[ℂ] H) (u : ℝ) :
    sideCost U (W+Y) M u ≤ sideCost U W M u + 3*traceNorm Y := by
  have hv : ‖1-U‖ ≤ 2 := sideWeight_bound U hu false
  have h₁ : traceNorm ((W+Y)*U-U*M) ≤ traceNorm (W*U-U*M)+traceNorm Y := by
    rw [add_mul,add_sub_right_comm]
    apply (traceNorm_add_le (isTraceClass_of_finiteDimensional_domain _)
      (isTraceClass_of_finiteDimensional_domain _)).trans
    exact add_le_add_right ((traceNorm_comp_right_le (isTraceClass_of_finiteDimensional_domain Y)
      U).trans (mul_le_of_le_one_left ENNReal.toReal_nonneg hu)) _
  have h₂ : traceNorm ((W+Y)*(1-U)) ≤ traceNorm (W*(1-U)) + 2 * traceNorm Y := by
    rw [add_mul]
    apply (traceNorm_add_le (isTraceClass_of_finiteDimensional_domain _)
      (isTraceClass_of_finiteDimensional_domain _)).trans
    exact add_le_add_right ((traceNorm_comp_right_le (isTraceClass_of_finiteDimensional_domain Y)
      (1-U)).trans (mul_le_mul_of_nonneg_right hv ENNReal.toReal_nonneg)) _
  unfold sideCost
  linarith only [h₁,h₂]

theorem PrimaryGrid.refCost_shift (G : PrimaryGrid d ι H) (hu : ‖U‖ ≤ 1)
    (W Y : H →L[ℂ] H) (a : ι → ℝ) :
    G.refCost U (W+Y) a ≤ G.refCost U W a + 3*traceNorm Y :=
  sideCost_shift hu _ _ _ _

end HighDimensionalNeumannPolya
