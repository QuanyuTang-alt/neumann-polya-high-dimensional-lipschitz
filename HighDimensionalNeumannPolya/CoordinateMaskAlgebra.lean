module

public import HighDimensionalNeumannPolya.CoordinateMaskBound

/-! The coordinate projections commute with diagonal commutators.
In particular the quadratic displacement can be split one direction
at a time. -/

@[expose] public noncomputable section
namespace HighDimensionalNeumannPolya
variable {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (b : OrthonormalBasis ι ℂ H) (x : ι → ℝ) (h : ℝ) (A B : H →L[ℂ] H)

theorem nearMask_add : nearMask b x h (A+B) = nearMask b x h A + nearMask b x h B := by
  apply gridEntry_ext b
  intro i j
  rw [nearMask_entry,gridEntry_add,gridEntry_add,nearMask_entry,nearMask_entry]
  split <;> simp

theorem nearMask_bracket (z : ι → ℝ) :
    nearMask b x h (gridBracket b A z) = gridBracket b (nearMask b x h A) z := by
  apply gridEntry_ext b
  intro i j
  rw [nearMask_entry,gridEntry_bracket,gridEntry_bracket,nearMask_entry]
  split <;> simp

theorem farMask_bracket (z : ι → ℝ) :
    farMask b x h (gridBracket b A z) = gridBracket b (farMask b x h A) z := by
  apply gridEntry_ext b
  intro i j
  rw [farMask_entry,gridEntry_bracket,gridEntry_bracket,farMask_entry]
  split <;> simp

omit [CompleteSpace H] in
theorem nearMask_farMask : nearMask b x h A + farMask b x h A = A := by
  rw [farMask,add_sub_cancel]

omit [CompleteSpace H] in
theorem gridBracket_add (z : ι → ℝ) :
    gridBracket b (A+B) z = gridBracket b A z + gridBracket b B z := by
  simp only [gridBracket,mul_add,add_mul]
  abel

omit [CompleteSpace H] in
theorem gridBracket_sub (z : ι → ℝ) :
    gridBracket b (A-B) z = gridBracket b A z - gridBracket b B z := by
  simp only [gridBracket,mul_sub,sub_mul]
  abel

theorem gridBracket_swap (z : ι → ℝ) :
    gridBracket b (gridBracket b A x) z = gridBracket b (gridBracket b A z) x := by
  apply gridEntry_ext b
  intro i j
  simp only [gridEntry_bracket]
  ring

variable [FiniteDimensional ℂ H]

theorem nearMask_hs : hilbertSchmidtNorm (nearMask b x h A) ≤ hilbertSchmidtNorm A := by
  apply (sq_le_sq₀ (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _)).mp
  rw [gridEntry_hs b,gridEntry_hs b A]
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro i _
  rw [nearMask_entry]
  split
  · exact le_rfl
  · simp

theorem farMask_hs_norm : hilbertSchmidtNorm (farMask b x h A) ≤ hilbertSchmidtNorm A :=
  (sq_le_sq₀ (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _)).mp
    (farMask_hs b x (h:=h) A)

variable {h}
theorem nearMask_linear_trace (hh : 0 < h) :
    traceNorm (nearMask b x h (gridBracket b A x)) ≤ 12*h*traceNorm A := by
  simpa only [mul_one,Function.id_comp] using nearMask_bracket_trace b x A hh zero_le_one
    (ψ:=id) (by simp)

theorem nearMask_quadratic_trace (hh : 0 < h) :
    traceNorm (nearMask b x h (gridBracket b (gridBracket b A x) x)) ≤
      12*h*(12*h*traceNorm A) := by
  have he : nearMask b x h (gridBracket b (gridBracket b A x) x) =
      nearMask b x h (gridBracket b (nearMask b x h (gridBracket b A x)) x) := by
    apply gridEntry_ext b
    intro i j
    simp only [nearMask_entry,gridEntry_bracket]
    split <;> simp
  rw [he]
  exact (nearMask_linear_trace b x _ hh).trans
    (mul_le_mul_of_nonneg_left (nearMask_linear_trace b x A hh) (by positivity))

end HighDimensionalNeumannPolya
