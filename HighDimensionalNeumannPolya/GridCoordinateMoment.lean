module

public import HighDimensionalNeumannPolya.CoordinateMask
public import HighDimensionalNeumannPolya.CoordinateMaskBound

/-! A high moment of a single coordinate controls the part omitted
by the three-block projection. Only continuous weights enter the moment. -/

@[expose] public noncomputable section
namespace HighDimensionalNeumannPolya
variable {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  (b : OrthonormalBasis ι ℂ H) (x : ι → ℝ) (A : H →L[ℂ] H) {h : ℝ}

def gridCoordinateMoment (n : ℕ) :=
  ∑ j, ∑ i, |x i - x j|^(2*n) * ‖gridEntry b A i j‖^2

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem gridCoordinateMoment_nonneg (n : ℕ) : 0 ≤ gridCoordinateMoment b x A n := by
  unfold gridCoordinateMoment
  positivity

theorem farMask_hs_moment (hh : 0 < h) (n : ℕ) :
    h^(2*n) * hilbertSchmidtNorm (farMask b x h A)^2 ≤ gridCoordinateMoment b x A n := by
  rw [gridEntry_hs b,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [farMask_entry]
  split
  · simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
    positivity
  · rename_i he
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le (coordBin_far hh he) _) (sq_nonneg _)

theorem farMask_hs_moment_bound (hh : 0 < h) (n : ℕ) {R : ℝ} (hr : 0 ≤ R)
    (hb : gridCoordinateMoment b x A n ≤ h^(2*n) * R^2) :
    hilbertSchmidtNorm (farMask b x h A) ≤ R :=
  (sq_le_sq₀ (hilbertSchmidtNorm_nonneg _) hr).mp
    (le_of_mul_le_mul_left ((farMask_hs_moment b x A hh n).trans hb) (by positivity))

theorem gridBracket_trace_le {R : ℝ} (hr : 0 ≤ R) (hx : ∀ i, |x i| ≤ R) :
    traceNorm (gridBracket b A x) ≤ 2*R*traceNorm A := by
  have hn := basisDiag_norm b hr hx
  have hu := mul_le_mul_of_nonneg_right hn (traceNorm_nonneg A)
  rw [gridBracket,two_mul,add_mul]
  exact (finiteTrace_sub _ _).trans
    (add_le_add ((finiteTrace_left A _).trans hu) ((finiteTrace_right A _).trans hu))

theorem gridBracket_hs_le {R : ℝ} (hr : 0 ≤ R) (hx : ∀ i, |x i| ≤ R) :
    hilbertSchmidtNorm (gridBracket b A x) ≤ 2*R*hilbertSchmidtNorm A := by
  have hn := basisDiag_norm b hr hx
  have hu := mul_le_mul_of_nonneg_right hn (hilbertSchmidtNorm_nonneg A)
  have ht := isHilbertSchmidt_of_finiteDimensional_domain A
  rw [gridBracket,two_mul,add_mul]
  exact (hilbertSchmidtNorm_sub_le (isHilbertSchmidt_of_finiteDimensional_domain _)
    (isHilbertSchmidt_of_finiteDimensional_domain _)).trans
    (add_le_add ((hilbertSchmidtNorm_comp_left_le ht _).trans hu)
      ((hilbertSchmidtNorm_comp_right_le ht _).trans hu))

end HighDimensionalNeumannPolya
