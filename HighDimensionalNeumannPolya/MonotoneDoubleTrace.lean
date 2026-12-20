module

public import HighDimensionalNeumannPolya.TraceDiagonalExpansion
public import HighDimensionalNeumannPolya.SymmetricPairSum

/-!
For a positive trace-class operator and a bounded self-adjoint multiplier,
the second commutator has nonnegative diagonal sum against every increasing
spectral weight with values between zero and one.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {A : H →L[ℂ] H}

theorem summable_weighted_diagonal {ι : Type*} (b : HilbertBasis ι ℂ H)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hc : IsTraceClass A) :
    Summable (fun i => w i * realDiagonal A (b i)) := by
  refine Summable.of_norm_bounded (hc.summable_norm_diagonal b) fun i => ?_
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hw i).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hw i).2).trans
    (Complex.abs_re_le_norm _)

namespace TraceEigenbasis

variable (e : TraceEigenbasis A)

theorem summable_matrix_entries (hc : IsTraceClass A) (hp : A.IsPositive) (M : H →L[ℂ] H) :
    Summable (fun p : e.ι × e.ι => e.val p.1 * ‖⟪e.b p.2, M (e.b p.1)⟫_ℂ‖ ^ 2) := by
  have hs (i : e.ι) := (hilbertBasis_hasSum_norm_inner_sq e.b (M (e.b i))).mul_left (e.val i)
  refine (summable_prod_of_nonneg (fun p => mul_nonneg (e.nonneg hp p.1)
    (sq_nonneg _))).mpr ⟨fun i => (hs i).summable, ?_⟩
  simp_rw [(hs _).tsum_eq]
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (e.nonneg hp i) (sq_nonneg _))
    (fun i => ?_) ((e.hasSum_val hc).summable.mul_right (‖M‖ ^ 2))
  have hb := M.le_opNorm (e.b i)
  rw [e.norm_eq_one, mul_one] at hb
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) (e.nonneg hp i)

theorem double_commutator_diagonal (hp : A.IsPositive) {M : H →L[ℂ] H}
    (hM : IsSelfAdjoint M) (i : e.ι) :
    realDiagonal (M * (M * A - A * M) - (M * A - A * M) * M) (e.b i) =
      2 * (e.val i * ‖M (e.b i)‖ ^ 2 - realDiagonal A (M (e.b i))) := by
  rw [mul_sub, sub_mul, ← mul_assoc M M A, ← mul_assoc M A M, mul_assoc A M M,
    realDiagonal_sub, realDiagonal_sub, realDiagonal_sub,
    realDiagonal_mul_of_eigen_right (e.eigen i),
    realDiagonal_mul_of_eigen_left hp.isSymmetric (e.eigen i),
    realDiagonal_sandwich M hM.isSymmetric, realDiagonal_square M hM.isSymmetric]
  ring

theorem double_commutator_nonneg (hc : IsTraceClass A) (hp : A.IsPositive)
    {M : H →L[ℂ] H} (hM : IsSelfAdjoint M)
    (w : e.ι → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hm : ∀ i j, e.val i ≤ e.val j → w i ≤ w j) :
    0 ≤ ∑' i, w i * realDiagonal (M * (M * A - A * M) - (M * A - A * M) * M) (e.b i) := by
  let k := fun i j => ‖⟪e.b j, M (e.b i)⟫_ℂ‖ ^ 2
  have hs (i j) : k i j = k j i := by
    dsimp only [k]
    rw [← symmetric_inner_eq hM.isSymmetric, norm_inner_symm]
  have hb := monotone_pair_sum_nonneg e.val w k (e.nonneg hp) hw hm
    (fun _ _ => sq_nonneg _) hs (e.summable_matrix_entries hc hp M)
  have hsum (i : e.ι) :
      (∑' j, w i * ((e.val i - e.val j) * k i j)) =
        w i * (e.val i * ‖M (e.b i)‖ ^ 2 - realDiagonal A (M (e.b i))) := by
    have h₁ := (hilbertBasis_hasSum_norm_inner_sq e.b (M (e.b i))).mul_left (e.val i)
    have h₂ := hasSum_realDiagonal_eigen e.b A hp.isSymmetric e.val e.eigen (M (e.b i))
    exact (((h₁.sub h₂).mul_left (w i)).congr_fun
      (fun j => by dsimp only [k]; rw [sub_mul])).tsum_eq
  refine (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hb).trans_eq ?_
  rw [← tsum_mul_left]
  apply tsum_congr
  intro i
  rw [hsum, e.double_commutator_diagonal hp hM, mul_left_comm]

end TraceEigenbasis

end HighDimensionalNeumannPolya
