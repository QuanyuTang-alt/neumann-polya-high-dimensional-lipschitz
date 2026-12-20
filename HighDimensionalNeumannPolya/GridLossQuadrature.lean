module

public import HighDimensionalNeumannPolya.GridRootPositive
public import HighDimensionalNeumannPolya.GridMassQuadrature

/-! The positive defect trace as a difference of quadrature sums. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
variable {ι H : Type} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem square_entry_re (b : OrthonormalBasis ι ℂ H) {T : H →L[ℂ] H}
    (ht : IsSelfAdjoint T) (i : ι) :
    (gridEntry b (T*T) i i).re = ∑ j, ‖gridEntry b T i j‖^2 := by
  have e (j : ι) : ‖gridEntry b T i j‖ = ‖⟪b j,T (b i)⟫_ℂ‖ := by
    rw [gridEntry,← ContinuousLinearMap.adjoint_inner_left,ht.adjoint_eq,norm_inner_symm]
  simp_rw [e]
  rw [b.sum_sq_norm_inner_right,gridEntry,mul_apply_eq_comp,
    ← ContinuousLinearMap.adjoint_inner_left,ht.adjoint_eq,inner_self_eq_norm_sq_to_K]
  change ((‖T (b i)‖ : ℂ)^2).re = _
  rw [← Complex.ofReal_pow,Complex.ofReal_re]

omit [CompleteSpace H] in
theorem mat_entry_re (D : GridBand d ι H) (C : GridSource d) (i : ι) :
    (gridEntry D.b (D.mat C.p) i i).re = D.w i^2 * ∫ x, (C.p x).re := by
  have h : 𝓕 C.p 0 = ∫ x, C.p x := by
    rw [Real.fourier_eq]
    simp
  have hi : (∫ x, (C.p x).re) = (∫ x, C.p x).re := integral_re C.int_p
  rw [GridBand.mat,gridPosition_entry,sub_self,h,hi]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

namespace Quadrature
variable {A : Set (Point d)} (Q : Quadrature A) (C : GridSource d)

theorem root_loss_entry (ε : ℝ≥0) (a t : ℝ) (i : Q.ι) :
    let D := Q.grid C
    (gridEntry D.b (D.rootLoss C ε a t) i i).re =
      D.w i^2 * (frozenRootSymbol ε a t (Q.ξ i))^2 * (∫ x, (C.p x).re) -
      ∑ j, D.w i^2 * D.w j^2 * powerRow C.p (frozenRootSymbol ε a t) (Q.ξ i) (Q.ξ j) := by
  have hmul (r : ℝ) (z : ℂ) : ((r:ℂ)*z).re = r*z.re := by simp
  dsimp only [GridBand.rootLoss]
  rw [gridEntry_right,gridEntry_left,gridEntry_sub,Q.root_eval,
    hmul,hmul,Complex.sub_re,mat_entry_re,
    square_entry_re _ ((Q.grid C).self_mat C.int_p C.p_real)]
  simp only [Q.mat_entry_norm,mul_sub,Finset.mul_sum]
  congr 1
  · ring
  apply Finset.sum_congr rfl
  intro j _
  unfold powerRow
  ring

theorem root_loss (ε : ℝ≥0) (a t : ℝ) :
    traceNorm ((Q.grid C).rootLoss C ε a t) =
      Q.single C (fun x => frozenRootSymbol ε a t x^2) * (∫ x, (C.p x).re) -
        Q.double C (powerRow C.p (frozenRootSymbol ε a t)) := by
  rw [traceNorm_positive_diagonal (Q.grid C).b
    ((Q.grid C).loss_nonneg C (Q.grid_norm C) _ _ _)]
  simp only [Q.root_loss_entry,Finset.sum_sub_distrib,single,double,Finset.sum_mul]
  rw [Finset.sum_comm]

end Quadrature
end HighDimensionalNeumannPolya
