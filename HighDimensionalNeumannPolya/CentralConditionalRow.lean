module

public import HighDimensionalNeumannPolya.PhysicalRow

/-! The scalar penalty gives the positive signed line for the
central row, even at zero momentum. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ε : ℝ≥0} {t eig : ℝ}

theorem PhysicalRow.central (D : PhysicalRow d ι H)
    (he : 0 < (ε:ℝ)) (t : ℝ) (hg : 1/2 ≤ eig) (hm : ∀ i, D.m i = 1) :
    ConditionalRow (D.matrix ε t eig) (centralConditional d he) (1/2) 1 1 := by
  refine ⟨(D.continuous_matrix _ _ _).measurable,D.self_matrix _ _ _,?_⟩
  filter_upwards with p
  let M (i : ι) (z : ℂ) := (eig * physicalFrozenD ε t p.2 (D.y i)^2 : ℝ) +
    ((eig:ℂ) * z + D.a i)
  refine ⟨⟨fun z => finiteBasisDiagonal D.b (fun i => M i z) - D.W,
    by norm_num,by norm_num,one_pos,le_rfl,abs_one,?_,?_,fun _ => D.self_matrix _ _ _ _,?_⟩⟩
  · intro z
    exact (analyticAt_finiteBasisDiagonal D.b M (fun i =>
      analyticAt_const.add ((analyticAt_const.mul analyticAt_id).add analyticAt_const))).sub
        analyticAt_const
  · intro s
    simp only [M,matrix,physicalMatrixFamily,offset,centralConditional,hm,mul_one,
      Complex.ofReal_add,Complex.ofReal_mul]
  · intro u hu s _ w
    rw [sub_apply,inner_sub_right,Complex.sub_im,
      selfAdjoint_inner_im_zero D.W D.self,sub_zero]
    apply finiteBasisDiagonal_signed_lower
    intro i
    simp only [M,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
      Complex.I_re,Complex.I_im,mul_zero,zero_add,one_mul,add_zero,zero_mul]
    exact mul_le_mul_of_nonneg_right hg hu.1.le

end HighDimensionalNeumannPolya
