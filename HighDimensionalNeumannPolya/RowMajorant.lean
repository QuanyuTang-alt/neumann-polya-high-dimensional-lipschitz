module

public import HighDimensionalNeumannPolya.RowTable
public import HighDimensionalNeumannPolya.PolarRowOrder

/-! Dominate each interaction by its two polar absolute values.
This preserves the support of every row, including after summation. -/

@[expose] public noncomputable section
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya
variable {ρ H : Type} [Fintype ρ] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : Copies ρ H →L[ℂ] Copies ρ H}

def rowMajorant (A : Copies ρ H →L[ℂ] Copies ρ H) (i : ρ) :=
  ∑ j, operatorModulus (rowEntry A j i)

theorem rowMajorant_self (A : Copies ρ H →L[ℂ] Copies ρ H) (i : ρ) :
    IsSelfAdjoint (rowMajorant A i) :=
  by
    apply isSelfAdjoint_sum
    intro j _
    exact operatorModulus_selfAdjoint _

theorem rowMajorant_trace [FiniteDimensional ℂ H] (A : Copies ρ H →L[ℂ] Copies ρ H) (i : ρ) :
    traceNorm (rowMajorant A i) ≤ ∑ j, traceNorm (rowEntry A j i) := by
  classical
  unfold rowMajorant
  generalize (Finset.univ : Finset ρ) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    refine (traceNorm_add_le (isTraceClass_of_finiteDimensional_domain _)
      (isTraceClass_of_finiteDimensional_domain _)).trans (add_le_add ?_ ih)
    rw [traceNorm,nuclearNorm_modulus]
    exact le_rfl

theorem rowMajorant_kill {i : ρ} {x : H} (h : ∀ j, rowEntry A j i x = 0) :
    rowMajorant A i x = 0 := by
  rw [rowMajorant,sum_apply]
  exact Finset.sum_eq_zero (fun j _ => operatorModulus_kill _ (h j))

theorem rowMajorant_inner (ha : IsSelfAdjoint A) (x : Copies ρ H) :
    |(⟪x,A x⟫_ℂ).re| ≤ (⟪x,finiteHilbertDiagonal (rowMajorant A) x⟫_ℂ).re := by
  let f (i j : ρ) :=
    (⟪x i,operatorModulus (rowEntry A j i) (x i)⟫_ℂ).re
  have he : (⟪x,finiteHilbertDiagonal (rowMajorant A) x⟫_ℂ).re = ∑ i, ∑ j, f i j := by
    simp only [PiLp.inner_apply,finiteHilbertDiagonal_apply,rowMajorant,sum_apply,
      inner_sum,Complex.re_sum,f]
  rw [he,rowEntry_inner]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)).trans ?_
  have h (i j : ρ) :
      2 * |(⟪x i,rowEntry A i j (x j)⟫_ℂ).re| ≤ f i j + f j i := by
    have hp := polarRow_abs_le (rowEntry A i j) (x i) (x j)
    rw [rowEntry_self ha] at hp
    exact hp
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ => h i j
  simp only [← Finset.mul_sum,Finset.sum_add_distrib] at hs
  rw [Finset.sum_comm (f:=fun i j => f j i)] at hs
  linarith only [hs]

theorem rowMajorant_order (ha : IsSelfAdjoint A) :
    -finiteHilbertDiagonal (rowMajorant A) ≤ A ∧ A ≤ finiteHilbertDiagonal (rowMajorant A) := by
  let Y := finiteHilbertDiagonal (rowMajorant A)
  have hy := finiteHilbertDiagonal_selfAdjoint (rowMajorant A) (rowMajorant_self A)
  constructor
  · apply neg_le_iff_add_nonneg.mpr
    refine ContinuousLinearMap.nonneg_iff_isPositive.mpr ⟨(ha.add hy).isSymmetric,fun x => ?_⟩
    change 0 ≤ (⟪(A + Y) x,x⟫_ℂ).re
    rw [← inner_conj_symm,Complex.conj_re,add_apply,inner_add_right,Complex.add_re]
    exact neg_le_iff_add_nonneg.mp (abs_le.mp (rowMajorant_inner ha x)).1
  · apply sub_nonneg.mp
    refine ContinuousLinearMap.nonneg_iff_isPositive.mpr ⟨(hy.sub ha).isSymmetric,fun x => ?_⟩
    change 0 ≤ (⟪(Y - A) x,x⟫_ℂ).re
    rw [← inner_conj_symm,Complex.conj_re,sub_apply,inner_sub_right,Complex.sub_re]
    exact sub_nonneg.mpr (abs_le.mp (rowMajorant_inner ha x)).2

end HighDimensionalNeumannPolya
