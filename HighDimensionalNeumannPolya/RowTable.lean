module

public import HighDimensionalNeumannPolya.HilbertRowInverse
public import HighDimensionalNeumannPolya.UniformTraceFactor

/-! Matrix entries for copies of one finite momentum space. -/

@[expose] public noncomputable section
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya

variable {ρ H : Type} [Fintype ρ] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def table (A : ρ → ρ → H →L[ℂ] H) : Copies ρ H →L[ℂ] Copies ρ H :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => finiteHilbertColumnSum (A i))

omit [CompleteSpace H] in
theorem table_apply (A : ρ → ρ → H →L[ℂ] H) (v : Copies ρ H) (i : ρ) :
    table A v i = ∑ j, A i j (v j) := finiteHilbertColumnSum_apply _ v

theorem rowEntry_table (A : ρ → ρ → H →L[ℂ] H) (i j : ρ) :
    rowEntry (table A) i j = A i j := by
  classical
  rw [rowEntry,← finiteHilbertSlot_adjoint (E:=fun _ : ρ => H) j,ContinuousLinearMap.adjoint_adjoint]
  ext x
  exact finiteHilbertColumnSum_single (A i) j x

theorem sum_embed (v : Copies ρ H) : ∑ j, (PiLp.proj 2 (fun _ : ρ => H) j : Copies ρ H →L[ℂ] H).adjoint (v j) = v := by
  apply ext_inner_left ℂ
  intro w
  rw [inner_sum,PiLp.inner_apply]
  simp only [ContinuousLinearMap.adjoint_inner_right,PiLp.proj_apply]

theorem rowEntry_apply (A : Copies ρ H →L[ℂ] Copies ρ H) (v : Copies ρ H) (i : ρ) :
    A v i = ∑ j, rowEntry A i j (v j) := by
  conv_lhs => rw [← sum_embed v]
  change (PiLp.proj 2 (fun _ : ρ => H) i : Copies ρ H →L[ℂ] H) (A _) = _
  rw [map_sum,map_sum]
  rfl

theorem table_rowEntry (A : Copies ρ H →L[ℂ] Copies ρ H) : table (rowEntry A) = A := by
  ext v i
  exact (table_apply _ _ _).trans (rowEntry_apply _ _ _).symm

theorem rowEntry_adjoint (A : Copies ρ H →L[ℂ] Copies ρ H) (i j : ρ) :
    (rowEntry A i j).adjoint = rowEntry A.adjoint j i := by
  simp only [rowEntry,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_assoc]

theorem rowEntry_self {A : Copies ρ H →L[ℂ] Copies ρ H} (ha : IsSelfAdjoint A) (i j : ρ) :
    (rowEntry A i j).adjoint = rowEntry A j i := by
  rw [rowEntry_adjoint,ha.adjoint_eq]

theorem table_self {A : ρ → ρ → H →L[ℂ] H} (h : ∀ i j, (A i j).adjoint = A j i) :
    IsSelfAdjoint (table A) := by
  change (table A).adjoint = table A
  have he : rowEntry (table A).adjoint = A := by
    funext i j
    rw [← rowEntry_adjoint,rowEntry_table,h]
  exact (table_rowEntry _).symm.trans (congrArg table he)

theorem rowEntry_inner (A : Copies ρ H →L[ℂ] Copies ρ H) (v : Copies ρ H) :
    (⟪v,A v⟫_ℂ).re = ∑ i, ∑ j, (⟪v i,rowEntry A i j (v j)⟫_ℂ).re := by
  rw [PiLp.inner_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [rowEntry_apply,inner_sum,Complex.re_sum]

end HighDimensionalNeumannPolya
