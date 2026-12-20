module

public import HighDimensionalNeumannPolya.RowTable
public import HighDimensionalNeumannPolya.FiniteTraceInequalities

/-! A trace bound for a full interaction assembled from rectangular
entries. The estimate is independent of the common grid size. -/

@[expose] public noncomputable section
namespace HighDimensionalNeumannPolya
variable {ρ H : Type} [Fintype ρ] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

def rowProj (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (i : ρ) :
    Copies ρ H →L[ℂ] H := PiLp.proj 2 _ i

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem rowProj_norm (i : ρ) : ‖rowProj H i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact PiLp.norm_apply_le x i

omit [FiniteDimensional ℂ H] in
theorem rowEntry_expansion (D : Copies ρ H →L[ℂ] Copies ρ H) :
    D = ∑ i, ∑ j, (rowProj H i).adjoint.comp ((rowEntry D i j).comp (rowProj H j)) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [sum_apply]
  refine (sum_embed (D x)).symm.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [rowEntry_apply,map_sum,sum_apply]
  rfl

set_option maxHeartbeats 900000 in
theorem rowEntry_trace (D : Copies ρ H →L[ℂ] Copies ρ H) :
    traceNorm D ≤ ∑ i, ∑ j, traceNorm (rowEntry D i j) := by
  conv_lhs => rw [rowEntry_expansion D]
  apply (traceNorm_finiteSum _ _).trans
  apply Finset.sum_le_sum
  intro i _
  apply (traceNorm_finiteSum _ _).trans
  apply Finset.sum_le_sum
  intro j _
  exact finiteTrace_contract (rowEntry D i j)
    (adjoint_contraction (rowProj_norm (H:=H) i)) (rowProj_norm (H:=H) j)

end HighDimensionalNeumannPolya
