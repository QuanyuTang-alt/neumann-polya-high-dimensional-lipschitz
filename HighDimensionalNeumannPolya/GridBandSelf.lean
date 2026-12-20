module

public import HighDimensionalNeumannPolya.GridBand

/-! Adjoint relation for real position coefficients, with no assumption
on the quadrature rule. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace
open scoped ComplexConjugate InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
namespace GridBand
variable {d : ℕ} {ι H : Type} [Fintype ι] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]
  (D : GridBand d ι H) {a : Point d → ℂ}

theorem self_mat (ha : Integrable a) (hr : ∀ x, conj (a x) = a x) :
    IsSelfAdjoint (D.mat a) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff',mat,gridPosition_integral _ _ _ _ ha]
  have hi := gridPlaneKernel_integrable D.b D.ξ D.w D.w ha
  apply gridEntry_ext D.b
  intro i j
  rw [gridEntry_adjoint,gridEntry_integral D.b hi,gridEntry_integral D.b hi,Complex.star_def,
    ← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  let v := gridPlaneVector D.b D.ξ D.w x
  change conj ⟪D.b j,InnerProductSpace.rankOne ℂ (a x • v) v (D.b i)⟫_ℂ =
    ⟪D.b i,InnerProductSpace.rankOne ℂ (a x • v) v (D.b j)⟫_ℂ
  simp only [InnerProductSpace.rankOne_apply,inner_smul_right,map_mul,hr,inner_conj_symm]
  ring

end GridBand
end HighDimensionalNeumannPolya
