module

public import HighDimensionalNeumannPolya.QuadratureMultiplier
public import HighDimensionalNeumannPolya.QuadratureLift

/-! Intertwining of the diagonal calculus on both sides of an
extended matrix. No convergence of the step projections is needed. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter Metric
open scoped Topology
variable {A : Set (Point d)}
namespace Quadrature
variable (Q : Quadrature A)
variable {m : BoundedSymbol (Point d)} {u : Q.ι → ℝ}

theorem diag_intertwine (M : BoundedSymbol (Point d))
    (h : ∀ i, ∀ x ∈ Q.cell i, M.symbol x = (u i : ℂ)) :
    Q.embed.comp (basisDiag Q.basis u) = (M.operator volume).comp Q.embed := by
  apply basis_ext Q.basis
  intro i
  rw [ContinuousLinearMap.comp_apply,basisDiag_apply,map_smul,
    ContinuousLinearMap.comp_apply,Q.embed_basis]
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (u i : ℂ) (Q.vector i),
    M.operator_coeFn volume (Q.vector i),Q.vector_coe i] with x hs hm hv
  rw [hs,Pi.smul_apply,smul_eq_mul,hm]
  by_cases hx : x ∈ Q.cell i
  · rw [h i x hx]
  rw [hv,indicator_of_notMem hx,mul_zero,mul_zero]

theorem lift_left (h : ∀ i, m.symbol (Q.ξ i) = (u i : ℂ)) (T : Q.space →L[ℂ] Q.space) :
    Q.lift (basisDiag Q.basis u * T) = (Q.replace m).operator volume * Q.lift T := by
  have e := Q.diag_intertwine (u:=u) (Q.replace m) (fun i x hx =>
    (Q.replace_cell m hx).trans (h i))
  exact congrArg (fun S => S.comp (T.comp Q.embed.adjoint)) e

set_option maxHeartbeats 600000 in
theorem lift_right (h : ∀ i, m.symbol (Q.ξ i) = (u i : ℂ)) (T : Q.space →L[ℂ] Q.space) :
    Q.lift (T * basisDiag Q.basis u) = Q.lift T * (Q.replace m).operator volume := by
  have e := Q.diag_intertwine (u:=u) (Q.replace m).conjugate (fun i x hx => by
    change (starRingEnd ℂ) ((Q.replace m).symbol x) = _
    rw [Q.replace_cell m hx,h,Complex.conj_ofReal])
  rw [← BoundedSymbol.adjoint_operator] at e
  have he := congrArg ContinuousLinearMap.adjoint e
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,
    (basisDiag_self _ _).adjoint_eq,ContinuousLinearMap.adjoint_adjoint] at he
  ext f : 1
  rw [Q.lift_apply, mul_apply_eq_comp,mul_apply_eq_comp,Q.lift_apply]
  exact congrArg (fun x => Q.embed (T x)) (DFunLike.congr_fun he f)

end Quadrature
end HighDimensionalNeumannPolya
