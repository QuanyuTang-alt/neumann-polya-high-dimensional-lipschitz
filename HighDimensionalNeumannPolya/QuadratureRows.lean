module

public import HighDimensionalNeumannPolya.QuadratureLift

/-! Rows of the extended matrix. The cell measure factors cancel
exactly, including in the variable of integration. -/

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

def row (T : Q.space →L[ℂ] Q.space) (i : Q.ι) : FreeL2 d :=
  (Q.weight i : ℂ)⁻¹ • Q.embed (T.adjoint (Q.basis i))

theorem lift_ae (T : Q.space →L[ℂ] Q.space) (f : FreeL2 d) :
    ∀ᵐ x ∂volume, (∀ i, x ∈ Q.cell i → Q.lift T f x = ⟪Q.row T i,f⟫_ℂ) ∧
      (x ∉ A → Q.lift T f x = 0) := by
  filter_upwards [Q.embed_ae (T (Q.embed.adjoint f))] with x hx
  refine ⟨fun i hi => ?_,hx.2⟩
  rw [Q.lift_apply,hx.1 i hi,row,inner_smul_left,map_inv₀,Complex.conj_ofReal,
    ← ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_left,mul_comm]

def Samples (T : Q.space →L[ℂ] Q.space) (K : Point d → Point d → ℂ) :=
  ∀ i j, gridEntry Q.basis T i j =
    (Q.weight i : ℂ) * K (Q.ξ i) (Q.ξ j) * (Q.weight j : ℂ)

theorem row_ae {T : Q.space →L[ℂ] Q.space} {K : Point d → Point d → ℂ}
    (ht : Q.Samples T K) (i : Q.ι) : ∀ᵐ y ∂volume,
      (∀ j, y ∈ Q.cell j → Q.row T i y = (starRingEnd ℂ) (K (Q.ξ i) (Q.ξ j))) ∧
      (y ∉ A → Q.row T i y = 0) := by
  unfold row
  filter_upwards [Q.embed_ae (T.adjoint (Q.basis i)),
    Lp.coeFn_smul (Q.weight i : ℂ)⁻¹ (Q.embed (T.adjoint (Q.basis i)))] with y hy hs
  rw [hs,Pi.smul_apply,smul_eq_mul]
  constructor
  · intro j hj
    rw [hy.1 j hj]
    change _ * (gridEntry Q.basis T.adjoint j i * _) = _
    rw [gridEntry_adjoint,ht]
    change _ * ((starRingEnd ℂ) _ * _) = _
    rw [map_mul,map_mul,Complex.conj_ofReal,Complex.conj_ofReal]
    have hw (k : Q.ι) : (Q.weight k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Q.weight_pos k).ne'
    field_simp [hw i, hw j]
  intro h
  rw [hy.2 h,mul_zero]

end Quadrature
end HighDimensionalNeumannPolya
