module

public import HighDimensionalNeumannPolya.QuadratureIntegral
public import HighDimensionalNeumannPolya.GridEntry

/-! Isometric realization by normalized characteristic functions. -/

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

def weight (i : Q.ι) := Real.sqrt (volume.real (Q.cell i))

theorem weight_pos (i : Q.ι) : 0 < Q.weight i :=
  Real.sqrt_pos.mpr (ENNReal.toReal_pos (Q.positive i).ne' (Q.cell_lt_top i).ne)

theorem weight_sq (i : Q.ι) : Q.weight i ^ 2 = volume.real (Q.cell i) :=
  Real.sq_sqrt measureReal_nonneg

def vector (i : Q.ι) : FreeL2 d :=
  (Q.weight i : ℂ)⁻¹ • indicatorConstLp 2 (Q.measurable i) (Q.cell_lt_top i).ne (1 : ℂ)

theorem vector_inner (i : Q.ι) (f : FreeL2 d) :
    ⟪Q.vector i, f⟫_ℂ = (Q.weight i : ℂ)⁻¹ * ∫ x in Q.cell i, f x := by
  rw [vector,inner_smul_left,map_inv₀,Complex.conj_ofReal,L2.inner_indicatorConstLp_one]

theorem vector_coe (i : Q.ι) :
    ⇑(Q.vector i) =ᵐ[volume] (Q.cell i).indicator (fun _ => (Q.weight i : ℂ)⁻¹) := by
  refine (Lp.coeFn_smul _ _).trans ?_
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := Q.measurable i)
    (hμs := (Q.cell_lt_top i).ne) (c := (1:ℂ))] with x hx
  simp only [Pi.smul_apply,hx,smul_eq_mul]
  by_cases h : x ∈ Q.cell i <;> simp [h]

theorem vector_orthonormal : Orthonormal ℂ Q.vector := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [vector,vector,inner_smul_left,inner_smul_right,map_inv₀,Complex.conj_ofReal,
    L2.inner_indicatorConstLp_one_indicatorConstLp_one _ _ (Q.cell_lt_top i).ne (Q.cell_lt_top j).ne]
  by_cases h : i = j
  · subst j
    have hw : (Q.weight i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Q.weight_pos i).ne'
    rw [ite_eq_left rfl,inter_self,← Q.weight_sq]
    change _ * (_ * (↑(Q.weight i ^ 2) : ℂ)) = _
    rw [Complex.ofReal_pow]
    field_simp
  rw [ite_eq_right h,Set.disjoint_iff_inter_eq_empty.mp (Q.disjoint _ _ h)]
  simp

abbrev space := EuclideanSpace ℂ Q.ι

def basis : OrthonormalBasis Q.ι ℂ Q.space :=
  EuclideanSpace.basisFun Q.ι ℂ

def embedding : Q.space →ₗᵢ[ℂ] FreeL2 d := by
  let F := Q.basis.toBasis.constr ℂ Q.vector
  refine F.isometryOfOrthonormal (v := Q.basis.toBasis) Q.basis.orthonormal ?_
  rw [show F ∘ Q.basis.toBasis = Q.vector from
    funext fun i => Q.basis.toBasis.constr_basis ℂ Q.vector i]
  exact Q.vector_orthonormal

abbrev embed := Q.embedding.toContinuousLinearMap

theorem embed_basis (i : Q.ι) : Q.embed (Q.basis i) = Q.vector i :=
  Q.basis.toBasis.constr_basis ℂ Q.vector i

end Quadrature
end HighDimensionalNeumannPolya
