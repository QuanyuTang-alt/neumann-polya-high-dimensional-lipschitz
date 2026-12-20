module

public import HighDimensionalNeumannPolya.QuadratureBasis

/-! Extension of the finite matrices by zero on the orthogonal
complement of the step functions. -/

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

theorem adjoint_embed (x : Q.space) : Q.embed.adjoint (Q.embed x) = x :=
  DFunLike.congr_fun Q.embedding.adjoint_comp_self x

def lift : (Q.space →L[ℂ] Q.space) →ₗ[ℂ] (FreeL2 d →L[ℂ] FreeL2 d) where
  toFun T := Q.embed.comp (T.comp Q.embed.adjoint)
  map_add' S T := by ext x : 1; simp
  map_smul' a S := by ext x : 1; simp

theorem lift_apply (T : Q.space →L[ℂ] Q.space) (f : FreeL2 d) :
    Q.lift T f = Q.embed (T (Q.embed.adjoint f)) := rfl

theorem lift_embed (T : Q.space →L[ℂ] Q.space) (x : Q.space) :
    Q.lift T (Q.embed x) = Q.embed (T x) := by rw [lift_apply,adjoint_embed]

theorem lift_mul (S T : Q.space →L[ℂ] Q.space) :
    Q.lift (S*T) = Q.lift S * Q.lift T := by
  ext f : 1
  rw [mul_apply_eq_comp,Q.lift_apply T,lift_embed]
  rfl

theorem lift_norm (T : Q.space →L[ℂ] Q.space) : ‖Q.lift T‖ = ‖T‖ := by
  have he : ‖Q.embed‖ ≤ 1 := Q.embedding.norm_toContinuousLinearMap_le
  have hn (x : Q.space) : ‖Q.embed x‖ = ‖x‖ := Q.embedding.norm_map x
  refine le_antisymm ?_ (T.opNorm_le_bound (norm_nonneg _) fun x => ?_)
  · change ‖Q.embed.comp (T.comp Q.embed.adjoint)‖ ≤ _
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have ht := ContinuousLinearMap.opNorm_comp_le T Q.embed.adjoint
    rw [ContinuousLinearMap.adjoint.norm_map] at ht
    simpa only [one_mul,mul_one] using mul_le_mul he
      (ht.trans (mul_le_mul_of_nonneg_left he (norm_nonneg T))) (norm_nonneg _) zero_le_one
  have h := (Q.lift T).le_opNorm (Q.embed x)
  rwa [lift_embed,hn,hn] at h

theorem embed_ae (x : Q.space) : ∀ᵐ z ∂volume,
    (∀ i, z ∈ Q.cell i → Q.embed x z = ⟪Q.basis i, x⟫_ℂ * (Q.weight i : ℂ)⁻¹) ∧
    (z ∉ A → Q.embed x z = 0) := by
  classical
  let v := fun i => ⟪Q.basis i,x⟫_ℂ • Q.vector i
  have he : Q.embed x = ∑ i, v i := by
    have h := congrArg Q.embed (Q.basis.sum_repr x)
    simpa only [map_sum,map_smul,Q.embed_basis,OrthonormalBasis.repr_apply_apply] using h.symm
  have hv (i : Q.ι) : ⇑(v i) =ᵐ[volume]
      fun z => ⟪Q.basis i,x⟫_ℂ *
        (Q.cell i).indicator (fun _ => (Q.weight i : ℂ)⁻¹) z := by
    refine (Lp.coeFn_smul _ _).trans ?_
    filter_upwards [Q.vector_coe i] with z hz
    exact congrArg (⟪Q.basis i,x⟫_ℂ * ·) hz
  rw [he]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ v,ae_all_iff.mpr hv] with z hs hz
  rw [hs,Finset.sum_apply]
  constructor
  · intro i hi
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),hz i,indicator_of_mem hi]
    intro j _ h
    rw [hz j,indicator_of_notMem (Set.disjoint_left.mp (Q.disjoint _ _ h.symm) hi),mul_zero]
  intro h
  apply Finset.sum_eq_zero
  intro i _
  rw [hz i,indicator_of_notMem (show z ∉ Q.cell i from fun hi => h (Q.subset i hi)),mul_zero]

end Quadrature
end HighDimensionalNeumannPolya
