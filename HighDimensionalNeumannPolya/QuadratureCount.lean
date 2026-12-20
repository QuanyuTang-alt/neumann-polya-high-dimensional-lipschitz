module

public import HighDimensionalNeumannPolya.QuadratureLift
public import HighDimensionalNeumannPolya.UpperCountControl

/-! Extending by zero leaves the count at a positive threshold
unchanged, including when the finite space is trivial. -/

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

theorem lift_count (T : Q.space →L[ℂ] Q.space) {l : ℝ} (hl : 0 ≤ l) :
    upperCount (Q.lift T) l = upperCount T l := by
  unfold upperCount
  apply congrArg (fun z : ℕ∞ => (z.toNat : ℝ))
  apply le_antisymm
  · apply index_pullback_shift _ _ Q.embed.adjoint
    · intro x
      rw [Q.lift_apply,ContinuousLinearMap.adjoint_inner_left]
    intro x
    have h : ‖Q.embed.adjoint‖ ≤ 1 := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact Q.embedding.norm_toContinuousLinearMap_le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      ((Q.embed.adjoint.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) h)) 2) hl
  apply index_pullback_shift _ _ Q.embed
  · intro x
    rw [Q.lift_embed]
    exact (Q.embedding.inner_map_map x _).symm
  intro x
  rw [show ‖Q.embed x‖ = ‖x‖ from Q.embedding.norm_map x]

theorem lift_trace (T : Q.space →L[ℂ] Q.space) : IsTraceClass (Q.lift T) :=
  ((isTraceClass_of_finiteDimensional_domain T).comp_right Q.embed.adjoint).comp_left Q.embed

end Quadrature
end HighDimensionalNeumannPolya
