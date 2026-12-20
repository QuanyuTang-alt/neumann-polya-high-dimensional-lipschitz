module

public import HighDimensionalNeumannPolya.TailProjection
public import HighDimensionalNeumannPolya.SharpIntegratedUpper
public import HighDimensionalNeumannPolya.HilbertSchmidtNorm

/-! The low spectral projection and its two basic bounds on the
actual continuum space. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
namespace NormalizedDomain
variable (X : NormalizedDomain) {q : ℝ} (hq : 0 < q)

def modes := sharpBasis X.Ω.domain X.Ω.volume_lt_top

def F := X.modes.low (sharpC_isTraceClass X.Ω.domain X.Ω.volume_lt_top) hq

theorem F_self : IsSelfAdjoint (X.F hq) := X.modes.low_self _ _

theorem F_mul : X.F hq * X.F hq = X.F hq := X.modes.low_mul _ _

theorem F_comm : X.F hq * sharpC X.Ω.domain = sharpC X.Ω.domain * X.F hq :=
  X.modes.low_comm _ _

theorem F_norm_le : ‖X.F hq‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  rw [one_mul]
  exact X.modes.low_norm_le _ _ u

set_option maxHeartbeats 900000 in
theorem F_small : ‖X.F hq * (sharpK X.d * positionProjection X.Ω.domain)‖ ≤ Real.sqrt q := by
  let A := positionProjection X.Ω.domain * sharpK X.d
  have hb : ‖A * X.F hq‖ ≤ Real.sqrt q := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg q)
    intro u
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hq.le]
    have he := X.modes.low_quad (sharpC_isTraceClass X.Ω.domain X.Ω.volume_lt_top) hq
      (sharpC_positive X.Ω.domain).isSelfAdjoint u
    change realDiagonal (X.F hq * sharpC X.Ω.domain * X.F hq) u ≤ _ at he
    have hid : X.F hq * sharpC X.Ω.domain * X.F hq =
        (A * X.F hq).adjoint * (A * X.F hq) := by
      rw [sharpC_gram,sharp_adjoint_mul A (X.F hq),(X.F_self hq).adjoint_eq]
      simp only [A,mul_assoc]
    rw [hid,realDiagonal,mul_apply_eq_comp,ContinuousLinearMap.adjoint_inner_right] at he
    exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ) _).trans_le he
  rw [← ContinuousLinearMap.adjoint.norm_map (A * X.F hq),sharp_adjoint_mul,
    (X.F_self hq).adjoint_eq,show A.adjoint = sharpK X.d * positionProjection X.Ω.domain by
      rw [show A = positionProjection X.Ω.domain * sharpK X.d from rfl,sharp_adjoint_mul,(sharpK_selfAdjoint _).adjoint_eq,
        (positionProjection_selfAdjoint _).adjoint_eq]] at hb
  exact hb

theorem tail_trace : X.tail q = (operatorTrace
    (X.F hq * (sharpC X.Ω.domain * (sharpX X.d - sharpC X.Ω.domain)))).re := by
  have hc := sharpC_isTraceClass X.Ω.domain X.Ω.volume_lt_top
  have hs : IsTraceClass (X.F hq * (sharpC X.Ω.domain * (sharpX X.d - sharpC X.Ω.domain))) :=
    (hc.comp_right _).comp_left _
  refine (X.modes.hasSum_varianceTail X.Ω.volume_lt_top q).unique
    ((hasSum_realDiagonal hs X.modes.b).congr_fun fun i => ?_)
  have hi : X.F hq (X.modes.b i) = if X.modes.val i ≤ q then X.modes.b i else 0 :=
    X.modes.low_basis _ _ i
  rw [realDiagonal,mul_apply_eq_comp,← symmetric_inner_eq (X.F_self hq).isSymmetric,hi]
  split
  · rfl
  rw [inner_zero_left,Complex.zero_re]

end NormalizedDomain
end HighDimensionalNeumannPolya
