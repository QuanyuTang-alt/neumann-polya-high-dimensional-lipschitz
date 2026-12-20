module

public import HighDimensionalNeumannPolya.TailFilter
public import HighDimensionalNeumannPolya.TestTraceExpansion

/-! Identify the off-diagonal block of the filtered multiplier
with the variance tail, using cyclicity only for trace-class products. -/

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

def front := X.F hq * (sharpK X.d * positionProjection X.Ω.domain)

theorem front_hs : IsHilbertSchmidt (X.front hq) :=
  (sharpK_positionProjection_hs _ X.Ω.volume_lt_top).comp_left _

theorem front_mul : X.front hq * positionProjection X.Ω.domain = X.front hq := by
  rw [front,mul_assoc,mul_assoc,positionProjection_idempotent]

set_option maxHeartbeats 900000 in
theorem front_gram : X.front hq * (X.front hq).adjoint = X.F hq * sharpC X.Ω.domain := by
  have he : (sharpK X.d * positionProjection X.Ω.domain).adjoint =
      positionProjection X.Ω.domain * sharpK X.d := by
    rw [sharp_adjoint_mul,(sharpK_selfAdjoint _).adjoint_eq,
      (positionProjection_selfAdjoint _).adjoint_eq]
  have he' : sharpK X.d * positionProjection X.Ω.domain *
      (positionProjection X.Ω.domain * sharpK X.d) = sharpC X.Ω.domain := by
    rw [← mul_assoc,mul_assoc (sharpK _) (positionProjection _),
      positionProjection_idempotent,sharpC]
  rw [front,sharp_adjoint_mul,(X.F_self hq).adjoint_eq,he,mul_assoc,
    ← mul_assoc (sharpK _ * _) _ (X.F hq),he']
  change X.F hq * (sharpC X.Ω.domain * X.F hq) = _
  rw [← X.F_comm,← mul_assoc,X.F_mul]

def J := (X.front hq).adjoint * (sharpK X.d * positionComplement X.Ω.domain)

theorem J_hs : IsHilbertSchmidt (X.J hq) := (X.front_hs hq).adjoint.comp_right _

theorem J_adj : (X.J hq).adjoint =
    positionComplement X.Ω.domain * sharpK X.d * X.front hq := by
  rw [J,sharp_adjoint_mul,ContinuousLinearMap.adjoint_adjoint,sharp_adjoint_mul,
    (sharpK_selfAdjoint _).adjoint_eq,(positionComplement_selfAdjoint _).adjoint_eq]

set_option maxHeartbeats 600000 in
theorem J_sq : hilbertSchmidtNorm (X.J hq) ^ 2 = X.tail q := by
  have h := operatorTrace_adjoint_comp_self (X.J_hs hq)
  rw [← ContinuousLinearMap.mul_def] at h
  let L := sharpK X.d * positionComplement X.Ω.domain
  let R := positionComplement X.Ω.domain * sharpK X.d
  have hLR : L * R = sharpX X.d - sharpC X.Ω.domain := by
    unfold L R
    rw [← mul_assoc,mul_assoc (sharpK _) (positionComplement _),
      positionComplement_idempotent,show positionComplement X.Ω.domain =
        1 - positionProjection X.Ω.domain from rfl,mul_sub,mul_one,sub_mul,← sharpX_eq_mul,sharpC]
  have hs : IsTraceClass (X.F hq * sharpC X.Ω.domain * L) :=
    ((sharpC_isTraceClass _ X.Ω.volume_lt_top).comp_left _).comp_right _
  have hc : operatorTrace (R * (X.F hq * sharpC X.Ω.domain * L)) =
      operatorTrace (X.F hq * sharpC X.Ω.domain * L * R) := operatorTrace_cyclic hs R
  rw [X.J_adj,J,mul_assoc,← mul_assoc (X.front hq) _ _,X.front_gram,hc,
    mul_assoc _ L R,hLR,mul_assoc] at h
  rw [hilbertSchmidtNorm_sq,X.tail_trace hq,h,Complex.ofReal_re]
  rfl

theorem tail_split : X.tail q = (operatorTrace
    (X.front hq * (sharpX X.d * positionComplement X.Ω.domain * sharpK X.d))).re := by
  rw [X.tail_trace hq]
  congr 2
  rw [front,sharpC,sharpX_eq_mul,show positionComplement X.Ω.domain =
    1 - positionProjection X.Ω.domain from rfl]
  simp only [mul_sub,sub_mul,mul_assoc,one_mul]

end NormalizedDomain
end HighDimensionalNeumannPolya
