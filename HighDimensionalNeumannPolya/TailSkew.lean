module

public import HighDimensionalNeumannPolya.TailGram
public import HighDimensionalNeumannPolya.InsideProductRegularization

/-! A skew-adjoint residual pairs only with the off-diagonal block
after taking real parts. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {q : ℝ} {Ω : Opens (Point d)}

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H] {A B : H →L[ℂ] H}

theorem realTrace_skew_zero (ha : IsHilbertSchmidt A) (hb : IsHilbertSchmidt B)
    (h : IsSelfAdjoint A) (g : B.adjoint = -B) :
    (operatorTrace (A*B)).re = 0 := by
  have he := operatorTrace_adjoint (hilbertSchmidt_mul_isTraceClass ha hb)
  rw [sharp_adjoint_mul,h.adjoint_eq,g,neg_mul,
    operatorTrace_neg_of_isTraceClass (hilbertSchmidt_mul_isTraceClass hb ha),
    operatorTrace_hilbertSchmidt_mul_cyclic hb ha] at he
  have hi := congrArg Complex.re he
  rw [Complex.neg_re,Complex.star_def,Complex.conj_re] at hi
  linarith

theorem realTrace_hs_le (ha : IsHilbertSchmidt A) (hb : IsHilbertSchmidt B) :
    (operatorTrace (A*B)).re ≤ hilbertSchmidtNorm A * hilbertSchmidtNorm B :=
  (Complex.re_le_norm _).trans
    ((norm_operatorTrace_le_traceNorm (hilbertSchmidt_mul_isTraceClass ha hb)).trans
      (traceNorm_hilbertSchmidt_mul_le ha hb))
end

namespace NormalizedDomain
variable (X : NormalizedDomain) {q : ℝ} (hq : 0 < q)

set_option maxHeartbeats 800000 in
theorem front_inside : IsSelfAdjoint
    (positionProjection X.Ω.domain * sharpK X.d * X.front hq) := by
  let A := sharpK X.d * positionProjection X.Ω.domain
  have he : positionProjection X.Ω.domain * sharpK X.d = A.adjoint := by
    unfold A
    rw [sharp_adjoint_mul,(positionProjection_selfAdjoint _).adjoint_eq,
      (sharpK_selfAdjoint _).adjoint_eq]
  rw [he]
  change IsSelfAdjoint (A.adjoint * (X.F hq * A))
  rw [← mul_assoc]
  show (A.adjoint * X.F hq * A).adjoint = _
  rw [sharp_adjoint_mul,sharp_adjoint_mul A.adjoint (X.F hq),ContinuousLinearMap.adjoint_adjoint,
    (X.F_self hq).adjoint_eq,mul_assoc]

set_option maxHeartbeats 800000 in
theorem skew_le {R : FreeL2 X.d →L[ℂ] FreeL2 X.d} (hr : IsHilbertSchmidt R)
    (hg : R.adjoint = -R) :
    (operatorTrace (X.front hq * (R * sharpK X.d))).re ≤
      hilbertSchmidtNorm (X.J hq) * hilbertSchmidtNorm R := by
  have ht := operatorTrace_cyclic (hilbertSchmidt_mul_isTraceClass (X.front_hs hq) hr)
    (sharpK X.d)
  rw [← ContinuousLinearMap.mul_def,← ContinuousLinearMap.mul_def,← mul_assoc] at ht
  have he : sharpK X.d * X.front hq = (X.J hq).adjoint +
      positionProjection X.Ω.domain * sharpK X.d * X.front hq := by
    rw [X.J_adj,← add_mul,← add_mul,show positionComplement X.Ω.domain =
      1 - positionProjection X.Ω.domain from rfl,sub_add_cancel,one_mul]
  have hi : IsHilbertSchmidt (positionProjection X.Ω.domain * sharpK X.d * X.front hq) :=
    (X.front_hs hq).comp_left _
  rw [← mul_assoc,← ht,he,add_mul,operatorTrace_add
    (hilbertSchmidt_mul_isTraceClass (X.J_hs hq).adjoint hr)
    (hilbertSchmidt_mul_isTraceClass hi hr),Complex.add_re,
    realTrace_skew_zero hi hr (X.front_inside hq) hg,add_zero,
    ← hilbertSchmidtNorm_adjoint (X.J hq)]
  exact realTrace_hs_le (X.J_hs hq).adjoint hr

end NormalizedDomain
end HighDimensionalNeumannPolya
