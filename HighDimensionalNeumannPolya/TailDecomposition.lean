module

public import HighDimensionalNeumannPolya.TailSkew

/-! A decomposition of the filtered trace. The three errors use the
small operator norm on the filtered range, the off-diagonal block, and
the spatial loss on the low-density region, respectively. -/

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
variable {U V S R : FreeL2 X.d →L[ℂ] FreeL2 X.d}

theorem front_trace_le {A : FreeL2 X.d →L[ℂ] FreeL2 X.d} (ha : IsTraceClass A) :
    (operatorTrace (X.front hq * A)).re ≤ Real.sqrt q * traceNorm A :=
  (Complex.re_le_norm _).trans ((norm_operatorTrace_le_traceNorm
    (ha.comp_left (X.front hq))).trans ((traceNorm_comp_left_le ha _).trans
    (mul_le_mul_of_nonneg_right (X.F_small hq) ENNReal.toReal_nonneg)))

theorem front_cover (hv : positionProjection X.Ω.domain * (1-U) = V * V) :
    X.front hq * (1-U) = X.front hq * (V*V) := by
  rw [← hv,← mul_assoc,X.front_mul]

set_option maxHeartbeats 700000 in
theorem front_expand (hv : positionProjection X.Ω.domain * (1-U) = V * V)
    (he : U * sharpX X.d - sharpX X.d * U = S + R) :
    X.front hq * (sharpX X.d * positionComplement X.Ω.domain * sharpK X.d) =
    X.front hq * (sharpX X.d * (U-positionProjection X.Ω.domain) * sharpK X.d +
      S * sharpK X.d) + X.front hq * (R * sharpK X.d) +
    X.front hq * V * (V * (sharpX X.d * sharpK X.d)) := by
  have h : sharpX X.d * positionComplement X.Ω.domain =
      sharpX X.d * (U-positionProjection X.Ω.domain) + (S+R) + (1-U)*sharpX X.d := by
    rw [← he,show positionComplement X.Ω.domain = 1 - positionProjection X.Ω.domain from rfl]
    simp only [mul_sub,sub_mul,one_mul,mul_one]
    abel
  rw [h]
  simp only [add_mul,mul_add]
  simp only [← mul_assoc,← add_assoc]
  rw [X.front_cover hq hv,← mul_assoc]

set_option maxHeartbeats 800000 in
theorem tail_decomposition (hv : positionProjection X.Ω.domain * (1-U) = V * V)
    (he : U * sharpX X.d - sharpX X.d * U = S + R)
    (hd : IsTraceClass (sharpX X.d * (U-positionProjection X.Ω.domain) * sharpK X.d))
    (hs : IsTraceClass (S * sharpK X.d)) (hr : IsHilbertSchmidt R)
    (hg : R.adjoint = -R) (ht : IsHilbertSchmidt (V * (sharpX X.d * sharpK X.d))) :
    X.tail q ≤ Real.sqrt q *
      (traceNorm (sharpX X.d * (U-positionProjection X.Ω.domain) * sharpK X.d) +
        traceNorm (S * sharpK X.d)) +
      hilbertSchmidtNorm (X.J hq) * hilbertSchmidtNorm R +
      hilbertSchmidtNorm (X.front hq * V) * hilbertSchmidtNorm (V * (sharpX X.d * sharpK X.d)) := by
  have h₁ := (hd.add hs).comp_left (X.front hq)
  have h₂ := hilbertSchmidt_mul_isTraceClass (X.front_hs hq) (hr.comp_right (sharpK X.d))
  have h₃ := hilbertSchmidt_mul_isTraceClass ((X.front_hs hq).comp_right V) ht
  simp only [← ContinuousLinearMap.mul_def] at h₁ h₂ h₃
  rw [X.tail_split hq,X.front_expand hq hv he,operatorTrace_add (h₁.add h₂) h₃,
    operatorTrace_add h₁ h₂,Complex.add_re,Complex.add_re]
  exact add_le_add (add_le_add ((X.front_trace_le hq (hd.add hs)).trans
    (mul_le_mul_of_nonneg_left (traceNorm_add_le hd hs) (Real.sqrt_nonneg _)))
    (X.skew_le hq hr hg)) (realTrace_hs_le ((X.front_hs hq).comp_right V) ht)

end NormalizedDomain
end HighDimensionalNeumannPolya
