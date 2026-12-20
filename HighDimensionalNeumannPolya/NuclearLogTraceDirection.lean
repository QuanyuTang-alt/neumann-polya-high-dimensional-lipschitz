module

public import HighDimensionalNeumannPolya.NuclearLogScalingDerivative
public import HighDimensionalNeumannPolya.ComplexTraceDifferentiation

/-!
The derivative of the principal trace logarithm in an arbitrary nuclear
direction. Cyclicity reduces the derivative of its resolvent integral
to an endpoint, without requiring the perturbation to commute with the
base operator. This is the derivative needed for the cutoff segments.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya.TraceOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem trace_logOneSubIntegrandDerivative (A B : TraceOperator H H) (s : ℝ) :
    trace ((logOneSubIntegrandDerivative A s) B) =
      operatorTrace (relativeResolvent ((s : ℂ) • A.operator) * B.operator) +
        (s : ℂ) * operatorTrace (relativeResolvent ((s : ℂ) • A.operator) *
          A.operator * relativeResolvent ((s : ℂ) • A.operator) * B.operator) := by
  let R := relativeResolvent ((s : ℂ) • A.operator)
  have hC : IsTraceClass (R * B.operator * R * A.operator) :=
    ((B.traceClass.comp_left R).comp_right R).comp_right A.operator
  have hc₁ := operatorTrace_cyclic ((B.traceClass.comp_right R).comp_right A.operator) R
  change operatorTrace (R * (B.operator * R * A.operator)) =
    operatorTrace (B.operator * R * A.operator * R) at hc₁
  have hc₂ := operatorTrace_cyclic B.traceClass (R * A.operator * R)
  change operatorTrace (R * A.operator * R * B.operator) =
    operatorTrace (B.operator * (R * A.operator * R)) at hc₂
  have hc : operatorTrace (R * B.operator * R * A.operator) =
      operatorTrace (R * A.operator * R * B.operator) := by
    simpa only [mul_assoc] using hc₁.trans hc₂.symm
  rw [logOneSubIntegrandDerivative_apply, map_add]
  change operatorTrace (R * B.operator) +
    operatorTrace (R * ((s : ℂ) • B.operator) * R * A.operator) = _
  rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc, operatorTrace_smul hC, hc]

theorem hasDerivAt_logTraceEndpoint (A B : TraceOperator H H) (s : ℝ)
    (hA : IsUnit (1 - (s : ℂ) • A.operator)) :
    HasDerivAt (fun t : ℝ => (t : ℂ) * operatorTrace
      (relativeResolvent ((t : ℂ) • A.operator) * B.operator))
      (trace ((logOneSubIntegrandDerivative A s) B)) s := by
  have hi := ((fixedCompLeft B).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_relativeResolvent_real A.operator s hA)
  have ht := hasDerivAt_trace hi
  change HasDerivAt (fun t : ℝ => operatorTrace
    (relativeResolvent ((t : ℂ) • A.operator) * B.operator))
    (operatorTrace (relativeResolvent ((s : ℂ) • A.operator) * A.operator *
      relativeResolvent ((s : ℂ) • A.operator) * B.operator)) s at ht
  have hh := (Complex.ofRealCLM.hasDerivAt (x := s)).mul ht
  rw [trace_logOneSubIntegrandDerivative]
  convert hh using 1
  · funext t
    rfl
  · simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul]

theorem trace_integral_logOneSubIntegrandDerivative (A B : TraceOperator H H)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) • A.operator)) :
    trace ((∫ s : ℝ in 0..1, logOneSubIntegrandDerivative A s) B) =
      operatorTrace (relativeResolvent A.operator * B.operator) := by
  let ev : (TraceOperator H H →L[ℂ] TraceOperator H H) →L[ℂ] ℂ :=
    trace.comp (ContinuousLinearMap.apply ℂ (TraceOperator H H) B)
  have hint := logOneSubIntegrandDerivative_intervalIntegrable A hA
  have he := ev.intervalIntegral_comp_comm hint
  change (∫ s : ℝ in 0..1, trace ((logOneSubIntegrandDerivative A s) B)) =
    trace ((∫ s : ℝ in 0..1, logOneSubIntegrandDerivative A s) B) at he
  rw [← he]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hasDerivAt_logTraceEndpoint A B s
      (hA s ((uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)) ▸ hs)))
    (show IntervalIntegrable (fun s => trace ((logOneSubIntegrandDerivative A s) B))
      volume 0 1 from ⟨ev.integrable_comp hint.1, ev.integrable_comp hint.2⟩)
  simpa only [Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul,
    one_mul, zero_mul, sub_zero] using h

theorem trace_logOneSub_directional_derivative (A B : TraceOperator H H)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) • A.operator)) :
    trace ((fderiv ℂ logOneSub A) B) =
      -operatorTrace (relativeResolvent A.operator * B.operator) := by
  rw [(hasFDerivAt_logOneSub A hA).fderiv, neg_apply, map_neg,
    trace_integral_logOneSubIntegrandDerivative A B hA]

theorem hasDerivAt_trace_logOneSub_affine (A B : TraceOperator H H) (z : ℂ)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) • (A + z • B).operator)) :
    HasDerivAt (fun w : ℂ => operatorTrace (logOneSub (A + w • B)).operator)
      (-operatorTrace (relativeResolvent (A + z • B).operator * B.operator)) z := by
  have hid := ((hasDerivAt_id z).smul_const B).const_add A
  simp only [one_smul, Function.id_def] at hid
  have hh := (differentiableAt_logOneSub (A + z • B) hA).hasFDerivAt.comp_hasDerivAt z hid
  have ht := (trace (H := H)).hasFDerivAt.comp_hasDerivAt z hh
  rwa [trace_logOneSub_directional_derivative (A + z • B) B hA] at ht

end HighDimensionalNeumannPolya.TraceOperator
