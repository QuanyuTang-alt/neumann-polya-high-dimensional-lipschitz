module

public import HighDimensionalNeumannPolya.NuclearLogDifferentiability
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.RealDeriv

/-!
Differentiating the logarithm in its own operator direction reduces
the nuclear integral to the endpoint resolvent by the fundamental
theorem of calculus.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

set_option maxHeartbeats 400000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem hasDerivAt_relativeResolvent_real (A : H →L[ℂ] H) (s : ℝ)
    (hA : IsUnit (1 - (s : ℂ) • A)) :
    HasDerivAt (fun t : ℝ => relativeResolvent ((t : ℂ) • A))
      (relativeResolvent ((s : ℂ) • A) * A * relativeResolvent ((s : ℂ) • A)) s := by
  have hc : HasDerivAt (fun t : ℝ => (t : ℂ) • A) A s := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] using
      (Complex.ofRealCLM.hasDerivAt (x := s)).smul_const A
  have hf : HasDerivAt (fun t : ℝ => 1 - (t : ℂ) • A) (-A) s := by
    convert (hasDerivAt_const s (1 : H →L[ℂ] H)).sub hc using 1
    simp only [zero_sub]
  rcases hA with ⟨u, hu⟩
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at hi
  have hh := hi.comp_hasDerivAt s hf
  have hInv : Ring.inverse (1 - (s : ℂ) • A) = (↑u⁻¹ : H →L[ℂ] H) := by
    rw [← hu, Ring.inverse_unit]
  simpa only [relativeResolvent, hInv, Function.comp_def,
    neg_apply, ContinuousLinearMap.mulLeftRight_apply, mul_neg, neg_mul, neg_neg] using hh

namespace TraceOperator

theorem logOneSubIntegrandDerivative_apply (A B : TraceOperator H H) (s : ℝ) :
    (logOneSubIntegrandDerivative A s) B =
      compLeft (relativeResolvent ((s : ℂ) • A.operator)) B +
        compLeft (relativeResolvent ((s : ℂ) • A.operator) *
          ((s : ℂ) • B.operator) * relativeResolvent ((s : ℂ) • A.operator)) A := rfl

theorem hasDerivAt_logSegmentEndpoint (A : TraceOperator H H) (s : ℝ)
    (hA : IsUnit (1 - (s : ℂ) • A.operator)) :
    HasDerivAt (fun t : ℝ => (t : ℂ) • logOneSubIntegrand A t)
      ((logOneSubIntegrandDerivative A s) A) s := by
  have hi := ((fixedCompLeft A).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_relativeResolvent_real A.operator s hA)
  have hh := (Complex.ofRealCLM.hasDerivAt (x := s)).smul hi
  convert hh using 1
  · funext t
    rfl
  · apply ext
    change relativeResolvent ((s : ℂ) • A.operator) * A.operator +
      (relativeResolvent ((s : ℂ) • A.operator) *
        ((s : ℂ) • A.operator) * relativeResolvent ((s : ℂ) • A.operator)) * A.operator =
      (s : ℂ) • ((relativeResolvent ((s : ℂ) • A.operator) * A.operator *
        relativeResolvent ((s : ℂ) • A.operator)) * A.operator) +
      (1 : ℂ) • (relativeResolvent ((s : ℂ) • A.operator) * A.operator)
    simp only [one_smul, mul_smul_comm, smul_mul_assoc, add_comm]

theorem logOneSubIntegrandDerivative_intervalIntegrable (A : TraceOperator H H)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) • A.operator)) :
    IntervalIntegrable (logOneSubIntegrandDerivative A) volume 0 1 := by
  have hR := continuousOn_resolvent_segment A.operator hA
  have hD : ContinuousOn (logSegmentResolventDerivative A) (Icc (0 : ℝ) 1) := by
    unfold logSegmentResolventDerivative
    fun_prop
  have hP : ContinuousOn (fun s : ℝ =>
      (logSegmentResolventDerivative A s).prod (ContinuousLinearMap.id ℂ _))
      (Icc (0 : ℝ) 1) :=
    (ContinuousLinearMap.prodₗᵢ ℂ).continuous.comp_continuousOn
      (hD.prodMk continuous_const.continuousOn)
  have hderiv :=
    ((compLeft_boundedBilinear (H := H) (K := H) (L := H)).toContinuousLinearMap.deriv₂).continuous
  have hs : ContinuousOn (logOneSubIntegrandDerivative A) (Icc (0 : ℝ) 1) :=
    (hderiv.comp_continuousOn (hR.prodMk continuous_const.continuousOn)).clm_comp hP
  exact hs.intervalIntegrable_of_Icc (by norm_num)

theorem integral_logOneSubIntegrandDerivative_self (A : TraceOperator H H)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) • A.operator)) :
    (∫ s : ℝ in 0..1, logOneSubIntegrandDerivative A s) A =
      fixedCompLeft A (relativeResolvent A.operator) := by
  let ev : (TraceOperator H H →L[ℂ] TraceOperator H H) →L[ℂ] TraceOperator H H :=
    ContinuousLinearMap.apply ℂ (TraceOperator H H) A
  have hint := logOneSubIntegrandDerivative_intervalIntegrable A hA
  have he := ev.intervalIntegral_comp_comm hint
  change (∫ s : ℝ in 0..1, (logOneSubIntegrandDerivative A s) A) =
    (∫ s : ℝ in 0..1, logOneSubIntegrandDerivative A s) A at he
  rw [← he]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hasDerivAt_logSegmentEndpoint A s
      (hA s ((uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)) ▸ hs)))
    (show IntervalIntegrable (fun s => (logOneSubIntegrandDerivative A s) A) volume 0 1
      from ⟨ev.integrable_comp hint.1, ev.integrable_comp hint.2⟩)
  simpa only [Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul,
    sub_zero, logOneSubIntegrand, one_smul] using h

theorem logOneSub_directional_derivative_self (A : TraceOperator H H)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) • A.operator)) :
    (fderiv ℂ logOneSub A) A = -fixedCompLeft A (relativeResolvent A.operator) := by
  rw [(hasFDerivAt_logOneSub A hA).fderiv, neg_apply,
    integral_logOneSubIntegrandDerivative_self A hA]

end TraceOperator

end HighDimensionalNeumannPolya
