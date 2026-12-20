module

public import HighDimensionalNeumannPolya.NuclearLogScalingDerivative
public import HighDimensionalNeumannPolya.OriginalSignedTraceLog

/-!
The spectral parameter derivative of the actual quantum logarithm.
The nuclear scaling derivative gives the resolvent, and its trace is
Lambda^{-1} times the relative-resolvent trace with the constant removed.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya.TraceOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem hasDerivAt_logOneSub_smul (A : TraceOperator H H) {z : ℂ} (hz : z ≠ 0)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) • (z • A.operator))) :
    HasDerivAt (fun w : ℂ => logOneSub (w • A))
      (-fixedCompLeft A (relativeResolvent (z • A.operator))) z := by
  let D := fderiv ℂ logOneSub (z • A)
  have hself := logOneSub_directional_derivative_self (z • A) hA
  have hdir : D A = -fixedCompLeft A (relativeResolvent (z • A.operator)) := by
    calc
      D A = z⁻¹ • (z • D A) := (inv_smul_smul₀ hz _).symm
      _ = z⁻¹ • D (z • A) := by rw [map_smul]
      _ = z⁻¹ • (-fixedCompLeft (z • A) (relativeResolvent (z • A.operator))) :=
        congrArg (fun B => z⁻¹ • B) hself
      _ = _ := by
        apply ext
        change z⁻¹ • (-(relativeResolvent (z • A.operator) * (z • A.operator))) =
          -(relativeResolvent (z • A.operator) * A.operator)
        rw [mul_smul_comm, smul_neg, smul_smul, inv_mul_cancel₀ hz, one_smul]
  have hid : HasDerivAt (fun w : ℂ => w • A) A z := by
    convert (hasDerivAt_id z).smul_const A using 1
    · rfl
    · rw [one_smul]
  have hh := (differentiableAt_logOneSub (z • A) hA).hasFDerivAt.comp_hasDerivAt z hid
  rw [hdir] at hh
  exact hh

theorem hasDerivAt_logOneSub_inverse_smul (A : TraceOperator H H) {Λ : ℝ}
    (hΛ : 0 < Λ)
    (hA : ∀ r : ℝ, 0 < r → IsUnit (1 - (r⁻¹ : ℂ) • A.operator)) :
    HasDerivAt (fun z : ℂ => logOneSub (z⁻¹ • A))
      ((Λ⁻¹ : ℂ) ^ 2 • fixedCompLeft A
        (relativeResolvent ((Λ⁻¹ : ℂ) • A.operator))) (Λ : ℂ) := by
  have hz : (Λ : ℂ) ≠ 0 := by exact_mod_cast hΛ.ne'
  have hh := hasDerivAt_logOneSub_smul A (inv_ne_zero hz)
    (fun _ hs => scaled_resolvent_segment_isUnit A.operator hA hΛ hs.1)
  have hid : HasDerivAt (fun z : ℂ => z) 1 (Λ : ℂ) := hasDerivAt_id _
  have hc := hh.scomp (Λ : ℂ) (hid.inv hz)
  simpa only [div_eq_mul_inv, neg_mul, one_mul, neg_smul, smul_neg, neg_neg,
    inv_pow, Function.comp_def] using hc

theorem hasDerivAt_quantumSpectralTraceLog (A : TraceOperator H H) {Λ : ℝ}
    (hΛ : 0 < Λ)
    (hA : ∀ r : ℝ, 0 < r → IsUnit (1 - (r⁻¹ : ℂ) • A.operator)) :
    HasDerivAt (fun z : ℂ => operatorTrace (logOneSub (z⁻¹ • A)).operator)
      ((Λ⁻¹ : ℂ) * operatorTrace
        (relativeResolvent ((Λ⁻¹ : ℂ) • A.operator) - 1)) (Λ : ℂ) := by
  let R := relativeResolvent ((Λ⁻¹ : ℂ) • A.operator)
  have htc : IsTraceClass (R * A.operator) := A.traceClass.comp_left R
  have hR : (Λ⁻¹ : ℂ) • (R * A.operator) = R - 1 := by
    rw [← mul_smul_comm]
    exact relativeResolvent_mul _ (hA Λ hΛ)
  have ht := operatorTrace_smul htc (Λ⁻¹ : ℂ)
  rw [hR] at ht
  have hh := (trace (H := H)).hasFDerivAt.comp_hasDerivAt (Λ : ℂ)
    (hasDerivAt_logOneSub_inverse_smul A hΛ hA)
  have he : trace ((Λ⁻¹ : ℂ) ^ 2 • fixedCompLeft A R) =
      (Λ⁻¹ : ℂ) * operatorTrace (R - 1) := by
    rw [map_smul]
    change (Λ⁻¹ : ℂ) ^ 2 * operatorTrace (R * A.operator) =
      (Λ⁻¹ : ℂ) * operatorTrace (R - 1)
    rw [ht]
    ring
  rw [he] at hh
  exact hh

theorem hasDerivAt_trace_spectralLog (A : TraceOperator H H) {Λ : ℝ}
    (hΛ : 0 < Λ)
    (hA : ∀ r : ℝ, 0 < r → IsUnit (1 - (r⁻¹ : ℂ) • A.operator)) :
    HasDerivAt (fun L : ℝ => operatorTrace (spectralLog A L).operator)
      ((Λ⁻¹ : ℂ) * operatorTrace
        (relativeResolvent ((Λ⁻¹ : ℂ) • A.operator) - 1)) Λ :=
  (hasDerivAt_quantumSpectralTraceLog A hΛ hA).comp_ofReal

end HighDimensionalNeumannPolya.TraceOperator
