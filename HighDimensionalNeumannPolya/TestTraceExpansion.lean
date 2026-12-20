module

public import HighDimensionalNeumannPolya.SmoothTestFunctionalCalculus

/-!
The compressed relative trace expansion for the actual smooth test,
with its actual derivative in the linear term. The error terms are
genuine nuclear integrals of the two Duhamel factors.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

omit [SeparableSpace H] in
theorem norm_operatorTrace_le_traceNorm {A : H →L[ℂ] H} (hA : IsTraceClass A) :
    ‖operatorTrace A‖ ≤ traceNorm A := by
  have h := ENNReal.toReal_mono hA.nuclearNorm_lt_top.ne
    (ofReal_norm_operatorTrace_le_nuclearNorm A)
  simpa only [traceNorm, ENNReal.toReal_ofReal (norm_nonneg _)] using h

variable {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
  (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0)

include hf hcomp hf₀ hf'

theorem smoothTest_remainder_isTraceClass {A E : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hSAE : IsSelfAdjoint E) (hE : IsHilbertSchmidt E) :
    IsTraceClass (cfc (fun z : ℂ => f z.re) (A + E) - cfc (fun z : ℂ => f z.re) A -
      operatorFourierLinear (smoothTestFourierWeight hf hcomp) A E) := by
  rw [← operatorFourierTest_eq_smooth hf hcomp hf₀ hf' (hA.add hSAE),
    ← operatorFourierTest_eq_smooth hf hcomp hf₀ hf' hA]
  exact operatorFourierTest_remainder_isTraceClass
    (smoothTestFourierWeight_integrable hf hcomp) hA hSAE hE

theorem smoothTest_remainder_traceNorm_le {A E : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hSAE : IsSelfAdjoint E) (hE : IsHilbertSchmidt E) :
    traceNorm (cfc (fun z : ℂ => f z.re) (A + E) - cfc (fun z : ℂ => f z.re) A -
      operatorFourierLinear (smoothTestFourierWeight hf hcomp) A E) ≤
      (2 * Real.pi)⁻¹ * (∫ u : ℝ, ‖angularFourierTransform (deriv (deriv f)) u‖) *
        (hilbertSchmidtSq E).toReal / 2 := by
  rw [← operatorFourierTest_eq_smooth hf hcomp hf₀ hf' (hA.add hSAE),
    ← operatorFourierTest_eq_smooth hf hcomp hf₀ hf' hA,
    ← smoothTestFourierWeight_norm_integral hf hcomp]
  exact operatorFourierTest_remainder_traceNorm_le
    (smoothTestFourierWeight_integrable hf hcomp) hA hSAE hE

theorem smoothTest_compressed_difference_isTraceClass {A E J : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hSAE : IsSelfAdjoint E) (hJ : IsSelfAdjoint J)
    (hAJ : IsHilbertSchmidt (A * J)) (hE : IsHilbertSchmidt E) :
    IsTraceClass (J *
      (cfc (fun z : ℂ => f z.re) (A + E) - cfc (fun z : ℂ => f z.re) A) * J) := by
  rw [← cfc_scalarFourierTest_smooth hf hcomp hf₀ hf' (hA.add hSAE),
    ← cfc_scalarFourierTest_smooth hf hcomp hf₀ hf' hA]
  exact cfcFourierTest_compressed_isTraceClass
    (smoothTestFourierWeight_integrable hf hcomp)
    (smoothTestFourierWeight_continuous hf hcomp) hA hSAE hJ hAJ hE

theorem operatorTrace_smoothTest_compressed {A E J : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hSAE : IsSelfAdjoint E) (hJ : IsSelfAdjoint J)
    (hJJ : J * J = J) (hAJ : IsHilbertSchmidt (A * J)) (hE : IsHilbertSchmidt E)
    (hC : IsHilbertSchmidt (A * J - J * A)) :
    operatorTrace (J *
      (cfc (fun z : ℂ => f z.re) (A + E) - cfc (fun z : ℂ => f z.re) A) * J) =
      operatorTrace (J * cfc (fun z : ℂ => deriv f z.re) A * E * J) +
        operatorTrace (weightedWaveCorrection (smoothTestFourierWeight hf hcomp)
          A E J hC hE).operator +
        operatorTrace (J *
          (weightedWaveRemainder (smoothTestFourierWeight hf hcomp) A E hE).operator * J) := by
  rw [← cfc_scalarFourierTest_smooth hf hcomp hf₀ hf' (hA.add hSAE),
    ← cfc_scalarFourierTest_smooth hf hcomp hf₀ hf' hA,
    ← cfc_scalarFourierFirst_smooth hf hcomp hf' hA]
  exact operatorTrace_cfcFourierTest_compressed
    (smoothTestFourierWeight_integrable hf hcomp)
    (smoothTestFourierWeight_continuous hf hcomp) hA hSAE hJ hJJ hAJ hE hC

omit hf₀ hf' in
theorem smoothTest_commutator_trace_bound {A E J : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hC : IsHilbertSchmidt (A * J - J * A))
    (hE : IsHilbertSchmidt E) :
    ‖operatorTrace (weightedWaveCorrection (smoothTestFourierWeight hf hcomp)
      A E J hC hE).operator‖ ≤
      (2 * Real.pi)⁻¹ * (∫ u : ℝ, ‖angularFourierTransform (deriv (deriv f)) u‖) *
        hilbertSchmidtNorm (A * J - J * A) * hilbertSchmidtNorm E / 2 := by
  rw [← smoothTestFourierWeight_norm_integral hf hcomp]
  exact (norm_operatorTrace_le_traceNorm
    (weightedWaveCorrection (smoothTestFourierWeight hf hcomp) A E J hC hE).traceClass).trans
      (weightedWaveCorrection_norm_le (smoothTestFourierWeight_integrable hf hcomp) hA hC hE)

end HighDimensionalNeumannPolya
