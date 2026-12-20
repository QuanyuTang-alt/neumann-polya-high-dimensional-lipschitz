module

public import HighDimensionalNeumannPolya.FiniteNuclearTrace

/-!
Compression to the range of a finite commuting idempotent preserves
resolvents and the actual nuclear logarithm. Its logarithmic trace is
therefore the finite-dimensional matrix trace of the compressed family.
These identities apply without self-adjointness at nonreal parameters.
-/

@[expose] public noncomputable section

open Set MeasureTheory

namespace HighDimensionalNeumannPolya

section Ring

variable {R : Type*} [Ring R]

theorem ringInverse_commutes {T P : R} (hc : T * P = P * T) (hu : IsUnit T) :
    Ring.inverse T * P = P * Ring.inverse T := by
  apply (Ring.inverse_mul_eq_iff_eq_mul T P (P * Ring.inverse T) hu).mpr
  rw [← mul_assoc, hc, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]

end Ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem idempotent_apply_range (P : H →L[ℂ] H) (hP : P * P = P) (v : P.range) :
    P (v : H) = v := by
  obtain ⟨u, hu⟩ := v.property
  change P u = (v : H) at hu
  have he := congrArg (fun T : H →L[ℂ] H => T u) hP
  change P (P u) = P u at he
  rwa [hu] at he

omit [CompleteSpace H] in
theorem fixedProjectionCompression_one (P : H →L[ℂ] H) (hP : P * P = P) :
    fixedProjectionCompression P 1 = 1 := by
  ext v
  exact idempotent_apply_range P hP v

omit [CompleteSpace H] in
theorem fixedProjectionCompression_mul (P A B : H →L[ℂ] H)
    (hP : P * P = P) (hc : B * P = P * B) :
    fixedProjectionCompression P (A * B) =
      fixedProjectionCompression P A * fixedProjectionCompression P B := by
  ext v
  have hv := idempotent_apply_range P hP v
  have he := congrArg (fun T : H →L[ℂ] H => T (v : H)) hc
  change B (P (v : H)) = P (B (v : H)) at he
  rw [hv] at he
  change P (A (B (v : H))) = P (A (P (B (v : H))))
  rw [← he]

omit [CompleteSpace H] in
theorem fixedProjectionCompression_isUnit (P T : H →L[ℂ] H)
    (hP : P * P = P) (hc : T * P = P * T) (hu : IsUnit T) :
    IsUnit (fixedProjectionCompression P T) := by
  refine isUnit_iff_exists.mpr ⟨fixedProjectionCompression P (Ring.inverse T), ?_, ?_⟩
  · rw [← fixedProjectionCompression_mul P T (Ring.inverse T) hP (ringInverse_commutes hc hu),
      Ring.mul_inverse_cancel _ hu, fixedProjectionCompression_one P hP]
  · rw [← fixedProjectionCompression_mul P (Ring.inverse T) T hP hc,
      Ring.inverse_mul_cancel _ hu, fixedProjectionCompression_one P hP]

omit [CompleteSpace H] in
theorem fixedProjectionCompression_inverse (P T : H →L[ℂ] H)
    (hP : P * P = P) (hc : T * P = P * T) (hu : IsUnit T) :
    fixedProjectionCompression P (Ring.inverse T) =
      Ring.inverse (fixedProjectionCompression P T) := by
  apply Eq.symm
  apply (Ring.inverse_mul_eq_iff_eq_mul (fixedProjectionCompression P T) 1
    (fixedProjectionCompression P (Ring.inverse T))
    (fixedProjectionCompression_isUnit P T hP hc hu)).mpr
  rw [← fixedProjectionCompression_mul P T (Ring.inverse T) hP (ringInverse_commutes hc hu),
    Ring.mul_inverse_cancel _ hu, fixedProjectionCompression_one P hP]

omit [CompleteSpace H] in
theorem fixedProjectionCompression_one_sub_smul (P A : H →L[ℂ] H)
    (hP : P * P = P) (z : ℂ) :
    fixedProjectionCompression P (1 - z • A) =
      1 - z • fixedProjectionCompression P A := by
  change fixedProjectionCompressionLinear P (1 - z • A) =
    1 - z • fixedProjectionCompressionLinear P A
  rw [map_sub, map_smul]
  exact congrArg (fun T => T - z • fixedProjectionCompressionLinear P A)
    (fixedProjectionCompression_one P hP)

omit [CompleteSpace H] in
theorem fixedProjectionCompression_log_segment (P A : H →L[ℂ] H)
    (hP : P * P = P) (hc : A * P = P * A)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) • A)) :
    ∀ s ∈ Icc (0 : ℝ) 1,
      IsUnit (1 - (s : ℂ) • fixedProjectionCompression P A) := by
  intro s hs
  rw [← fixedProjectionCompression_one_sub_smul P A hP]
  apply fixedProjectionCompression_isUnit P _ hP _ (hA s hs)
  rw [sub_mul, one_mul, mul_sub, mul_one, smul_mul_assoc, hc, mul_smul_comm]

namespace TraceOperator

variable (P : H →L[ℂ] H) [FiniteDimensional ℂ P.range]

def compression : TraceOperator H H →L[ℂ] TraceOperator P.range P.range :=
  (compRight P.range.subtypeL).comp
    (compLeft (P.codRestrict P.range (fun v => ⟨v, rfl⟩)))

@[simp] theorem compression_operator (A : TraceOperator H H) :
    (compression P A).operator = fixedProjectionCompression P A.operator := rfl

theorem compression_logOneSubIntegrand (A : TraceOperator H H)
    (hP : P * P = P) (hc : A.operator * P = P * A.operator) (s : ℝ)
    (hu : IsUnit (1 - (s : ℂ) • A.operator)) :
    compression P (logOneSubIntegrand A s) = logOneSubIntegrand (compression P A) s := by
  have hcs : (1 - (s : ℂ) • A.operator) * P =
      P * (1 - (s : ℂ) • A.operator) := by
    rw [sub_mul, one_mul, mul_sub, mul_one, smul_mul_assoc, hc, mul_smul_comm]
  apply ext
  simp only [compression_operator, logOneSubIntegrand_operator]
  rw [fixedProjectionCompression_mul P _ A.operator hP hc, relativeResolvent,
    fixedProjectionCompression_inverse P _ hP hcs hu,
    fixedProjectionCompression_one_sub_smul P A.operator hP]
  rfl

theorem compression_logOneSub (A : TraceOperator H H)
    (hP : P * P = P) (hc : A.operator * P = P * A.operator)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) • A.operator)) :
    compression P (logOneSub A) = logOneSub (compression P A) := by
  simp only [logOneSub, map_neg]
  rw [← (compression P).intervalIntegral_comp_comm (logOneSubIntegrand_intervalIntegrable A hA)]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  exact compression_logOneSubIntegrand P A hP hc s
    (hA s ((uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)) ▸ hs))

theorem compression_spectralLog (A : TraceOperator H H)
    (hP : P * P = P) (hc : A.operator * P = P * A.operator) (Λ : ℝ)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) • ((Λ⁻¹ : ℂ) • A.operator))) :
    compression P (spectralLog A Λ) = spectralLog (compression P A) Λ := by
  have hcs : (((Λ⁻¹ : ℂ) • A).operator) * P =
      P * (((Λ⁻¹ : ℂ) • A).operator) := by
    rw [operator_smul, smul_mul_assoc, hc, mul_smul_comm]
  simpa only [spectralLog, map_smul] using compression_logOneSub P ((Λ⁻¹ : ℂ) • A) hP hcs hA

theorem trace_spectralLog_compression (A : TraceOperator H H)
    (hP : P * P = P) (hc : A.operator * P = P * A.operator) (Λ : ℝ)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) • ((Λ⁻¹ : ℂ) • A.operator))) :
    operatorTrace (spectralLog (compression P A) Λ).operator =
      operatorTrace (compLeft P (spectralLog A Λ)).operator := by
  rw [← compression_spectralLog P A hP hc Λ hA, compression_operator]
  exact (operatorTrace_projectionCorner P (spectralLog A Λ).operator).symm

end TraceOperator

end HighDimensionalNeumannPolya
