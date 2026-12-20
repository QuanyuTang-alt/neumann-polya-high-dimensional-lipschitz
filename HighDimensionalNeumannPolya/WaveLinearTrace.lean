module

public import HighDimensionalNeumannPolya.WaveCompressedLinear

/-!
Cyclic trace reduction of the compressed first variation. All cyclic
permutations use genuine nuclear or two-Hilbert--Schmidt products.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

theorem operatorTrace_hilbertSchmidt_mul_cyclic {A B : H →L[ℂ] H}
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B) :
    operatorTrace (A * B) = operatorTrace (B * A) := by
  have h₁ := operatorTrace_hilbertSchmidt_adjoint_comp hA.adjoint hB
  have h₂ := operatorTrace_hilbertSchmidt_adjoint_comp hB.adjoint hA
  simp only [ContinuousLinearMap.adjoint_adjoint, ← ContinuousLinearMap.mul_def] at h₁ h₂
  rw [h₁, h₂]
  simpa only [ContinuousLinearMap.adjoint_adjoint] using
    hilbertSchmidtProductTrace_cyclic A.adjoint B

omit [SeparableSpace H] in
theorem operatorTrace_projection_sandwich {J X : H →L[ℂ] H}
    (hJ : J * J = J) (hX : IsTraceClass (J * X)) :
    operatorTrace (J * X * J) = operatorTrace (J * X) := by
  have ht := operatorTrace_cyclic hX J
  simp only [← ContinuousLinearMap.mul_def, ← mul_assoc, hJ] at ht
  exact ht.symm

omit [SeparableSpace H] in
theorem waveTaylorFirst_factor_right (A : H →L[ℂ] H) (u : ℝ) :
    waveTaylorFirst A u = (∫ t in (0 : ℝ)..1, operatorWave A (t * u)) * A := by
  have hc : Continuous (fun t : ℝ => operatorWave A (t * u)) :=
    (operatorWave_continuous A).comp (continuous_id.mul continuous_const)
  rw [operator_intervalIntegral_mul_right (hc.intervalIntegrable 0 1)]
  rfl

omit [SeparableSpace H] in
theorem waveTaylorFirst_factor_left (A : H →L[ℂ] H) (u : ℝ) :
    waveTaylorFirst A u = A * (∫ t in (0 : ℝ)..1, operatorWave A (t * u)) := by
  have hc : Continuous (fun t : ℝ => operatorWave A (t * u)) :=
    (operatorWave_continuous A).comp (continuous_id.mul continuous_const)
  rw [operator_intervalIntegral_mul_left (hc.intervalIntegrable 0 1), waveTaylorFirst]
  apply intervalIntegral.integral_congr
  intro t _
  exact operatorWave_mul_generator A _

omit [SeparableSpace H] in
theorem waveTaylorFirst_projection_right_isHilbertSchmidt {A J : H →L[ℂ] H}
    (hAJ : IsHilbertSchmidt (A * J)) (u : ℝ) :
    IsHilbertSchmidt (waveTaylorFirst A u * J) := by
  rw [waveTaylorFirst_factor_right, mul_assoc]
  exact hAJ.comp_left _

omit [SeparableSpace H] in
theorem waveTaylorFirst_projection_left_isHilbertSchmidt {A J : H →L[ℂ] H}
    (hJA : IsHilbertSchmidt (J * A)) (u : ℝ) :
    IsHilbertSchmidt (J * waveTaylorFirst A u) := by
  rw [waveTaylorFirst_factor_left, ← mul_assoc]
  exact hJA.comp_right _

theorem waveLinear_cyclic_operator_identity (A E J : H →L[ℂ] H)
    (hC : IsHilbertSchmidt (A * J - J * A)) (hE : IsHilbertSchmidt E)
    (u r : ℝ) :
    ((u : ℂ) * Complex.I) •
      ((r : ℂ) • (waveTaylorFirst A (r * u) * J *
          operatorWave A ((1 - r) * u) * E) +
        ((1 - r : ℝ) : ℂ) • (J * waveTaylorFirst A ((1 - r) * u) * E)) =
      ((u : ℂ) * Complex.I) •
        (J * waveTaylorFirst A u * E +
          (r : ℂ) • (waveCorrectionInner A E J hC hE u r).operator) := by
  have hr : (u : ℂ) * Complex.I * (r : ℂ) = ((r * u : ℝ) : ℂ) * Complex.I := by
    rw [Complex.ofReal_mul]; ring
  have hs : (u : ℂ) * Complex.I * ((1 - r : ℝ) : ℂ) =
      (((1 - r) * u : ℝ) : ℂ) * Complex.I := by rw [Complex.ofReal_mul]; ring
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, hr, hs,
    ← Algebra.smul_mul_assoc, ← Algebra.smul_mul_assoc, ← Algebra.smul_mul_assoc,
    waveTaylorFirst_identity,
    ← Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm, waveTaylorFirst_identity,
    ← Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm, waveTaylorFirst_identity,
    ← waveCorrectionInner_duhamel]
  have hw : operatorWave A u =
      operatorWave A (r * u) * operatorWave A ((1 - r) * u) := by
    rw [← operatorWave_add]
    congr 1
    ring
  rw [hw]
  noncomm_ring

theorem compressedWaveLinearInner_trace {A E J : H →L[ℂ] H}
    (hAJ : IsHilbertSchmidt (A * J)) (hJA : IsHilbertSchmidt (J * A))
    (hE : IsHilbertSchmidt E) (hC : IsHilbertSchmidt (A * J - J * A))
    (hJ : J * J = J) {u : ℝ} (hu : u ≠ 0) (r : ℝ) :
    TraceOperator.trace (compressedWaveLinearInner A E J hAJ hJA hE u r) =
      TraceOperator.trace (compressedWaveFirst A E J hJA hE u) +
        (r : ℂ) * TraceOperator.trace (waveCorrectionInner A E J hC hE u r) := by
  let B := waveTaylorFirst A (r * u)
  let C := waveTaylorFirst A ((1 - r) * u)
  let W := operatorWave A ((1 - r) * u)
  have hBJ : IsHilbertSchmidt (B * J) := waveTaylorFirst_projection_right_isHilbertSchmidt hAJ _
  have hJC : IsHilbertSchmidt (J * C) := waveTaylorFirst_projection_left_isHilbertSchmidt hJA _
  have hF : IsHilbertSchmidt (J * W * E) := hE.comp_left (J * W)
  have hT₁ : IsTraceClass (J * W * E * B * J) := by
    simpa only [mul_assoc] using hilbertSchmidt_mul_isTraceClass hF hBJ
  have hT₂ : IsTraceClass (J * C * E * J) :=
    (hilbertSchmidt_mul_isTraceClass hJC hE).comp_right J
  have hX₁ : IsTraceClass (B * J * W * E) :=
    hilbertSchmidt_mul_isTraceClass (hBJ.comp_right W) hE
  have hX₂ : IsTraceClass (J * C * E) := hilbertSchmidt_mul_isTraceClass hJC hE
  let X₁ : TraceOperator H H := ⟨B * J * W * E, hX₁⟩
  let X₂ : TraceOperator H H := ⟨J * C * E, hX₂⟩
  have ht₁ : operatorTrace (J * W * E * B * J) = operatorTrace X₁.operator := by
    have hc := operatorTrace_hilbertSchmidt_mul_cyclic hF hBJ
    have he : (B * J) * (J * W * E) = B * J * W * E := by
      simp only [mul_assoc]
      rw [← mul_assoc J J, hJ]
    rw [he] at hc
    simpa only [X₁, mul_assoc] using hc
  have ht₂ : operatorTrace (J * C * E * J) = operatorTrace X₂.operator := by
    simpa only [X₂, mul_assoc] using
      operatorTrace_projection_sandwich hJ
        (show IsTraceClass (J * (C * E)) from by simpa only [mul_assoc] using hX₂)
  have ht : TraceOperator.trace (compressedWaveLinearInner A E J hAJ hJA hE u r) =
      TraceOperator.trace ((r : ℂ) • X₁ + ((1 - r : ℝ) : ℂ) • X₂) := by
    rw [TraceOperator.trace_apply, compressedWaveLinearInner_operator]
    simp only [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← mul_assoc]
    rw [operatorTrace_add (hT₁.smul (r : ℂ)) (hT₂.smul ((1 - r : ℝ) : ℂ)),
      operatorTrace_smul hT₁, operatorTrace_smul hT₂, ht₁, ht₂,
      map_add, map_smul, map_smul]
    rfl
  let X₀ : TraceOperator H H :=
    ⟨J * waveTaylorFirst A u * E,
      hilbertSchmidt_mul_isTraceClass
        (waveTaylorFirst_projection_left_isHilbertSchmidt hJA u) hE⟩
  have ht₀ : TraceOperator.trace (compressedWaveFirst A E J hJA hE u) =
      TraceOperator.trace X₀ := by
    rw [TraceOperator.trace_apply, compressedWaveFirst_operator]
    simpa only [X₀, TraceOperator.trace_apply, mul_assoc] using
      operatorTrace_projection_sandwich hJ
        (show IsTraceClass (J * (waveTaylorFirst A u * E)) from by
          simpa only [X₀, mul_assoc] using X₀.traceClass)
  rw [ht, ht₀, ← smul_eq_mul, ← map_smul, ← map_add]
  apply (smul_right_injective _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hu) Complex.I_ne_zero))
  dsimp only
  rw [← map_smul, ← map_smul]
  congr 1
  apply TraceOperator.ext
  simpa only [TraceOperator.operator_smul, TraceOperator.operator_add, X₁, X₂, X₀, B, C, W] using
    waveLinear_cyclic_operator_identity A E J hC hE u r

omit [SeparableSpace H] in
theorem trace_intervalIntegral {T : ℝ → TraceOperator H H} {a b : ℝ}
    (hT : IntervalIntegrable T volume a b) :
    TraceOperator.trace (∫ r in a..b, T r) =
      ∫ r in a..b, TraceOperator.trace (T r) :=
  (TraceOperator.trace.intervalIntegral_comp_comm hT).symm

theorem compressedWaveLinear_trace {A E J : H →L[ℂ] H}
    (hAJ : IsHilbertSchmidt (A * J)) (hJA : IsHilbertSchmidt (J * A))
    (hE : IsHilbertSchmidt E) (hC : IsHilbertSchmidt (A * J - J * A))
    (hJ : J * J = J) {u : ℝ} (hu : u ≠ 0) :
    TraceOperator.trace (compressedWaveLinear A E J hAJ hJA hE u) =
      TraceOperator.trace (compressedWaveFirst A E J hJA hE u) +
        TraceOperator.trace (waveCorrectionNormalized A E J hC hE u) := by
  have hc : Continuous (fun r : ℝ => compressedWaveLinearInner A E J hAJ hJA hE u r) := by
    convert (compressedWaveLinearInner_continuous A E J hAJ hJA hE).comp
      (continuous_const.prodMk continuous_id :
        Continuous (fun r : ℝ => (u, r))) using 1
    rfl
  have hk : Continuous (fun r : ℝ => waveCorrectionInner A E J hC hE u r) := by
    convert (waveCorrectionInner_continuous A E J hC hE).comp
      (continuous_const.prodMk continuous_id :
        Continuous (fun r : ℝ => (u, r))) using 1
    rfl
  rw [compressedWaveLinear, trace_intervalIntegral (hc.intervalIntegrable 0 1)]
  simp_rw [compressedWaveLinearInner_trace hAJ hJA hE hC hJ hu]
  have hkt : Continuous (fun r : ℝ =>
      (r : ℂ) * TraceOperator.trace (waveCorrectionInner A E J hC hE u r)) :=
    Complex.continuous_ofReal.mul (TraceOperator.trace.continuous.comp hk)
  have hks : Continuous (fun r : ℝ =>
      (r : ℂ) • waveCorrectionInner A E J hC hE u r) := Complex.continuous_ofReal.smul hk
  rw [intervalIntegral.integral_add (f := fun _ : ℝ =>
    TraceOperator.trace (compressedWaveFirst A E J hJA hE u)) intervalIntegrable_const
    (hkt.intervalIntegrable 0 1),
    intervalIntegral.integral_const, waveCorrectionNormalized,
    trace_intervalIntegral (hks.intervalIntegrable 0 1)]
  simp only [sub_zero, one_smul, map_smul, smul_eq_mul]

def operatorFourierFirst (w : ℝ → ℂ) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  ∫ u, w u • waveTaylorFirst A u

omit [SeparableSpace H] in
theorem operatorFourierFirst_integrable {w : ℝ → ℂ} (hw : Integrable w)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    Integrable (fun u => w u • waveTaylorFirst A u) := by
  apply (hw.norm.mul_const ‖A‖).mono'
  · exact hw.aestronglyMeasurable.smul (waveTaylorFirst_continuous A).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun u => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (waveTaylorFirst_norm_le hA u) (norm_nonneg _)

def compressedFourierFirst (w : ℝ → ℂ) (A E J : H →L[ℂ] H)
    (hJA : IsHilbertSchmidt (J * A)) (hE : IsHilbertSchmidt E) : TraceOperator H H :=
  ∫ u, w u • compressedWaveFirst A E J hJA hE u

theorem compressedFourierFirst_integrable {w : ℝ → ℂ} (hw : Integrable w)
    {A E J : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hJA : IsHilbertSchmidt (J * A)) (hE : IsHilbertSchmidt E) :
    Integrable (fun u => w u • compressedWaveFirst A E J hJA hE u) := by
  apply (hw.norm.mul_const
    (‖J‖ * hilbertSchmidtNorm (J * A) * hilbertSchmidtNorm E)).mono'
  · exact hw.aestronglyMeasurable.smul
      (compressedWaveFirst_continuous A E J hJA hE).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun u => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (compressedWaveFirst_norm_le hA hJA hE u)
      (norm_nonneg _)

omit [SeparableSpace H] in
theorem operator_integral_sandwich {f : ℝ → H →L[ℂ] H}
    (hf : Integrable f) (L R : H →L[ℂ] H) :
    L * (∫ u, f u) * R = ∫ u, L * f u * R := by
  have hL : Integrable (fun u => L * f u) :=
    ((ContinuousLinearMap.mul ℂ (H →L[ℂ] H)) L).integrable_comp hf
  rw [show L * (∫ u, f u) = ∫ u, L * f u from
    (((ContinuousLinearMap.mul ℂ (H →L[ℂ] H)) L).integral_comp_comm hf).symm]
  simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] using
    (((ContinuousLinearMap.mul ℂ (H →L[ℂ] H)).flip R).integral_comp_comm hL).symm

theorem compressedFourierFirst_operator {w : ℝ → ℂ} (hw : Integrable w)
    {A E J : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hJA : IsHilbertSchmidt (J * A)) (hE : IsHilbertSchmidt E) :
    (compressedFourierFirst w A E J hJA hE).operator =
      J * operatorFourierFirst w A * E * J := by
  rw [compressedFourierFirst, TraceOperator.operator_integral
    (compressedFourierFirst_integrable hw hA hJA hE)]
  simp_rw [TraceOperator.operator_smul, compressedWaveFirst_operator]
  rw [operatorFourierFirst, mul_assoc _ E J,
    operator_integral_sandwich (operatorFourierFirst_integrable hw hA)]
  simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc]

theorem compressedFourierLinear_trace {w : ℝ → ℂ} (hw : Integrable w)
    {A E J : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hAJ : IsHilbertSchmidt (A * J)) (hJA : IsHilbertSchmidt (J * A))
    (hE : IsHilbertSchmidt E) (hC : IsHilbertSchmidt (A * J - J * A))
    (hJ : J * J = J) :
    TraceOperator.trace (compressedFourierLinear w A E J hAJ hJA hE) =
      TraceOperator.trace (compressedFourierFirst w A E J hJA hE) +
        TraceOperator.trace (weightedWaveCorrection w A E J hC hE) := by
  have hL := compressedFourierLinear_integrable hw hA hAJ hJA hE
  have hF := compressedFourierFirst_integrable hw hA hJA hE
  have hK := weightedWaveCorrection_integrable hw hA hC hE
  rw [compressedFourierLinear, ← TraceOperator.trace.integral_comp_comm hL,
    compressedFourierFirst, ← TraceOperator.trace.integral_comp_comm hF,
    weightedWaveCorrection, ← TraceOperator.trace.integral_comp_comm hK,
    ← integral_add (TraceOperator.trace.integrable_comp hF)
      (TraceOperator.trace.integrable_comp hK)]
  apply integral_congr_ae
  have hne : ∀ᵐ u : ℝ, u ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [hne] with u hu
  simp only [map_smul, smul_eq_mul]
  rw [compressedWaveLinear_trace hAJ hJA hE hC hJ hu, mul_add]

theorem operatorTrace_compressedFourierLinear {w : ℝ → ℂ} (hw : Integrable w)
    {A E J : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hJ : IsSelfAdjoint J)
    (hJJ : J * J = J) (hAJ : IsHilbertSchmidt (A * J))
    (hE : IsHilbertSchmidt E) (hC : IsHilbertSchmidt (A * J - J * A)) :
    operatorTrace (J * operatorFourierLinear w A E * J) =
      operatorTrace (J * operatorFourierFirst w A * E * J) +
        operatorTrace (weightedWaveCorrection w A E J hC hE).operator := by
  let hJA := hilbertSchmidt_mul_projection_left hA hJ hAJ
  rw [← compressedFourierLinear_operator hw hA hAJ hJA hE,
    ← compressedFourierFirst_operator hw hA hJA hE]
  exact compressedFourierLinear_trace hw hA hAJ hJA hE hC hJJ

theorem operatorTrace_compressedFourierLinear_error_le {w : ℝ → ℂ} (hw : Integrable w)
    {A E J : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hJ : IsSelfAdjoint J)
    (hJJ : J * J = J) (hAJ : IsHilbertSchmidt (A * J))
    (hE : IsHilbertSchmidt E) (hC : IsHilbertSchmidt (A * J - J * A)) :
    ‖operatorTrace (J * operatorFourierLinear w A E * J) -
      operatorTrace (J * operatorFourierFirst w A * E * J)‖ ≤
      (∫ u, ‖w u‖) * hilbertSchmidtNorm (A * J - J * A) * hilbertSchmidtNorm E / 2 := by
  rw [operatorTrace_compressedFourierLinear hw hA hJ hJJ hAJ hE hC, add_sub_cancel_left]
  have ht : ‖operatorTrace (weightedWaveCorrection w A E J hC hE).operator‖ ≤
      ‖weightedWaveCorrection w A E J hC hE‖ := by
    have hn := ENNReal.toReal_mono
      (weightedWaveCorrection w A E J hC hE).traceClass.nuclearNorm_lt_top.ne
      (ofReal_norm_operatorTrace_le_nuclearNorm
        (weightedWaveCorrection w A E J hC hE).operator)
    simpa only [TraceOperator.norm_def, traceNorm,
      ENNReal.toReal_ofReal (norm_nonneg _)] using hn
  exact ht.trans (weightedWaveCorrection_norm_le hw hA hC hE)

end HighDimensionalNeumannPolya
