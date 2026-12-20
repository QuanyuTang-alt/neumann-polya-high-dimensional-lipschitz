module

public import HighDimensionalNeumannPolya.WaveTraceCorrection

/-!
Nuclear realizations of the compressed first variation. The factors
`A J` and `J A` are explicitly Hilbert--Schmidt; the perturbation is
only Hilbert--Schmidt and is not assumed to be trace class.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

omit [SeparableSpace H] in
theorem operatorWave_mul_generator (A : H →L[ℂ] H) (u : ℝ) :
    operatorWave A u * A = A * operatorWave A u := by
  have h := (operatorWave_hasDerivAt A u).unique (operatorWave_hasDerivAt' A u)
  exact (smul_right_injective _ Complex.I_ne_zero) h

omit [SeparableSpace H] in
theorem hilbertSchmidt_mul_projection_left {A J : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hJ : IsSelfAdjoint J)
    (hAJ : IsHilbertSchmidt (A * J)) : IsHilbertSchmidt (J * A) := by
  have hh := hAJ.adjoint
  change IsHilbertSchmidt ((A.comp J).adjoint) at hh
  rw [ContinuousLinearMap.adjoint_comp, hA.adjoint_eq, hJ.adjoint_eq] at hh
  exact hh

omit [SeparableSpace H] in
theorem operator_intervalIntegral_mul_left {f : ℝ → H →L[ℂ] H} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (C : H →L[ℂ] H) :
    C * (∫ s in a..b, f s) = ∫ s in a..b, C * f s := by
  simpa only [ContinuousLinearMap.mul_apply'] using
    (((ContinuousLinearMap.mul ℂ (H →L[ℂ] H)) C).intervalIntegral_comp_comm hf).symm

omit [SeparableSpace H] in
theorem operator_intervalIntegral_sandwich {f : ℝ → H →L[ℂ] H} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (L R : H →L[ℂ] H) :
    L * (∫ s in a..b, f s) * R = ∫ s in a..b, L * f s * R := by
  rw [operator_intervalIntegral_mul_left hf]
  have hLf : IntervalIntegrable (fun s => L * f s) volume a b :=
    ⟨((ContinuousLinearMap.mul ℂ (H →L[ℂ] H)) L).integrable_comp hf.1,
      ((ContinuousLinearMap.mul ℂ (H →L[ℂ] H)) L).integrable_comp hf.2⟩
  exact operator_intervalIntegral_mul_right
    hLf R

def compressedWaveFirstIntegrand (A E J : H →L[ℂ] H)
    (hJA : IsHilbertSchmidt (J * A)) (hE : IsHilbertSchmidt E)
    (u t : ℝ) : TraceOperator H H :=
  TraceOperator.compRight J (hilbertSchmidtSandwich hJA hE (operatorWave A (t * u)))

@[simp] theorem compressedWaveFirstIntegrand_operator (A E J : H →L[ℂ] H)
    (hJA : IsHilbertSchmidt (J * A)) (hE : IsHilbertSchmidt E) (u t : ℝ) :
    (compressedWaveFirstIntegrand A E J hJA hE u t).operator =
      J * (operatorWave A (t * u) * A) * E * J := by
  simp only [compressedWaveFirstIntegrand, TraceOperator.compRight_operator,
    hilbertSchmidtSandwich_operator, ← ContinuousLinearMap.mul_def, ← mul_assoc]
  simpa only [mul_assoc] using
    congrArg (fun X => J * X * E * J) (operatorWave_mul_generator A (t * u)).symm

theorem compressedWaveFirstIntegrand_continuous (A E J : H →L[ℂ] H)
    (hJA : IsHilbertSchmidt (J * A)) (hE : IsHilbertSchmidt E) :
    Continuous (fun p : ℝ × ℝ => compressedWaveFirstIntegrand A E J hJA hE p.1 p.2) := by
  unfold compressedWaveFirstIntegrand
  exact (TraceOperator.compRight J).continuous.comp
    ((hilbertSchmidtSandwich hJA hE).continuous.comp
      ((operatorWave_continuous A).comp (continuous_snd.mul continuous_fst)))

theorem compressedWaveFirstIntegrand_norm_le {A E J : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hJA : IsHilbertSchmidt (J * A))
    (hE : IsHilbertSchmidt E) (u t : ℝ) :
    ‖compressedWaveFirstIntegrand A E J hJA hE u t‖ ≤
      ‖J‖ * hilbertSchmidtNorm (J * A) * hilbertSchmidtNorm E := by
  apply (traceNorm_comp_right_le (hilbertSchmidtSandwich hJA hE _).traceClass J).trans
  change ‖J‖ * ‖hilbertSchmidtSandwich hJA hE _‖ ≤ _
  calc
    _ ≤ ‖J‖ * (1 * hilbertSchmidtNorm (J * A) * hilbertSchmidtNorm E) := by
      gcongr
      exact (norm_hilbertSchmidtSandwich_le hJA hE _).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (norm_operatorWave_le hA _)
            (hilbertSchmidtNorm_nonneg _)) (hilbertSchmidtNorm_nonneg _))
    _ = _ := by ring

def compressedWaveFirst (A E J : H →L[ℂ] H)
    (hJA : IsHilbertSchmidt (J * A)) (hE : IsHilbertSchmidt E)
    (u : ℝ) : TraceOperator H H :=
  ∫ t in (0 : ℝ)..1, compressedWaveFirstIntegrand A E J hJA hE u t

theorem compressedWaveFirst_continuous (A E J : H →L[ℂ] H)
    (hJA : IsHilbertSchmidt (J * A)) (hE : IsHilbertSchmidt E) :
    Continuous (compressedWaveFirst A E J hJA hE) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (compressedWaveFirstIntegrand_continuous A E J hJA hE) 0 1

theorem compressedWaveFirst_norm_le {A E J : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hJA : IsHilbertSchmidt (J * A))
    (hE : IsHilbertSchmidt E) (u : ℝ) :
    ‖compressedWaveFirst A E J hJA hE u‖ ≤
      ‖J‖ * hilbertSchmidtNorm (J * A) * hilbertSchmidtNorm E := by
  simpa only [compressedWaveFirst, sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (fun t _ => compressedWaveFirstIntegrand_norm_le hA hJA hE u t)

theorem compressedWaveFirst_operator (A E J : H →L[ℂ] H)
    (hJA : IsHilbertSchmidt (J * A)) (hE : IsHilbertSchmidt E) (u : ℝ) :
    (compressedWaveFirst A E J hJA hE u).operator =
      J * waveTaylorFirst A u * E * J := by
  have hc : Continuous (fun t : ℝ => compressedWaveFirstIntegrand A E J hJA hE u t) := by
    convert (compressedWaveFirstIntegrand_continuous A E J hJA hE).comp
      (continuous_const.prodMk continuous_id : Continuous (fun t : ℝ => (u, t))) using 1
    rfl
  have hw : Continuous (fun t : ℝ => operatorWave A (t * u) * A) :=
    ((operatorWave_continuous A).comp (continuous_id.mul continuous_const)).mul continuous_const
  rw [compressedWaveFirst, traceOperator_intervalIntegral (hc.intervalIntegrable 0 1)]
  simp_rw [compressedWaveFirstIntegrand_operator]
  rw [waveTaylorFirst, mul_assoc _ E J,
    operator_intervalIntegral_sandwich (hw.intervalIntegrable 0 1) J (E * J)]
  simp only [mul_assoc]

def compressedWaveLinearIntegrand (A E J : H →L[ℂ] H)
    (hAJ : IsHilbertSchmidt (A * J)) (hJA : IsHilbertSchmidt (J * A))
    (hE : IsHilbertSchmidt E) (u r t : ℝ) : TraceOperator H H :=
  (r : ℂ) • TraceOperator.compLeft (J * operatorWave A ((1 - r) * u))
      (hilbertSchmidtSandwich hE hAJ (operatorWave A (t * (r * u)))) +
    ((1 - r : ℝ) : ℂ) •
      compressedWaveFirstIntegrand A E J hJA hE ((1 - r) * u) t

@[simp] theorem compressedWaveLinearIntegrand_operator (A E J : H →L[ℂ] H)
    (hAJ : IsHilbertSchmidt (A * J)) (hJA : IsHilbertSchmidt (J * A))
    (hE : IsHilbertSchmidt E) (u r t : ℝ) :
    (compressedWaveLinearIntegrand A E J hAJ hJA hE u r t).operator =
      (r : ℂ) • (J * operatorWave A ((1 - r) * u) * E *
        (operatorWave A (t * (r * u)) * A) * J) +
      ((1 - r : ℝ) : ℂ) •
        (J * (operatorWave A (t * ((1 - r) * u)) * A) * E * J) := by
  simp only [compressedWaveLinearIntegrand, TraceOperator.operator_add,
    TraceOperator.operator_smul, TraceOperator.compLeft_operator,
    hilbertSchmidtSandwich_operator, compressedWaveFirstIntegrand_operator,
    ← ContinuousLinearMap.mul_def, mul_assoc]

theorem compressedWaveLinearIntegrand_continuous (A E J : H →L[ℂ] H)
    (hAJ : IsHilbertSchmidt (A * J)) (hJA : IsHilbertSchmidt (J * A))
    (hE : IsHilbertSchmidt E) :
    Continuous (fun p : (ℝ × ℝ) × ℝ =>
      compressedWaveLinearIntegrand A E J hAJ hJA hE p.1.1 p.1.2 p.2) := by
  unfold compressedWaveLinearIntegrand
  apply Continuous.add
  · have hl : Continuous (fun p : (ℝ × ℝ) × ℝ =>
        TraceOperator.compLeft (J * operatorWave A ((1 - p.1.2) * p.1.1))
          (hilbertSchmidtSandwich hE hAJ (operatorWave A (p.2 * (p.1.2 * p.1.1))))) := by
      apply TraceOperator.continuous_compLeft
      · exact continuous_const.mul ((operatorWave_continuous A).comp
          ((continuous_const.sub (continuous_fst.snd)).mul (continuous_fst.fst)))
      exact (hilbertSchmidtSandwich hE hAJ).continuous.comp
        ((operatorWave_continuous A).comp
          (continuous_snd.mul ((continuous_fst.snd).mul (continuous_fst.fst))))
    exact (Complex.continuous_ofReal.comp (continuous_fst.snd)).smul hl
  · have hm : Continuous (fun p : (ℝ × ℝ) × ℝ =>
        (((1 - p.1.2) * p.1.1), p.2)) :=
      ((continuous_const.sub (continuous_fst.snd)).mul
        (continuous_fst.fst)).prodMk continuous_snd
    have hr : Continuous (fun p : (ℝ × ℝ) × ℝ =>
        compressedWaveFirstIntegrand A E J hJA hE ((1 - p.1.2) * p.1.1) p.2) := by
      convert (compressedWaveFirstIntegrand_continuous A E J hJA hE).comp hm using 1
      rfl
    exact (Complex.continuous_ofReal.comp
      (continuous_const.sub (continuous_fst.snd))).smul hr

theorem compressedWaveLinearIntegrand_norm_le {A E J : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hAJ : IsHilbertSchmidt (A * J))
    (hJA : IsHilbertSchmidt (J * A)) (hE : IsHilbertSchmidt E)
    (u r t : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) :
    ‖compressedWaveLinearIntegrand A E J hAJ hJA hE u r t‖ ≤
      ‖J‖ * hilbertSchmidtNorm E * hilbertSchmidtNorm (A * J) +
        ‖J‖ * hilbertSchmidtNorm (J * A) * hilbertSchmidtNorm E := by
  have h₁ : ‖TraceOperator.compLeft (J * operatorWave A ((1 - r) * u))
      (hilbertSchmidtSandwich hE hAJ (operatorWave A (t * (r * u))))‖ ≤
      ‖J‖ * hilbertSchmidtNorm E * hilbertSchmidtNorm (A * J) := by
    apply (traceNorm_comp_left_le (hilbertSchmidtSandwich hE hAJ _).traceClass _).trans
    change ‖J * operatorWave A _‖ * ‖hilbertSchmidtSandwich hE hAJ _‖ ≤ _
    have hW : ‖J * operatorWave A ((1 - r) * u)‖ ≤ ‖J‖ :=
      (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left
        (norm_operatorWave_le hA _) (norm_nonneg J)).trans_eq (mul_one _))
    have hS : ‖hilbertSchmidtSandwich hE hAJ (operatorWave A (t * (r * u)))‖ ≤
        hilbertSchmidtNorm E * hilbertSchmidtNorm (A * J) := by
      apply (norm_hilbertSchmidtSandwich_le hE hAJ _).trans
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (norm_operatorWave_le hA _)
          (hilbertSchmidtNorm_nonneg E)) (hilbertSchmidtNorm_nonneg (A * J))
    exact (mul_le_mul hW hS (norm_nonneg _) (norm_nonneg J)).trans_eq (by ring)
  have h₂ := compressedWaveFirstIntegrand_norm_le hA hJA hE ((1 - r) * u) t
  unfold compressedWaveLinearIntegrand
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr.1.le,
    abs_of_nonneg (sub_nonneg.mpr hr.2)]
  exact add_le_add
    ((mul_le_mul_of_nonneg_left h₁ hr.1.le).trans
      ((mul_le_mul_of_nonneg_right hr.2
        (mul_nonneg (mul_nonneg (norm_nonneg J) (hilbertSchmidtNorm_nonneg E))
          (hilbertSchmidtNorm_nonneg (A * J)))).trans_eq (one_mul _)))
    ((mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hr.2)).trans
      ((mul_le_mul_of_nonneg_right (by linarith [hr.1] : 1 - r ≤ 1)
        (mul_nonneg (mul_nonneg (norm_nonneg J) (hilbertSchmidtNorm_nonneg (J * A)))
          (hilbertSchmidtNorm_nonneg E))).trans_eq (one_mul _)))

def compressedWaveLinearInner (A E J : H →L[ℂ] H)
    (hAJ : IsHilbertSchmidt (A * J)) (hJA : IsHilbertSchmidt (J * A))
    (hE : IsHilbertSchmidt E) (u r : ℝ) : TraceOperator H H :=
  ∫ t in (0 : ℝ)..1, compressedWaveLinearIntegrand A E J hAJ hJA hE u r t

theorem compressedWaveLinearInner_continuous (A E J : H →L[ℂ] H)
    (hAJ : IsHilbertSchmidt (A * J)) (hJA : IsHilbertSchmidt (J * A))
    (hE : IsHilbertSchmidt E) :
    Continuous (fun p : ℝ × ℝ =>
      compressedWaveLinearInner A E J hAJ hJA hE p.1 p.2) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (compressedWaveLinearIntegrand_continuous A E J hAJ hJA hE) 0 1

theorem compressedWaveLinearInner_norm_le {A E J : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hAJ : IsHilbertSchmidt (A * J))
    (hJA : IsHilbertSchmidt (J * A)) (hE : IsHilbertSchmidt E)
    (u r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) :
    ‖compressedWaveLinearInner A E J hAJ hJA hE u r‖ ≤
      ‖J‖ * hilbertSchmidtNorm E * hilbertSchmidtNorm (A * J) +
        ‖J‖ * hilbertSchmidtNorm (J * A) * hilbertSchmidtNorm E := by
  simpa only [compressedWaveLinearInner, sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (fun t _ => compressedWaveLinearIntegrand_norm_le hA hAJ hJA hE u r t hr)

theorem compressedWaveLinearInner_operator (A E J : H →L[ℂ] H)
    (hAJ : IsHilbertSchmidt (A * J)) (hJA : IsHilbertSchmidt (J * A))
    (hE : IsHilbertSchmidt E) (u r : ℝ) :
    (compressedWaveLinearInner A E J hAJ hJA hE u r).operator =
      J * ((r : ℂ) • (operatorWave A ((1 - r) * u) * E *
        waveTaylorFirst A (r * u)) +
      ((1 - r : ℝ) : ℂ) • (waveTaylorFirst A ((1 - r) * u) * E)) * J := by
  have hc : Continuous (fun t : ℝ => compressedWaveLinearIntegrand A E J hAJ hJA hE u r t) := by
    convert (compressedWaveLinearIntegrand_continuous A E J hAJ hJA hE).comp
      (continuous_const.prodMk continuous_id :
        Continuous (fun t : ℝ => ((u, r), t))) using 1
    rfl
  have hw (v : ℝ) : Continuous (fun t : ℝ => operatorWave A (t * v) * A) :=
    ((operatorWave_continuous A).comp (continuous_id.mul continuous_const)).mul continuous_const
  rw [compressedWaveLinearInner, traceOperator_intervalIntegral (hc.intervalIntegrable 0 1)]
  simp_rw [compressedWaveLinearIntegrand_operator]
  have h₁ : Continuous (fun t : ℝ =>
      (r : ℂ) • (J * operatorWave A ((1 - r) * u) * E *
        (operatorWave A (t * (r * u)) * A) * J)) := by
    have hl : Continuous (fun t : ℝ => J * operatorWave A ((1 - r) * u) * E *
        (operatorWave A (t * (r * u)) * A) * J) :=
      ((continuous_const (y := J * operatorWave A ((1 - r) * u) * E)).mul
        (hw (r * u))).mul (continuous_const (y := J))
    exact hl.const_smul (r : ℂ)
  have h₂ : Continuous (fun t : ℝ =>
      ((1 - r : ℝ) : ℂ) •
        (J * (operatorWave A (t * ((1 - r) * u)) * A) * E * J)) := by
    have hl : Continuous (fun t : ℝ =>
        J * (operatorWave A (t * ((1 - r) * u)) * A) * E * J) :=
      (((continuous_const (y := J)).mul (hw ((1 - r) * u))).mul
        (continuous_const (y := E))).mul (continuous_const (y := J))
    exact hl.const_smul ((1 - r : ℝ) : ℂ)
  rw [intervalIntegral.integral_add (h₁.intervalIntegrable 0 1) (h₂.intervalIntegrable 0 1),
    intervalIntegral.integral_smul, intervalIntegral.integral_smul]
  simp only [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  congr 1
  · congr 1
    rw [← mul_assoc J (operatorWave A ((1 - r) * u) * E),
      waveTaylorFirst, operator_intervalIntegral_sandwich ((hw (r * u)).intervalIntegrable 0 1)]
    simp only [mul_assoc]
  · congr 1
    simpa only [waveTaylorFirst, mul_assoc] using
      (operator_intervalIntegral_sandwich ((hw ((1 - r) * u)).intervalIntegrable 0 1)
        J (E * J)).symm

def compressedWaveLinear (A E J : H →L[ℂ] H)
    (hAJ : IsHilbertSchmidt (A * J)) (hJA : IsHilbertSchmidt (J * A))
    (hE : IsHilbertSchmidt E) (u : ℝ) : TraceOperator H H :=
  ∫ r in (0 : ℝ)..1, compressedWaveLinearInner A E J hAJ hJA hE u r

theorem compressedWaveLinear_continuous (A E J : H →L[ℂ] H)
    (hAJ : IsHilbertSchmidt (A * J)) (hJA : IsHilbertSchmidt (J * A))
    (hE : IsHilbertSchmidt E) :
    Continuous (compressedWaveLinear A E J hAJ hJA hE) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (compressedWaveLinearInner_continuous A E J hAJ hJA hE) 0 1

theorem compressedWaveLinear_norm_le {A E J : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hAJ : IsHilbertSchmidt (A * J))
    (hJA : IsHilbertSchmidt (J * A)) (hE : IsHilbertSchmidt E) (u : ℝ) :
    ‖compressedWaveLinear A E J hAJ hJA hE u‖ ≤
      ‖J‖ * hilbertSchmidtNorm E * hilbertSchmidtNorm (A * J) +
        ‖J‖ * hilbertSchmidtNorm (J * A) * hilbertSchmidtNorm E := by
  simpa only [compressedWaveLinear, sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (fun r hr => compressedWaveLinearInner_norm_le hA hAJ hJA hE u r
        (by simpa only [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hr))

theorem compressedWaveLinear_operator (A E J : H →L[ℂ] H)
    (hAJ : IsHilbertSchmidt (A * J)) (hJA : IsHilbertSchmidt (J * A))
    (hE : IsHilbertSchmidt E) (u : ℝ) :
    (compressedWaveLinear A E J hAJ hJA hE u).operator =
      J * waveLinearNormalized A E u * J := by
  have hc : Continuous (fun r : ℝ => compressedWaveLinearInner A E J hAJ hJA hE u r) := by
    convert (compressedWaveLinearInner_continuous A E J hAJ hJA hE).comp
      (continuous_const.prodMk continuous_id : Continuous (fun r : ℝ => (u, r))) using 1
    rfl
  have hw : Continuous (fun r : ℝ =>
      (r : ℂ) • (operatorWave A ((1 - r) * u) * E * waveTaylorFirst A (r * u)) +
      ((1 - r : ℝ) : ℂ) • (waveTaylorFirst A ((1 - r) * u) * E)) := by
    exact (Complex.continuous_ofReal.smul
      ((((operatorWave_continuous A).comp
        ((continuous_const.sub continuous_id).mul continuous_const)).mul continuous_const).mul
          ((waveTaylorFirst_continuous A).comp (continuous_id.mul continuous_const)))).add
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul
        (((waveTaylorFirst_continuous A).comp
          ((continuous_const.sub continuous_id).mul continuous_const)).mul continuous_const))
  rw [compressedWaveLinear, traceOperator_intervalIntegral (hc.intervalIntegrable 0 1)]
  simp_rw [compressedWaveLinearInner_operator]
  rw [waveLinearNormalized, operator_intervalIntegral_sandwich (hw.intervalIntegrable 0 1)]

def compressedFourierLinear (w : ℝ → ℂ) (A E J : H →L[ℂ] H)
    (hAJ : IsHilbertSchmidt (A * J)) (hJA : IsHilbertSchmidt (J * A))
    (hE : IsHilbertSchmidt E) : TraceOperator H H :=
  ∫ u, w u • compressedWaveLinear A E J hAJ hJA hE u

theorem compressedFourierLinear_integrable {w : ℝ → ℂ} (hw : Integrable w)
    {A E J : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hAJ : IsHilbertSchmidt (A * J)) (hJA : IsHilbertSchmidt (J * A))
    (hE : IsHilbertSchmidt E) :
    Integrable (fun u => w u • compressedWaveLinear A E J hAJ hJA hE u) := by
  apply (hw.norm.mul_const
    (‖J‖ * hilbertSchmidtNorm E * hilbertSchmidtNorm (A * J) +
      ‖J‖ * hilbertSchmidtNorm (J * A) * hilbertSchmidtNorm E)).mono'
  · exact hw.aestronglyMeasurable.smul
      (compressedWaveLinear_continuous A E J hAJ hJA hE).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun u => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (compressedWaveLinear_norm_le hA hAJ hJA hE u)
      (norm_nonneg _)

theorem compressedFourierLinear_operator {w : ℝ → ℂ} (hw : Integrable w)
    {A E J : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hAJ : IsHilbertSchmidt (A * J)) (hJA : IsHilbertSchmidt (J * A))
    (hE : IsHilbertSchmidt E) :
    (compressedFourierLinear w A E J hAJ hJA hE).operator =
      J * operatorFourierLinear w A E * J := by
  rw [compressedFourierLinear, TraceOperator.operator_integral
    (compressedFourierLinear_integrable hw hA hAJ hJA hE)]
  simp_rw [TraceOperator.operator_smul, compressedWaveLinear_operator]
  have hi := operatorFourierLinear_integrable hw hA E
  rw [operatorFourierLinear]
  have hL : Integrable (fun u => J * (w u • waveLinearNormalized A E u)) :=
    ((ContinuousLinearMap.mul ℂ (H →L[ℂ] H)) J).integrable_comp hi
  rw [show J * (∫ u, w u • waveLinearNormalized A E u) =
      ∫ u, J * (w u • waveLinearNormalized A E u) from
        (((ContinuousLinearMap.mul ℂ (H →L[ℂ] H)) J).integral_comp_comm hi).symm]
  rw [show (∫ u, J * (w u • waveLinearNormalized A E u)) * J =
      ∫ u, (J * (w u • waveLinearNormalized A E u)) * J from by
        simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] using
          (((ContinuousLinearMap.mul ℂ (H →L[ℂ] H)).flip J).integral_comp_comm hL).symm]
  simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

theorem compressedFourierLinear_isTraceClass {w : ℝ → ℂ} (hw : Integrable w)
    {A E J : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hJ : IsSelfAdjoint J)
    (hAJ : IsHilbertSchmidt (A * J)) (hE : IsHilbertSchmidt E) :
    IsTraceClass (J * operatorFourierLinear w A E * J) := by
  rw [← compressedFourierLinear_operator hw hA hAJ
    (hilbertSchmidt_mul_projection_left hA hJ hAJ) hE]
  exact (compressedFourierLinear w A E J hAJ
    (hilbertSchmidt_mul_projection_left hA hJ hAJ) hE).traceClass

end HighDimensionalNeumannPolya
