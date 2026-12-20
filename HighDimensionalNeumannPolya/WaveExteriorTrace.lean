module

public import HighDimensionalNeumannPolya.WaveExteriorRemainder
public import HighDimensionalNeumannPolya.TestTraceExpansion

/-!
An arbitrary Hilbert--Schmidt exterior intertwiner has a quadratic
trace Taylor error. All individual terms have explicit nuclear lifts.
Only a trace identity, not an operator identity, uses cyclicity.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

def waveExteriorTaylor (A b J : H →L[ℂ] H)
    (hJ : IsHilbertSchmidt J) (hC : IsHilbertSchmidt (A * J - J * b))
    (u : ℝ) : TraceOperator H H :=
  hilbertSchmidtSandwich hJ.adjoint hJ (waveTaylorSecond A u) -
    TraceOperator.compRight (waveTaylorSecond b u) (hilbertSchmidtSandwich hJ.adjoint hJ 1) -
    TraceOperator.compRight (waveTaylorFirst b u) (hilbertSchmidtSandwich hJ.adjoint hC 1)

@[simp] theorem waveExteriorTaylor_operator (A b J : H →L[ℂ] H)
    (hJ : IsHilbertSchmidt J) (hC : IsHilbertSchmidt (A * J - J * b)) (u : ℝ) :
    (waveExteriorTaylor A b J hJ hC u).operator =
      J.adjoint * waveTaylorSecond A u * J -
        J.adjoint * J * waveTaylorSecond b u -
        J.adjoint * (A * J - J * b) * waveTaylorFirst b u := by
  simp only [waveExteriorTaylor, TraceOperator.operator_sub,
    TraceOperator.compRight_operator, hilbertSchmidtSandwich_operator,
    ← ContinuousLinearMap.mul_def, mul_one]

theorem waveExteriorTaylor_continuous (A b J : H →L[ℂ] H)
    (hJ : IsHilbertSchmidt J) (hC : IsHilbertSchmidt (A * J - J * b)) :
    Continuous (waveExteriorTaylor A b J hJ hC) := by
  unfold waveExteriorTaylor
  exact (((hilbertSchmidtSandwich hJ.adjoint hJ).continuous.comp
    (waveTaylorSecond_continuous A)).sub
    (TraceOperator.continuous_compRight (waveTaylorSecond_continuous b) continuous_const)).sub
    (TraceOperator.continuous_compRight (waveTaylorFirst_continuous b) continuous_const)

def waveExteriorFirst (A b J : H →L[ℂ] H)
    (hJ : IsHilbertSchmidt J) (hC : IsHilbertSchmidt (A * J - J * b))
    (u r : ℝ) : TraceOperator H H :=
  TraceOperator.compRight (operatorWave b (r * u))
    (hilbertSchmidtSandwich hJ.adjoint hC (operatorWave A ((1 - r) * u)))

@[simp] theorem waveExteriorFirst_operator (A b J : H →L[ℂ] H)
    (hJ : IsHilbertSchmidt J) (hC : IsHilbertSchmidt (A * J - J * b)) (u r : ℝ) :
    (waveExteriorFirst A b J hJ hC u r).operator =
      J.adjoint * operatorWave A ((1 - r) * u) *
        (A * J - J * b) * operatorWave b (r * u) := by
  simp only [waveExteriorFirst, TraceOperator.compRight_operator,
    hilbertSchmidtSandwich_operator, ← ContinuousLinearMap.mul_def]

theorem waveExteriorFirst_continuous (A b J : H →L[ℂ] H)
    (hJ : IsHilbertSchmidt J) (hC : IsHilbertSchmidt (A * J - J * b)) (u : ℝ) :
    Continuous (waveExteriorFirst A b J hJ hC u) := by
  unfold waveExteriorFirst
  apply TraceOperator.continuous_compRight
  · exact (operatorWave_continuous b).comp (continuous_id.mul continuous_const)
  exact (hilbertSchmidtSandwich hJ.adjoint hC).continuous.comp
    ((operatorWave_continuous A).comp
      ((continuous_const.sub continuous_id).mul continuous_const))

def waveExteriorLinear (A b J : H →L[ℂ] H)
    (hJ : IsHilbertSchmidt J) (hC : IsHilbertSchmidt (A * J - J * b))
    (u : ℝ) : TraceOperator H H :=
  TraceOperator.compRight (operatorWave b u) (hilbertSchmidtSandwich hJ.adjoint hC 1)

@[simp] theorem waveExteriorLinear_operator (A b J : H →L[ℂ] H)
    (hJ : IsHilbertSchmidt J) (hC : IsHilbertSchmidt (A * J - J * b)) (u : ℝ) :
    (waveExteriorLinear A b J hJ hC u).operator =
      J.adjoint * (A * J - J * b) * operatorWave b u := by
  simp only [waveExteriorLinear, TraceOperator.compRight_operator,
    hilbertSchmidtSandwich_operator, ← ContinuousLinearMap.mul_def, mul_one]

theorem waveExteriorTaylor_scaled (A b J : H →L[ℂ] H)
    (hJ : IsHilbertSchmidt J) (hC : IsHilbertSchmidt (A * J - J * b)) (u : ℝ) :
    (((u : ℂ) * Complex.I) ^ 2) • waveExteriorTaylor A b J hJ hC u =
      ((u : ℂ) * Complex.I) •
        ((∫ r in (0 : ℝ)..1, waveExteriorFirst A b J hJ hC u r) -
          waveExteriorLinear A b J hJ hC u) := by
  let z : ℂ := (u : ℂ) * Complex.I
  have hsecond (D K L : H →L[ℂ] H) :
      z ^ 2 • (K * waveTaylorSecond D u * L) =
        K * (operatorWave D u - 1 - z • D) * L := by
    rw [← Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm, waveTaylorSecond_identity]
  have hfirst : z ^ 2 • waveTaylorFirst b u = z • (operatorWave b u - 1) := by
    rw [pow_two, ← smul_smul, waveTaylorFirst_identity]
  apply TraceOperator.ext
  rw [TraceOperator.operator_smul, TraceOperator.operator_smul,
    TraceOperator.operator_sub, waveExteriorTaylor_operator,
    traceOperator_intervalIntegral ((waveExteriorFirst_continuous A b J hJ hC u).intervalIntegrable 0 1)]
  simp_rw [waveExteriorFirst_operator]
  have hc : Continuous (fun r : ℝ =>
      operatorWave A ((1 - r) * u) * (A * J - J * b) * operatorWave b (r * u)) :=
    (((operatorWave_continuous A).comp
      ((continuous_const.sub continuous_id).mul continuous_const)).mul continuous_const).mul
        ((operatorWave_continuous b).comp (continuous_id.mul continuous_const))
  rw [show (∫ r in (0 : ℝ)..1,
      J.adjoint * operatorWave A ((1 - r) * u) * (A * J - J * b) * operatorWave b (r * u)) =
      J.adjoint * (∫ r in (0 : ℝ)..1,
        operatorWave A ((1 - r) * u) * (A * J - J * b) * operatorWave b (r * u)) from by
          simpa only [mul_assoc] using
            (operator_intervalIntegral_mul_left (hc.intervalIntegrable 0 1) J.adjoint).symm]
  change z ^ 2 • (J.adjoint * waveTaylorSecond A u * J -
      J.adjoint * J * waveTaylorSecond b u -
      J.adjoint * (A * J - J * b) * waveTaylorFirst b u) =
    z • (J.adjoint * (∫ r in (0 : ℝ)..1,
      operatorWave A ((1 - r) * u) * (A * J - J * b) * operatorWave b (r * u)) -
      (waveExteriorLinear A b J hJ hC u).operator)
  rw [smul_sub, smul_sub, hsecond,
    ← Algebra.mul_smul_comm, waveTaylorSecond_identity,
    ← Algebra.mul_smul_comm, hfirst]
  conv_rhs =>
    rw [smul_sub, ← Algebra.mul_smul_comm,
      ← operatorWave_intertwiner_duhamel]
  simp only [waveExteriorLinear_operator]
  dsimp only [z]
  simp only [mul_sub, sub_mul, mul_one,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]
  noncomm_ring

theorem waveExteriorFirst_trace {A b : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hb : IsSelfAdjoint b) (J : H →L[ℂ] H)
    (hJ : IsHilbertSchmidt J) (hC : IsHilbertSchmidt (A * J - J * b)) (u r : ℝ) :
    TraceOperator.trace (waveExteriorFirst A b J hJ hC u r) -
        TraceOperator.trace (waveExteriorLinear A b J hJ hC u) =
      ((((1 - r) * u : ℝ) : ℂ) * Complex.I) *
        TraceOperator.trace (waveExteriorInner A b (A * J - J * b) hC u r) := by
  let D : TraceOperator H H := TraceOperator.compLeft (operatorWave b ((1 - r) * u))
    (TraceOperator.compRight (operatorWave b (r * u)) (hilbertSchmidtSandwich hJ.adjoint hC 1))
  have hD : D.operator =
      operatorWave b ((1 - r) * u) * J.adjoint *
        (A * J - J * b) * operatorWave b (r * u) := by
    simp only [D, TraceOperator.compLeft_operator, TraceOperator.compRight_operator,
      hilbertSchmidtSandwich_operator, ← ContinuousLinearMap.mul_def, mul_one, mul_assoc]
  have he : waveExteriorFirst A b J hJ hC u r - D =
      (((((1 - r) * u : ℝ) : ℂ) * Complex.I)) •
        waveExteriorInner A b (A * J - J * b) hC u r := by
    apply TraceOperator.ext
    rw [TraceOperator.operator_sub, TraceOperator.operator_smul,
      waveExteriorFirst_operator, hD, ← sub_mul, ← sub_mul]
    exact waveExteriorInner_duhamel hA hb J hC u r
  have ht : TraceOperator.trace D =
      TraceOperator.trace (waveExteriorLinear A b J hJ hC u) := by
    let T := TraceOperator.compRight (operatorWave b (r * u))
      (hilbertSchmidtSandwich hJ.adjoint hC 1)
    have hcyc := operatorTrace_cyclic T.traceClass (operatorWave b ((1 - r) * u))
    change operatorTrace ((operatorWave b ((1 - r) * u)).comp T.operator) = _ at hcyc
    change operatorTrace D.operator = _
    rw [show D.operator = (operatorWave b ((1 - r) * u)).comp T.operator from rfl, hcyc]
    simp only [T, TraceOperator.compRight_operator, hilbertSchmidtSandwich_operator,
      ← ContinuousLinearMap.mul_def, mul_one, mul_assoc, ← operatorWave_add]
    have hx : r * u + (1 - r) * u = u := by ring
    rw [hx, TraceOperator.trace_apply, waveExteriorLinear_operator, mul_assoc]
  have ht' := congrArg (TraceOperator.trace (H := H)) he
  simpa only [map_sub, map_smul, smul_eq_mul, ht] using ht'

theorem waveExteriorTaylor_trace_eq {A b : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hb : IsSelfAdjoint b) (J : H →L[ℂ] H)
    (hJ : IsHilbertSchmidt J) (hC : IsHilbertSchmidt (A * J - J * b))
    {u : ℝ} (hu : u ≠ 0) :
    TraceOperator.trace (waveExteriorTaylor A b J hJ hC u) =
      TraceOperator.trace (waveExteriorNormalized A b (A * J - J * b) hC u) := by
  let z : ℂ := (u : ℂ) * Complex.I
  have hz : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hu) Complex.I_ne_zero
  apply mul_left_cancel₀ (pow_ne_zero 2 hz)
  have hs := congrArg (TraceOperator.trace (H := H))
    (waveExteriorTaylor_scaled A b J hJ hC u)
  simp only [map_smul, map_sub, smul_eq_mul] at hs
  rw [hs]
  have hc : IntervalIntegrable (waveExteriorFirst A b J hJ hC u) volume 0 1 :=
    (waveExteriorFirst_continuous A b J hJ hC u).intervalIntegrable 0 1
  rw [show TraceOperator.trace (∫ r in (0 : ℝ)..1, waveExteriorFirst A b J hJ hC u r) =
      ∫ r in (0 : ℝ)..1, TraceOperator.trace (waveExteriorFirst A b J hJ hC u r) from
        ((TraceOperator.trace (H := H)).intervalIntegral_comp_comm hc).symm]
  have hm : Continuous (fun r : ℝ => (u, r)) :=
    continuous_const.prodMk continuous_id
  have hi : Continuous (fun r : ℝ =>
      waveExteriorInner A b (A * J - J * b) hC u r) := by
    convert (waveExteriorInner_continuous A b (A * J - J * b) hC).comp hm using 1
    rfl
  have htr : Continuous (fun r : ℝ =>
      TraceOperator.trace (waveExteriorFirst A b J hJ hC u r)) :=
    (TraceOperator.trace (H := H)).continuous.comp (waveExteriorFirst_continuous A b J hJ hC u)
  rw [show (∫ r in (0 : ℝ)..1, TraceOperator.trace (waveExteriorFirst A b J hJ hC u r)) -
      TraceOperator.trace (waveExteriorLinear A b J hJ hC u) =
      ∫ r in (0 : ℝ)..1,
        (TraceOperator.trace (waveExteriorFirst A b J hJ hC u r) -
          TraceOperator.trace (waveExteriorLinear A b J hJ hC u)) from by
        rw [intervalIntegral.integral_sub (htr.intervalIntegrable 0 1) intervalIntegrable_const,
          intervalIntegral.integral_const]
        simp]
  simp_rw [waveExteriorFirst_trace hA hb J hJ hC]
  have hp (r : ℝ) : ((((1 - r) * u : ℝ) : ℂ) * Complex.I) = z * ((1 - r : ℝ) : ℂ) := by
    dsimp only [z]
    rw [Complex.ofReal_mul]
    ring
  simp_rw [hp, mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  rw [← mul_assoc (u : ℂ) Complex.I]
  change z * (z * _) = z ^ 2 * _
  rw [← mul_assoc, ← pow_two]
  congr 1
  rw [waveExteriorNormalized,
    show TraceOperator.trace (∫ r in (0 : ℝ)..1,
      ((1 - r : ℝ) : ℂ) • waveExteriorInner A b (A * J - J * b) hC u r) =
      ∫ r in (0 : ℝ)..1, TraceOperator.trace
        (((1 - r : ℝ) : ℂ) • waveExteriorInner A b (A * J - J * b) hC u r) from
      ((TraceOperator.trace (H := H)).intervalIntegral_comp_comm
        (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul hi).intervalIntegrable 0 1)).symm]
  simp only [map_smul, smul_eq_mul]

theorem waveExteriorTaylor_trace_norm_le {A b : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hb : IsSelfAdjoint b) (J : H →L[ℂ] H)
    (hJ : IsHilbertSchmidt J) (hC : IsHilbertSchmidt (A * J - J * b))
    {u : ℝ} (hu : u ≠ 0) :
    ‖TraceOperator.trace (waveExteriorTaylor A b J hJ hC u)‖ ≤
      hilbertSchmidtNorm (A * J - J * b) ^ 2 / 2 := by
  rw [waveExteriorTaylor_trace_eq hA hb J hJ hC hu]
  exact (norm_operatorTrace_le_traceNorm
    (waveExteriorNormalized A b (A * J - J * b) hC u).traceClass).trans
    (waveExteriorNormalized_norm_le hA hb hC u)

end HighDimensionalNeumannPolya
