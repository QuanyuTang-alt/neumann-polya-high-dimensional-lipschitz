module

public import HighDimensionalNeumannPolya.WaveRemainder

/-!
The normalized twice-Duhamel triangle is defined at every frequency,
including zero. Its nuclear norm has a uniform bound, so an arbitrary
integrable Fourier weight gives an actual nuclear Bochner integral.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

def waveSecondNormalized (A E : H →L[ℂ] H) (hE : IsHilbertSchmidt E)
    (u : ℝ) : TraceOperator H H :=
  ∫ r in (0 : ℝ)..1, ((1 - r : ℝ) : ℂ) • waveSecondInner A E hE u r

theorem waveSecondIntegrand_joint_continuous (A E : H →L[ℂ] H)
    (hE : IsHilbertSchmidt E) :
    Continuous (fun p : (ℝ × ℝ) × ℝ =>
      waveSecondIntegrand A E hE p.1.1 p.1.2 p.2) := by
  unfold waveSecondIntegrand
  apply TraceOperator.continuous_compRight
  · exact (operatorWave_continuous A).comp
      ((continuous_fst.snd).mul (continuous_fst.fst))
  apply TraceOperator.continuous_compLeft
  · exact (operatorWave_continuous (A + E)).comp
      (((continuous_const.sub continuous_snd).mul
        (continuous_const.sub (continuous_fst.snd))).mul (continuous_fst.fst))
  exact (hilbertSchmidtSandwich hE hE).continuous.comp
    ((operatorWave_continuous A).comp
      ((continuous_snd.mul (continuous_const.sub (continuous_fst.snd))).mul
        (continuous_fst.fst)))

theorem waveSecondInner_joint_continuous (A E : H →L[ℂ] H)
    (hE : IsHilbertSchmidt E) :
    Continuous (fun p : ℝ × ℝ => waveSecondInner A E hE p.1 p.2) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (waveSecondIntegrand_joint_continuous A E hE) 0 1

theorem waveSecondNormalized_continuous (A E : H →L[ℂ] H)
    (hE : IsHilbertSchmidt E) : Continuous (waveSecondNormalized A E hE) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_snd)).smul
      (waveSecondInner_joint_continuous A E hE)) 0 1

theorem waveSecondNormalized_norm_le {A E : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hSAE : IsSelfAdjoint E) (hE : IsHilbertSchmidt E)
    (u : ℝ) :
    ‖waveSecondNormalized A E hE u‖ ≤ (hilbertSchmidtSq E).toReal / 2 := by
  have hg : IntervalIntegrable
      (fun r : ℝ => (1 - r) * hilbertSchmidtNorm E ^ 2) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable _ _
  have hi := intervalIntegral.norm_integral_le_of_norm_le
    (a := 0) (b := 1) (by norm_num : (0 : ℝ) ≤ 1)
    (f := fun r : ℝ => ((1 - r : ℝ) : ℂ) • waveSecondInner A E hE u r)
    (Filter.Eventually.of_forall (fun r hr => by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hr.2)]
      exact mul_le_mul_of_nonneg_left (waveSecondInner_norm_le hA hSAE hE u r)
        (sub_nonneg.mpr hr.2))) hg
  change ‖∫ r in (0 : ℝ)..1,
    ((1 - r : ℝ) : ℂ) • waveSecondInner A E hE u r‖ ≤ _
  convert hi using 1
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ))
      (g := fun x : ℝ => x) intervalIntegrable_const
      (continuous_id.intervalIntegrable 0 1),
    intervalIntegral.integral_const, integral_id]
  norm_num
  rw [hilbertSchmidtNorm_sq]
  ring

theorem waveSecondRemainder_eq_smul_normalized (A E : H →L[ℂ] H)
    (hE : IsHilbertSchmidt E) (u : ℝ) :
    waveSecondRemainder A E hE u =
      (((u : ℂ) * Complex.I) ^ 2) • waveSecondNormalized A E hE u := rfl

theorem waveSecondNormalized_operator_identity (A E : H →L[ℂ] H)
    (hE : IsHilbertSchmidt E) (u : ℝ) :
    (((u : ℂ) * Complex.I) ^ 2) • (waveSecondNormalized A E hE u).operator =
      operatorWave (A + E) u - operatorWave A u - waveLinearTerm A E u :=
  (TraceOperator.operator_smul _ _).symm.trans
    (waveSecondRemainder_operator A E hE u)

def weightedWaveRemainder (w : ℝ → ℂ) (A E : H →L[ℂ] H)
    (hE : IsHilbertSchmidt E) : TraceOperator H H :=
  ∫ u, w u • waveSecondNormalized A E hE u

theorem weightedWaveRemainder_integrable {w : ℝ → ℂ} (hw : Integrable w)
    {A E : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hSAE : IsSelfAdjoint E)
    (hE : IsHilbertSchmidt E) :
    Integrable (fun u => w u • waveSecondNormalized A E hE u) := by
  apply (hw.norm.mul_const ((hilbertSchmidtSq E).toReal / 2)).mono'
  · exact hw.aestronglyMeasurable.smul
      (waveSecondNormalized_continuous A E hE).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun u => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (waveSecondNormalized_norm_le hA hSAE hE u)
      (norm_nonneg _)

theorem weightedWaveRemainder_norm_le {w : ℝ → ℂ} (hw : Integrable w)
    {A E : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hSAE : IsSelfAdjoint E)
    (hE : IsHilbertSchmidt E) :
    ‖weightedWaveRemainder w A E hE‖ ≤
      (∫ u, ‖w u‖) * (hilbertSchmidtSq E).toReal / 2 := by
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ u, ‖w u‖ * ((hilbertSchmidtSq E).toReal / 2) :=
      integral_mono (weightedWaveRemainder_integrable hw hA hSAE hE).norm
        (hw.norm.mul_const _) (fun u => by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (waveSecondNormalized_norm_le hA hSAE hE u)
            (norm_nonneg _))
    _ = _ := by rw [integral_mul_const]; ring

theorem weightedWaveRemainder_operator {w : ℝ → ℂ} (hw : Integrable w)
    {A E : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hSAE : IsSelfAdjoint E)
    (hE : IsHilbertSchmidt E) :
    (weightedWaveRemainder w A E hE).operator =
      ∫ u, w u • (waveSecondNormalized A E hE u).operator := by
  rw [weightedWaveRemainder,
    TraceOperator.operator_integral (weightedWaveRemainder_integrable hw hA hSAE hE)]
  simp only [TraceOperator.operator_smul]

end HighDimensionalNeumannPolya
