module

public import HighDimensionalNeumannPolya.WaveFunctionalCalculus
public import HighDimensionalNeumannPolya.WaveCommutator

/-!
The normalized nuclear commutator correction in the compressed linear
trace expansion. Its uniform bound uses only the two Hilbert--Schmidt
factors, and it is defined continuously at zero Fourier frequency.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

def waveCorrectionIntegrand (A E J : H →L[ℂ] H)
    (hC : IsHilbertSchmidt (A * J - J * A)) (hE : IsHilbertSchmidt E)
    (u r s : ℝ) : TraceOperator H H :=
  TraceOperator.compLeft (operatorWave A ((1 - s) * r * u))
    (hilbertSchmidtSandwich hC hE
      (operatorWave A (s * r * u) * operatorWave A ((1 - r) * u)))

@[simp] theorem waveCorrectionIntegrand_operator (A E J : H →L[ℂ] H)
    (hC : IsHilbertSchmidt (A * J - J * A)) (hE : IsHilbertSchmidt E) (u r s : ℝ) :
    (waveCorrectionIntegrand A E J hC hE u r s).operator =
      operatorWave A ((1 - s) * r * u) * (A * J - J * A) *
        operatorWave A (s * r * u) * operatorWave A ((1 - r) * u) * E := by
  simp only [waveCorrectionIntegrand, TraceOperator.compLeft_operator,
    hilbertSchmidtSandwich_operator, ← ContinuousLinearMap.mul_def, mul_assoc]

theorem waveCorrectionIntegrand_continuous (A E J : H →L[ℂ] H)
    (hC : IsHilbertSchmidt (A * J - J * A)) (hE : IsHilbertSchmidt E) :
    Continuous (fun p : (ℝ × ℝ) × ℝ => waveCorrectionIntegrand A E J hC hE p.1.1 p.1.2 p.2) := by
  unfold waveCorrectionIntegrand
  apply TraceOperator.continuous_compLeft
  · exact (operatorWave_continuous A).comp
      (((continuous_const.sub continuous_snd).mul (continuous_fst.snd)).mul (continuous_fst.fst))
  exact (hilbertSchmidtSandwich hC hE).continuous.comp
    (((operatorWave_continuous A).comp
      ((continuous_snd.mul (continuous_fst.snd)).mul (continuous_fst.fst))).mul
        ((operatorWave_continuous A).comp
          ((continuous_const.sub (continuous_fst.snd)).mul (continuous_fst.fst))))

theorem waveCorrectionIntegrand_norm_le {A E J : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hC : IsHilbertSchmidt (A * J - J * A)) (hE : IsHilbertSchmidt E) (u r s : ℝ) :
    ‖waveCorrectionIntegrand A E J hC hE u r s‖ ≤
      hilbertSchmidtNorm (A * J - J * A) * hilbertSchmidtNorm E := by
  have hnC := hilbertSchmidtNorm_nonneg (A * J - J * A)
  have hnE := hilbertSchmidtNorm_nonneg E
  have hmid : ‖operatorWave A (s * r * u) * operatorWave A ((1 - r) * u)‖ ≤ 1 := by
    exact (norm_mul_le _ _).trans
      ((mul_le_mul (norm_operatorWave_le hA _) (norm_operatorWave_le hA _)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  unfold waveCorrectionIntegrand
  apply (traceNorm_comp_left_le (hilbertSchmidtSandwich hC hE _).traceClass _).trans
  change ‖operatorWave A _‖ * ‖hilbertSchmidtSandwich hC hE _‖ ≤ _
  calc
    _ ≤ 1 * (1 * hilbertSchmidtNorm (A * J - J * A) * hilbertSchmidtNorm E) := by
      gcongr
      · exact norm_operatorWave_le hA _
      · exact (norm_hilbertSchmidtSandwich_le hC hE _).trans (by
          gcongr)
    _ = _ := by ring

def waveCorrectionInner (A E J : H →L[ℂ] H)
    (hC : IsHilbertSchmidt (A * J - J * A)) (hE : IsHilbertSchmidt E)
    (u r : ℝ) : TraceOperator H H :=
  ∫ s in (0 : ℝ)..1, waveCorrectionIntegrand A E J hC hE u r s

theorem waveCorrectionInner_continuous (A E J : H →L[ℂ] H)
    (hC : IsHilbertSchmidt (A * J - J * A)) (hE : IsHilbertSchmidt E) :
    Continuous (fun p : ℝ × ℝ => waveCorrectionInner A E J hC hE p.1 p.2) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (waveCorrectionIntegrand_continuous A E J hC hE) 0 1

theorem waveCorrectionInner_norm_le {A E J : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hC : IsHilbertSchmidt (A * J - J * A)) (hE : IsHilbertSchmidt E) (u r : ℝ) :
    ‖waveCorrectionInner A E J hC hE u r‖ ≤
      hilbertSchmidtNorm (A * J - J * A) * hilbertSchmidtNorm E := by
  simpa only [waveCorrectionInner, sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (fun s _ => waveCorrectionIntegrand_norm_le hA hC hE u r s)

def waveCorrectionNormalized (A E J : H →L[ℂ] H)
    (hC : IsHilbertSchmidt (A * J - J * A)) (hE : IsHilbertSchmidt E)
    (u : ℝ) : TraceOperator H H :=
  ∫ r in (0 : ℝ)..1, (r : ℂ) • waveCorrectionInner A E J hC hE u r

theorem waveCorrectionNormalized_continuous (A E J : H →L[ℂ] H)
    (hC : IsHilbertSchmidt (A * J - J * A)) (hE : IsHilbertSchmidt E) :
    Continuous (waveCorrectionNormalized A E J hC hE) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    ((Complex.continuous_ofReal.comp continuous_snd).smul
      (waveCorrectionInner_continuous A E J hC hE)) 0 1

theorem waveCorrectionNormalized_norm_le {A E J : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hC : IsHilbertSchmidt (A * J - J * A)) (hE : IsHilbertSchmidt E) (u : ℝ) :
    ‖waveCorrectionNormalized A E J hC hE u‖ ≤
      hilbertSchmidtNorm (A * J - J * A) * hilbertSchmidtNorm E / 2 := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le
    (a := 0) (b := 1) (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    (f := fun r : ℝ => (r : ℂ) • waveCorrectionInner A E J hC hE u r)
    (g := fun r : ℝ => r * (hilbertSchmidtNorm (A * J - J * A) * hilbertSchmidtNorm E))
    (Filter.Eventually.of_forall (fun r hr => by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1.le]
      exact mul_le_mul_of_nonneg_left (waveCorrectionInner_norm_le hA hC hE u r) hr.1.le))
    ((continuous_id.mul continuous_const).intervalIntegrable 0 1)
  change ‖∫ r in (0 : ℝ)..1, (r : ℂ) • waveCorrectionInner A E J hC hE u r‖ ≤ _
  convert hi using 1
  rw [intervalIntegral.integral_mul_const, integral_id]
  norm_num
  ring

theorem waveCorrectionInner_duhamel (A E J : H →L[ℂ] H)
    (hC : IsHilbertSchmidt (A * J - J * A)) (hE : IsHilbertSchmidt E) (u r : ℝ) :
    (operatorWave A (r * u) * J - J * operatorWave A (r * u)) *
        operatorWave A ((1 - r) * u) * E =
      (((r * u : ℝ) : ℂ) * Complex.I) • (waveCorrectionInner A E J hC hE u r).operator := by
  have hc : Continuous (fun s : ℝ =>
      operatorWave A ((1 - s) * (r * u)) * (A * J - J * A) * operatorWave A (s * (r * u))) :=
    (((operatorWave_continuous A).comp
      ((continuous_const.sub continuous_id).mul continuous_const)).mul continuous_const).mul
        ((operatorWave_continuous A).comp (continuous_id.mul continuous_const))
  have hmap : Continuous (fun s : ℝ => ((u, r), s)) :=
    continuous_const.prodMk continuous_id
  have ht : Continuous (fun s : ℝ => waveCorrectionIntegrand A E J hC hE u r s) := by
    convert (waveCorrectionIntegrand_continuous (H := H) A E J hC hE).comp hmap using 1; rfl
  rw [operatorWave_intertwiner_duhamel, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
    operator_intervalIntegral_mul_right (hc.intervalIntegrable 0 1)]
  rw [operator_intervalIntegral_mul_right
    (f := fun s : ℝ => operatorWave A ((1 - s) * (r * u)) * (A * J - J * A) *
      operatorWave A (s * (r * u)) * operatorWave A ((1 - r) * u))
    ((hc.mul (continuous_const (y := operatorWave A ((1 - r) * u)))).intervalIntegrable 0 1)]
  rw [waveCorrectionInner, traceOperator_intervalIntegral (ht.intervalIntegrable 0 1)]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  simp only [waveCorrectionIntegrand_operator, mul_assoc]

theorem waveCorrectionNormalized_operator_identity (A E J : H →L[ℂ] H)
    (hC : IsHilbertSchmidt (A * J - J * A)) (hE : IsHilbertSchmidt E) (u : ℝ) :
    ((u : ℂ) * Complex.I) • (waveCorrectionNormalized A E J hC hE u).operator =
      ∫ r in (0 : ℝ)..1,
        (operatorWave A (r * u) * J - J * operatorWave A (r * u)) *
          operatorWave A ((1 - r) * u) * E := by
  have hmap : Continuous (fun r : ℝ => (u, r)) := continuous_const.prodMk continuous_id
  have hinner : Continuous (fun r : ℝ => waveCorrectionInner A E J hC hE u r) := by
    convert (waveCorrectionInner_continuous (H := H) A E J hC hE).comp hmap using 1; rfl
  have hc : Continuous (fun r : ℝ => (r : ℂ) • waveCorrectionInner A E J hC hE u r) :=
    Complex.continuous_ofReal.smul hinner
  rw [waveCorrectionNormalized, traceOperator_intervalIntegral (hc.intervalIntegrable 0 1)]
  simp only [TraceOperator.operator_smul]
  rw [← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  rw [smul_smul]
  have hz : (u : ℂ) * Complex.I * (r : ℂ) = ((r * u : ℝ) : ℂ) * Complex.I := by
    rw [Complex.ofReal_mul]; ring
  rw [hz]
  exact (waveCorrectionInner_duhamel A E J hC hE u r).symm

def weightedWaveCorrection (w : ℝ → ℂ) (A E J : H →L[ℂ] H)
    (hC : IsHilbertSchmidt (A * J - J * A)) (hE : IsHilbertSchmidt E) : TraceOperator H H :=
  ∫ u, w u • waveCorrectionNormalized A E J hC hE u

theorem weightedWaveCorrection_integrable {w : ℝ → ℂ} (hw : Integrable w)
    {A E J : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hC : IsHilbertSchmidt (A * J - J * A)) (hE : IsHilbertSchmidt E) :
    Integrable (fun u => w u • waveCorrectionNormalized A E J hC hE u) := by
  apply (hw.norm.mul_const
    (hilbertSchmidtNorm (A * J - J * A) * hilbertSchmidtNorm E / 2)).mono'
  · exact hw.aestronglyMeasurable.smul
      (waveCorrectionNormalized_continuous A E J hC hE).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun u => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (waveCorrectionNormalized_norm_le hA hC hE u)
      (norm_nonneg _)

theorem weightedWaveCorrection_norm_le {w : ℝ → ℂ} (hw : Integrable w)
    {A E J : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hC : IsHilbertSchmidt (A * J - J * A)) (hE : IsHilbertSchmidt E) :
    ‖weightedWaveCorrection w A E J hC hE‖ ≤
      (∫ u, ‖w u‖) * hilbertSchmidtNorm (A * J - J * A) * hilbertSchmidtNorm E / 2 := by
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ u, ‖w u‖ * (hilbertSchmidtNorm (A * J - J * A) * hilbertSchmidtNorm E / 2) :=
      integral_mono (weightedWaveCorrection_integrable hw hA hC hE).norm
        (hw.norm.mul_const _) (fun u => by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (waveCorrectionNormalized_norm_le hA hC hE u)
            (norm_nonneg _))
    _ = _ := by rw [integral_mul_const]; ring

end HighDimensionalNeumannPolya
