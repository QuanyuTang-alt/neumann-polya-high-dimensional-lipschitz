module

public import HighDimensionalNeumannPolya.WaveNormalized
public import Mathlib.Analysis.Complex.RealDeriv

/-!
Operator-valued Taylor quotients with integral definitions at zero.
They are bounded uniformly in the Fourier frequency for self-adjoint
generators. The first variation is a genuine linear operator in the
perturbation, with no singular division by the Fourier parameter.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def waveTaylorFirst (A : H →L[ℂ] H) (u : ℝ) : H →L[ℂ] H :=
  ∫ r in (0 : ℝ)..1, operatorWave A (r * u) * A

def waveTaylorSecond (A : H →L[ℂ] H) (u : ℝ) : H →L[ℂ] H :=
  ∫ r in (0 : ℝ)..1, ((1 - r : ℝ) : ℂ) • (operatorWave A (r * u) * A ^ 2)

theorem waveTaylorFirst_continuous (A : H →L[ℂ] H) :
    Continuous (waveTaylorFirst A) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (((operatorWave_continuous A).comp (continuous_snd.mul continuous_fst)).mul
      continuous_const) 0 1

theorem waveTaylorSecond_continuous (A : H →L[ℂ] H) :
    Continuous (waveTaylorSecond A) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_snd)).smul
      (((operatorWave_continuous A).comp (continuous_snd.mul continuous_fst)).mul
        continuous_const)) 0 1

theorem waveTaylorFirst_norm_le {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (u : ℝ) :
    ‖waveTaylorFirst A u‖ ≤ ‖A‖ := by
  apply (intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 1) (fun r _ => (norm_mul_le _ _).trans
      ((mul_le_mul_of_nonneg_right (norm_operatorWave_le hA _) (norm_nonneg A)).trans_eq
        (one_mul _)))).trans_eq
  simp

theorem waveTaylorSecond_norm_le {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (u : ℝ) :
    ‖waveTaylorSecond A u‖ ≤ ‖A‖ ^ 2 / 2 := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le
    (a := 0) (b := 1) (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    (f := fun r : ℝ => ((1 - r : ℝ) : ℂ) • (operatorWave A (r * u) * A ^ 2))
    (g := fun r : ℝ => (1 - r) * ‖A‖ ^ 2)
    (Filter.Eventually.of_forall (fun r hr => by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hr.2)]
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hr.2)
      calc
        _ ≤ ‖operatorWave A (r * u)‖ * ‖A ^ 2‖ := norm_mul_le _ _
        _ ≤ 1 * (‖A‖ ^ 2) := by
          gcongr
          · exact norm_operatorWave_le hA _
          · simpa only [pow_two] using norm_mul_le A A
        _ = _ := one_mul _))
    (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1)
  change ‖∫ r in (0 : ℝ)..1,
    ((1 - r : ℝ) : ℂ) • (operatorWave A (r * u) * A ^ 2)‖ ≤ _
  convert hi using 1
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ))
      (g := fun x : ℝ => x) intervalIntegrable_const
      (continuous_id.intervalIntegrable 0 1),
    intervalIntegral.integral_const, integral_id]
  norm_num
  ring

theorem operatorWave_scaled_hasDerivAt (A : H →L[ℂ] H) (u r : ℝ) :
    HasDerivAt (fun s : ℝ => operatorWave A (s * u))
      (((u : ℂ) * Complex.I) • (operatorWave A (r * u) * A)) r := by
  convert (operatorWave_hasDerivAt A (r * u)).scomp r
    ((hasDerivAt_id r).mul_const u) using 1 <;> try rfl
  simp only [one_mul, ← smul_assoc, Complex.real_smul]

theorem waveTaylorFirst_identity (A : H →L[ℂ] H) (u : ℝ) :
    ((u : ℂ) * Complex.I) • waveTaylorFirst A u = operatorWave A u - 1 := by
  have hc : Continuous (fun r : ℝ => operatorWave A (r * u) * A) :=
    ((operatorWave_continuous A).comp (continuous_id.mul continuous_const)).mul
      continuous_const
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => operatorWave_scaled_hasDerivAt A u r)
    (((continuous_const (y := (u : ℂ) * Complex.I)).smul hc).intervalIntegrable 0 1)
  simpa only [waveTaylorFirst, intervalIntegral.integral_smul, zero_mul, one_mul, operatorWave_zero]
    using h

theorem waveTaylorSecond_derivative (A : H →L[ℂ] H) (u r : ℝ) :
    HasDerivAt (fun s : ℝ =>
      ((1 - s : ℝ) : ℂ) • (operatorWave A (s * u) * A))
      (-(operatorWave A (r * u) * A) +
        ((u : ℂ) * Complex.I) •
          (((1 - r : ℝ) : ℂ) • (operatorWave A (r * u) * A ^ 2))) r := by
  have h₁ := ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).ofReal_comp
  have h₂ := (operatorWave_scaled_hasDerivAt A u r).mul_const A
  convert h₁.smul h₂ using 1 <;> try rfl
  simp only [Pi.sub_apply, id_eq, zero_sub, Complex.ofReal_neg, Complex.ofReal_one,
    neg_smul, one_smul, Algebra.smul_mul_assoc, smul_smul, mul_assoc, pow_two]
  rw [add_comm]
  congr 2
  ring

theorem waveTaylorSecond_identity (A : H →L[ℂ] H) (u : ℝ) :
    (((u : ℂ) * Complex.I) ^ 2) • waveTaylorSecond A u =
      operatorWave A u - 1 - ((u : ℂ) * Complex.I) • A := by
  let z : ℂ := (u : ℂ) * Complex.I
  have hfirst : z • waveTaylorFirst A u = operatorWave A u - 1 :=
    waveTaylorFirst_identity A u
  have hc₁ : Continuous (fun r : ℝ => operatorWave A (r * u) * A) :=
    ((operatorWave_continuous A).comp (continuous_id.mul continuous_const)).mul
      continuous_const
  have hc₂ : Continuous (fun r : ℝ =>
      ((1 - r : ℝ) : ℂ) • (operatorWave A (r * u) * A ^ 2)) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul
      (((operatorWave_continuous A).comp (continuous_id.mul continuous_const)).mul
        continuous_const)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => waveTaylorSecond_derivative A u r)
    ((hc₁.neg.add ((continuous_const (y := (u : ℂ) * Complex.I)).smul hc₂)).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_add
      (f := fun r : ℝ => -(operatorWave A (r * u) * A))
      (g := fun r : ℝ =>
        ((u : ℂ) * Complex.I) • (((1 - r : ℝ) : ℂ) • (operatorWave A (r * u) * A ^ 2)))
      (hc₁.neg.intervalIntegrable 0 1)
      (((continuous_const (y := (u : ℂ) * Complex.I)).smul hc₂).intervalIntegrable 0 1),
    intervalIntegral.integral_neg, intervalIntegral.integral_smul] at hi
  simp only [sub_self, Complex.ofReal_zero, zero_smul, sub_zero, Complex.ofReal_one,
    zero_mul, operatorWave_zero, one_mul, one_smul, zero_sub] at hi
  have hs : z • waveTaylorSecond A u = waveTaylorFirst A u - A := by
    change -waveTaylorFirst A u + z • waveTaylorSecond A u = -A at hi
    calc
      _ = (-waveTaylorFirst A u + z • waveTaylorSecond A u) + waveTaylorFirst A u := by abel
      _ = -A + waveTaylorFirst A u := congrArg (fun X => X + waveTaylorFirst A u) hi
      _ = _ := by abel
  change z ^ 2 • waveTaylorSecond A u = _
  rw [pow_two, ← smul_smul, hs, smul_sub, hfirst]

def waveLinearNormalized (A E : H →L[ℂ] H) (u : ℝ) : H →L[ℂ] H :=
  ∫ r in (0 : ℝ)..1,
    (r : ℂ) • (operatorWave A ((1 - r) * u) * E * waveTaylorFirst A (r * u)) +
      ((1 - r : ℝ) : ℂ) • (waveTaylorFirst A ((1 - r) * u) * E)

theorem waveLinearNormalized_continuous (A E : H →L[ℂ] H) :
    Continuous (waveLinearNormalized A E) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (((Complex.continuous_ofReal.comp continuous_snd).smul
      ((((operatorWave_continuous A).comp
        ((continuous_const.sub continuous_snd).mul continuous_fst)).mul continuous_const).mul
          ((waveTaylorFirst_continuous A).comp (continuous_snd.mul continuous_fst)))).add
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_snd)).smul
        (((waveTaylorFirst_continuous A).comp
          ((continuous_const.sub continuous_snd).mul continuous_fst)).mul continuous_const)))
    0 1

theorem waveLinearNormalized_norm_le {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (E : H →L[ℂ] H) (u : ℝ) :
    ‖waveLinearNormalized A E u‖ ≤ ‖A‖ * ‖E‖ := by
  have hb (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) :
      ‖(r : ℂ) • (operatorWave A ((1 - r) * u) * E * waveTaylorFirst A (r * u)) +
        ((1 - r : ℝ) : ℂ) • (waveTaylorFirst A ((1 - r) * u) * E)‖ ≤ ‖A‖ * ‖E‖ := by
    have h₁ : ‖operatorWave A ((1 - r) * u) * E * waveTaylorFirst A (r * u)‖ ≤
        ‖A‖ * ‖E‖ := by
      calc
        _ ≤ ‖operatorWave A ((1 - r) * u) * E‖ * ‖waveTaylorFirst A (r * u)‖ :=
          norm_mul_le _ _
        _ ≤ (1 * ‖E‖) * ‖A‖ := by
          gcongr
          · exact (norm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_right (norm_operatorWave_le hA _) (norm_nonneg E))
          · exact waveTaylorFirst_norm_le hA _
        _ = _ := by ring
    have h₂ : ‖waveTaylorFirst A ((1 - r) * u) * E‖ ≤ ‖A‖ * ‖E‖ :=
      (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (waveTaylorFirst_norm_le hA _) (norm_nonneg E))
    calc
      _ ≤ ‖(r : ℂ) • (operatorWave A ((1 - r) * u) * E * waveTaylorFirst A (r * u))‖ +
          ‖((1 - r : ℝ) : ℂ) • (waveTaylorFirst A ((1 - r) * u) * E)‖ := norm_add_le _ _
      _ = r * ‖operatorWave A ((1 - r) * u) * E * waveTaylorFirst A (r * u)‖ +
          (1 - r) * ‖waveTaylorFirst A ((1 - r) * u) * E‖ := by
        rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr.1.le,
          abs_of_nonneg (sub_nonneg.mpr hr.2)]
      _ ≤ r * (‖A‖ * ‖E‖) + (1 - r) * (‖A‖ * ‖E‖) :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ hr.1.le)
          (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hr.2))
      _ = _ := by ring
  simpa only [waveLinearNormalized, sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (fun r hr => hb r (by simpa only [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hr))

theorem waveLinearNormalized_integrand_identity (A E : H →L[ℂ] H) (u r : ℝ) :
    ((u : ℂ) * Complex.I) •
      ((r : ℂ) • (operatorWave A ((1 - r) * u) * E * waveTaylorFirst A (r * u)) +
        ((1 - r : ℝ) : ℂ) • (waveTaylorFirst A ((1 - r) * u) * E)) =
      operatorWave A ((1 - r) * u) * E * operatorWave A (r * u) - E := by
  have hr : (u : ℂ) * Complex.I * (r : ℂ) = ((r * u : ℝ) : ℂ) * Complex.I := by
    rw [Complex.ofReal_mul]; ring
  have hs : (u : ℂ) * Complex.I * ((1 - r : ℝ) : ℂ) =
      (((1 - r) * u : ℝ) : ℂ) * Complex.I := by rw [Complex.ofReal_mul]; ring
  rw [smul_add, smul_smul, smul_smul, hr, hs, ← Algebra.mul_smul_comm,
    ← Algebra.smul_mul_assoc, waveTaylorFirst_identity, waveTaylorFirst_identity]
  simp only [mul_sub, mul_one, sub_mul, one_mul]
  abel

theorem waveLinearNormalized_identity (A E : H →L[ℂ] H) (u : ℝ) :
    (((u : ℂ) * Complex.I) ^ 2) • waveLinearNormalized A E u =
      waveLinearTerm A E u - ((u : ℂ) * Complex.I) • E := by
  let z : ℂ := (u : ℂ) * Complex.I
  have hc : Continuous (fun r : ℝ =>
      operatorWave A ((1 - r) * u) * E * operatorWave A (r * u)) :=
    ((((operatorWave_continuous A).comp
      ((continuous_const.sub continuous_id).mul continuous_const)).mul continuous_const).mul
        ((operatorWave_continuous A).comp (continuous_id.mul continuous_const)))
  have h : z • waveLinearNormalized A E u =
      (∫ r in (0 : ℝ)..1,
        operatorWave A ((1 - r) * u) * E * operatorWave A (r * u)) - E := by
    change ((u : ℂ) * Complex.I) • waveLinearNormalized A E u = _
    rw [waveLinearNormalized, ← intervalIntegral.integral_smul]
    simp_rw [waveLinearNormalized_integrand_identity]
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable 0 1) intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp
  change z ^ 2 • waveLinearNormalized A E u = _
  rw [pow_two, ← smul_smul, h, smul_sub]
  rfl

variable [SeparableSpace H]

theorem waveTaylorSecond_perturbation {A E : H →L[ℂ] H}
    (hE : IsHilbertSchmidt E) {u : ℝ} (hu : u ≠ 0) :
    waveTaylorSecond (A + E) u - waveTaylorSecond A u - waveLinearNormalized A E u =
      (waveSecondNormalized A E hE u).operator := by
  have hz : ((u : ℂ) * Complex.I) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hu) Complex.I_ne_zero)
  apply (smul_right_injective _ hz)
  dsimp only
  rw [smul_sub, smul_sub, waveTaylorSecond_identity, waveTaylorSecond_identity,
    waveLinearNormalized_identity, waveSecondNormalized_operator_identity, smul_add]
  abel

end HighDimensionalNeumannPolya
