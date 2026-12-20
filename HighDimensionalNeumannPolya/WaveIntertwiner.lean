module

public import HighDimensionalNeumannPolya.WaveCommutator
public import HighDimensionalNeumannPolya.WaveTaylor

/-!
Two distinct self-adjoint generators. Only `A * J - J * B` must be
Hilbert--Schmidt. The nonsingular first Taylor quotient has an
intertwining bound with no time or generator-norm factor.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem waveIntertwiner_integral_hilbertSchmidtSq_le
    {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (C : H →L[ℂ] H) (hC : IsHilbertSchmidt C) (u : ℝ) :
    hilbertSchmidtSq (∫ r in (0 : ℝ)..1,
      operatorWave A ((1 - r) * u) * C * operatorWave B (r * u)) ≤
        hilbertSchmidtSq C := by
  have hf : Continuous (fun r : ℝ =>
      operatorWave A ((1 - r) * u) * C * operatorWave B (r * u)) :=
    (((operatorWave_continuous A).comp
      ((continuous_const.sub continuous_id).mul continuous_const)).mul continuous_const).mul
        ((operatorWave_continuous B).comp (continuous_id.mul continuous_const))
  have hb (r : ℝ) : hilbertSchmidtSq
      (operatorWave A ((1 - r) * u) * C * operatorWave B (r * u)) ≤
        ENNReal.ofReal (hilbertSchmidtNorm C ^ 2) := by
    rw [ofReal_hilbertSchmidtNorm_sq hC]
    exact hilbertSchmidtSq_mul_contractions C _ _
      (norm_operatorWave_le hA _) (norm_operatorWave_le hB _)
  simpa only [ofReal_hilbertSchmidtNorm_sq hC] using
    hilbertSchmidtSq_unitIntervalIntegral_le hf (hilbertSchmidtNorm_nonneg C) hb

theorem waveIntertwiner_hilbertSchmidtSq_le
    {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →L[ℂ] H) (hC : IsHilbertSchmidt (A * J - J * B)) (u : ℝ) :
    hilbertSchmidtSq (operatorWave A u * J - J * operatorWave B u) ≤
      ENNReal.ofReal (u ^ 2) * hilbertSchmidtSq (A * J - J * B) := by
  rw [operatorWave_intertwiner_duhamel A B J u, hilbertSchmidtSq_smul]
  have hz : ‖(u : ℂ) * Complex.I‖ ^ 2 = u ^ 2 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hz]
  exact mul_le_mul_right
    (waveIntertwiner_integral_hilbertSchmidtSq_le hA hB _ hC u)
    (ENNReal.ofReal (u ^ 2))

theorem waveIntertwiner_isHilbertSchmidt
    {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →L[ℂ] H) (hC : IsHilbertSchmidt (A * J - J * B)) (u : ℝ) :
    IsHilbertSchmidt (operatorWave A u * J - J * operatorWave B u) :=
  (waveIntertwiner_hilbertSchmidtSq_le hA hB J hC u).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC)

theorem waveIntertwiner_hilbertSchmidtNorm_le
    {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →L[ℂ] H) (hC : IsHilbertSchmidt (A * J - J * B)) (u : ℝ) :
    hilbertSchmidtNorm (operatorWave A u * J - J * operatorWave B u) ≤
      |u| * hilbertSchmidtNorm (A * J - J * B) := by
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC.ne)
    (waveIntertwiner_hilbertSchmidtSq_le hA hB J hC u)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at h
  calc
    _ ≤ Real.sqrt (u ^ 2 * (hilbertSchmidtSq (A * J - J * B)).toReal) :=
      Real.sqrt_le_sqrt h
    _ = _ := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
      rfl

@[simp] theorem waveTaylorFirst_zero (A : H →L[ℂ] H) : waveTaylorFirst A 0 = A := by
  simp [waveTaylorFirst]

theorem waveTaylorFirst_intertwiner (A B J : H →L[ℂ] H) (u : ℝ) :
    waveTaylorFirst A u * J - J * waveTaylorFirst B u =
      ∫ r in (0 : ℝ)..1,
        operatorWave A ((1 - r) * u) * (A * J - J * B) *
          operatorWave B (r * u) := by
  by_cases hu : u = 0
  · subst u
    simp
  · have hz : (u : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hu) Complex.I_ne_zero
    apply smul_right_injective (H →L[ℂ] H) hz
    dsimp only
    rw [smul_sub, ← Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm,
      waveTaylorFirst_identity, waveTaylorFirst_identity,
      ← operatorWave_intertwiner_duhamel A B J u]
    simp only [sub_mul, mul_sub, one_mul, mul_one]
    abel

theorem waveTaylorFirst_intertwiner_hilbertSchmidtSq_le
    {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →L[ℂ] H) (hC : IsHilbertSchmidt (A * J - J * B)) (u : ℝ) :
    hilbertSchmidtSq (waveTaylorFirst A u * J - J * waveTaylorFirst B u) ≤
      hilbertSchmidtSq (A * J - J * B) := by
  rw [waveTaylorFirst_intertwiner]
  exact waveIntertwiner_integral_hilbertSchmidtSq_le hA hB _ hC u

theorem waveTaylorFirst_intertwiner_isHilbertSchmidt
    {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →L[ℂ] H) (hC : IsHilbertSchmidt (A * J - J * B)) (u : ℝ) :
    IsHilbertSchmidt (waveTaylorFirst A u * J - J * waveTaylorFirst B u) :=
  (waveTaylorFirst_intertwiner_hilbertSchmidtSq_le hA hB J hC u).trans_lt hC

theorem waveTaylorFirst_intertwiner_hilbertSchmidtNorm_le
    {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →L[ℂ] H) (hC : IsHilbertSchmidt (A * J - J * B)) (u : ℝ) :
    hilbertSchmidtNorm (waveTaylorFirst A u * J - J * waveTaylorFirst B u) ≤
      hilbertSchmidtNorm (A * J - J * B) :=
  Real.sqrt_le_sqrt (ENNReal.toReal_mono hC.ne
    (waveTaylorFirst_intertwiner_hilbertSchmidtSq_le hA hB J hC u))

end HighDimensionalNeumannPolya
