module

public import HighDimensionalNeumannPolya.HilbertSchmidtIntegration

/-!
The commutator of a unitary wave with a bounded operator is
Hilbert--Schmidt when the generator commutator is. Its sharp bound
has only the time factor, with no generator operator-norm cost.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem waveCommutator_hilbertSchmidtSq_le {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (J : H →L[ℂ] H) (hC : IsHilbertSchmidt (A * J - J * A)) (u : ℝ) :
    hilbertSchmidtSq (operatorWave A u * J - J * operatorWave A u) ≤
      ENNReal.ofReal (u ^ 2) * hilbertSchmidtSq (A * J - J * A) := by
  let C := A * J - J * A
  have hCC : IsHilbertSchmidt C := hC
  let f : ℝ → H →L[ℂ] H := fun r =>
    operatorWave A ((1 - r) * u) * C * operatorWave A (r * u)
  have hf : Continuous f :=
    (((operatorWave_continuous A).comp
      ((continuous_const.sub continuous_id).mul continuous_const)).mul continuous_const).mul
        ((operatorWave_continuous A).comp (continuous_id.mul continuous_const))
  have hi : hilbertSchmidtSq (∫ r in (0 : ℝ)..1, f r) ≤ hilbertSchmidtSq C := by
    have hb (r : ℝ) : hilbertSchmidtSq (f r) ≤
        ENNReal.ofReal (hilbertSchmidtNorm C ^ 2) := by
      rw [ofReal_hilbertSchmidtNorm_sq hCC]
      exact hilbertSchmidtSq_mul_contractions C _ _
        (norm_operatorWave_le hA _) (norm_operatorWave_le hA _)
    simpa only [ofReal_hilbertSchmidtNorm_sq hCC] using
      hilbertSchmidtSq_unitIntervalIntegral_le hf (hilbertSchmidtNorm_nonneg C) hb
  rw [operatorWave_intertwiner_duhamel A A J u, hilbertSchmidtSq_smul]
  have hz : ‖(u : ℂ) * Complex.I‖ ^ 2 = u ^ 2 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hz]
  exact mul_le_mul_right hi (ENNReal.ofReal (u ^ 2))

theorem waveCommutator_isHilbertSchmidt {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (J : H →L[ℂ] H) (hC : IsHilbertSchmidt (A * J - J * A)) (u : ℝ) :
    IsHilbertSchmidt (operatorWave A u * J - J * operatorWave A u) :=
  (waveCommutator_hilbertSchmidtSq_le hA J hC u).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC)

theorem waveCommutator_hilbertSchmidtNorm_le {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (J : H →L[ℂ] H) (hC : IsHilbertSchmidt (A * J - J * A)) (u : ℝ) :
    hilbertSchmidtNorm (operatorWave A u * J - J * operatorWave A u) ≤
      |u| * hilbertSchmidtNorm (A * J - J * A) := by
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC.ne)
    (waveCommutator_hilbertSchmidtSq_le hA J hC u)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at h
  calc
    _ ≤ Real.sqrt (u ^ 2 * (hilbertSchmidtSq (A * J - J * A)).toReal) :=
      Real.sqrt_le_sqrt h
    _ = _ := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
      rfl

end HighDimensionalNeumannPolya
