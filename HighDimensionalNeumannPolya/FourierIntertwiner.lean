module

public import HighDimensionalNeumannPolya.WaveIntertwiner
public import HighDimensionalNeumannPolya.HilbertSchmidtBochner
public import HighDimensionalNeumannPolya.WaveFirstFunctionalCalculus
public import HighDimensionalNeumannPolya.OperatorNormTriangles

/-!
Fourier superpositions of first Taylor quotients preserve the
Hilbert--Schmidt intertwining bound. The constant is the actual
L¹ norm of the Fourier weight, independent of both generator norms.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem operatorFourierFirst_intertwiner_control {w : ℝ → ℂ} (hw : Integrable w)
    {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →L[ℂ] H) (hC : IsHilbertSchmidt (A * J - J * B)) :
    IsHilbertSchmidt (operatorFourierFirst w A * J - J * operatorFourierFirst w B) ∧
      hilbertSchmidtNorm (operatorFourierFirst w A * J - J * operatorFourierFirst w B) ≤
        (∫ u : ℝ, ‖w u‖) * hilbertSchmidtNorm (A * J - J * B) := by
  let f : ℝ → H →L[ℂ] H := fun u =>
    w u • (waveTaylorFirst A u * J - J * waveTaylorFirst B u)
  have hfe (u : ℝ) : f u =
      (w u • waveTaylorFirst A u) * J - J * (w u • waveTaylorFirst B u) := by
    dsimp only [f]
    rw [smul_sub, ← Algebra.smul_mul_assoc,
      ← Algebra.mul_smul_comm (w u) J (waveTaylorFirst B u)]
  have hfi : Integrable f := by
    have h₁ := (operatorFourierFirst_integrable hw hA).mul_const J
    have h₂ := (operatorFourierFirst_integrable hw hB).const_mul J
    convert h₁.sub h₂ using 1
    exact funext hfe
  let C := hilbertSchmidtNorm (A * J - J * B)
  have hCn : 0 ≤ C := hilbertSchmidtNorm_nonneg _
  have hbound (u : ℝ) : hilbertSchmidtSq (f u) ≤ ENNReal.ofReal ((‖w u‖ * C) ^ 2) := by
    dsimp only [f]
    rw [hilbertSchmidtSq_smul]
    calc
      _ ≤ ENNReal.ofReal (‖w u‖ ^ 2) * hilbertSchmidtSq (A * J - J * B) :=
        mul_le_mul_right (waveTaylorFirst_intertwiner_hilbertSchmidtSq_le hA hB J hC u) _
      _ = _ := by
        rw [← ofReal_hilbertSchmidtNorm_sq hC,
          ← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1
        dsimp only [C]
        ring
  have h := hilbertSchmidt_integral_control hfi (hw.norm.mul_const C)
    (fun u => mul_nonneg (norm_nonneg _) hCn) hbound
  have he : (∫ u : ℝ, f u) =
      operatorFourierFirst w A * J - J * operatorFourierFirst w B := by
    simp_rw [hfe]
    rw [integral_sub ((operatorFourierFirst_integrable hw hA).mul_const J)
      ((operatorFourierFirst_integrable hw hB).const_mul J),
      integral_mul_const_of_integrable (operatorFourierFirst_integrable hw hA),
      integral_const_mul_of_integrable (operatorFourierFirst_integrable hw hB)]
    rfl
  rw [he, integral_mul_const] at h
  exact h

@[simp] theorem operatorFourierFirst_zero (w : ℝ → ℂ) :
    operatorFourierFirst w (0 : H →L[ℂ] H) = 0 := by
  simp [operatorFourierFirst, waveTaylorFirst]

set_option maxHeartbeats 600000 in
theorem operatorFourierFirst_projection_control {w : ℝ → ℂ} (hw : Integrable w)
    {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (P : H →L[ℂ] H)
    (hC : IsHilbertSchmidt (A * P - P * B))
    (hO : IsHilbertSchmidt (A * (1 - P)))
    (hP : IsHilbertSchmidt (B * P - P * B)) :
    IsHilbertSchmidt (operatorFourierFirst w A - operatorFourierFirst w B * P) ∧
      hilbertSchmidtNorm (operatorFourierFirst w A - operatorFourierFirst w B * P) ≤
        (∫ u : ℝ, ‖w u‖) *
          (hilbertSchmidtNorm (A * P - P * B) + hilbertSchmidtNorm (A * (1 - P)) +
            hilbertSchmidtNorm (B * P - P * B)) := by
  have h₁ := operatorFourierFirst_intertwiner_control hw hA hB P hC
  have h₂ := operatorFourierFirst_intertwiner_control hw hA
    (show IsSelfAdjoint (0 : H →L[ℂ] H) from by simp [IsSelfAdjoint])
    (1 - P) (by simpa using hO)
  simp only [operatorFourierFirst_zero, mul_zero, sub_zero] at h₂
  have h₃ := operatorFourierFirst_intertwiner_control hw hB hB P hP
  have he : operatorFourierFirst w A - operatorFourierFirst w B * P =
      (operatorFourierFirst w A * P - P * operatorFourierFirst w B) +
        operatorFourierFirst w A * (1 - P) -
          (operatorFourierFirst w B * P - P * operatorFourierFirst w B) := by
    simp only [mul_sub, mul_one]
    abel
  rw [he]
  refine ⟨(h₁.1.add h₂.1).sub h₃.1, ?_⟩
  calc
    _ ≤ hilbertSchmidtNorm
        ((operatorFourierFirst w A * P - P * operatorFourierFirst w B) +
          operatorFourierFirst w A * (1 - P)) +
            hilbertSchmidtNorm (operatorFourierFirst w B * P - P * operatorFourierFirst w B) :=
      hilbertSchmidtNorm_sub_le (h₁.1.add h₂.1) h₃.1
    _ ≤ (hilbertSchmidtNorm (operatorFourierFirst w A * P - P * operatorFourierFirst w B) +
        hilbertSchmidtNorm (operatorFourierFirst w A * (1 - P))) +
          hilbertSchmidtNorm (operatorFourierFirst w B * P - P * operatorFourierFirst w B) :=
      add_le_add (hilbertSchmidtNorm_add_le h₁.1 h₂.1) le_rfl
    _ ≤ _ := by
      calc
        _ ≤ ((∫ u : ℝ, ‖w u‖) * hilbertSchmidtNorm (A * P - P * B) +
            (∫ u : ℝ, ‖w u‖) * hilbertSchmidtNorm (A * (1 - P))) +
              (∫ u : ℝ, ‖w u‖) * hilbertSchmidtNorm (B * P - P * B) :=
          add_le_add (add_le_add h₁.2 h₂.2) h₃.2
        _ = _ := by ring

end HighDimensionalNeumannPolya
