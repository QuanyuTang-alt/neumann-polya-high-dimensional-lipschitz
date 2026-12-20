module

public import HighDimensionalNeumannPolya.WaveExteriorTrace
public import HighDimensionalNeumannPolya.SmoothRelativeCornerTrace

/-!
Smooth trace Taylor estimates with an arbitrary Hilbert--Schmidt
exterior intertwiner. The final bound is quadratic in its relative
defect and independent of both generator norms. The smooth test may
be constant at infinity; its derivative is compactly supported.
-/

@[expose] public noncomputable section

open MeasureTheory TopologicalSpace
open scoped ContDiff

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

def waveExteriorTaylorBound (A b J : H →L[ℂ] H)
    (hJ : IsHilbertSchmidt J) (hC : IsHilbertSchmidt (A * J - J * b)) : ℝ :=
  ‖hilbertSchmidtSandwich hJ.adjoint hJ‖ * (‖A‖ ^ 2 / 2) +
    (‖b‖ ^ 2 / 2) * ‖hilbertSchmidtSandwich hJ.adjoint hJ 1‖ +
    ‖b‖ * ‖hilbertSchmidtSandwich hJ.adjoint hC 1‖

theorem waveExteriorTaylor_norm_le {A b : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hb : IsSelfAdjoint b) (J : H →L[ℂ] H)
    (hJ : IsHilbertSchmidt J) (hC : IsHilbertSchmidt (A * J - J * b)) (u : ℝ) :
    ‖waveExteriorTaylor A b J hJ hC u‖ ≤ waveExteriorTaylorBound A b J hJ hC := by
  unfold waveExteriorTaylor waveExteriorTaylorBound
  apply ((norm_sub_le _ _).trans
    (add_le_add (norm_sub_le _ _) le_rfl)).trans
  apply add_le_add
  · apply add_le_add
    · exact ((hilbertSchmidtSandwich hJ.adjoint hJ).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (waveTaylorSecond_norm_le hA u) (norm_nonneg _))
    · exact (traceNorm_comp_right_le (hilbertSchmidtSandwich hJ.adjoint hJ 1).traceClass _).trans
        (mul_le_mul_of_nonneg_right (waveTaylorSecond_norm_le hb u) ENNReal.toReal_nonneg)
  · exact (traceNorm_comp_right_le (hilbertSchmidtSandwich hJ.adjoint hC 1).traceClass _).trans
      (mul_le_mul_of_nonneg_right (waveTaylorFirst_norm_le hb u) ENNReal.toReal_nonneg)

def fourierExteriorTaylor (w : ℝ → ℂ) (A b J : H →L[ℂ] H)
    (hJ : IsHilbertSchmidt J) (hC : IsHilbertSchmidt (A * J - J * b)) : TraceOperator H H :=
  ∫ u, w u • waveExteriorTaylor A b J hJ hC u

theorem fourierExteriorTaylor_integrable {w : ℝ → ℂ} (hw : Integrable w)
    {A b : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hb : IsSelfAdjoint b) (J : H →L[ℂ] H)
    (hJ : IsHilbertSchmidt J) (hC : IsHilbertSchmidt (A * J - J * b)) :
    Integrable (fun u => w u • waveExteriorTaylor A b J hJ hC u) := by
  apply (hw.norm.mul_const (waveExteriorTaylorBound A b J hJ hC)).mono'
  · exact hw.aestronglyMeasurable.smul
      (waveExteriorTaylor_continuous A b J hJ hC).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun u => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (waveExteriorTaylor_norm_le hA hb J hJ hC u)
      (norm_nonneg _)

theorem fourierExteriorTaylor_operator {w : ℝ → ℂ} (hw : Integrable w)
    {A b : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hb : IsSelfAdjoint b) (J : H →L[ℂ] H)
    (hJ : IsHilbertSchmidt J) (hC : IsHilbertSchmidt (A * J - J * b)) :
    (fourierExteriorTaylor w A b J hJ hC).operator =
      J.adjoint * operatorFourierTest w A * J -
        J.adjoint * J * operatorFourierTest w b -
        J.adjoint * (A * J - J * b) * operatorFourierFirst w b := by
  rw [fourierExteriorTaylor, TraceOperator.operator_integral
    (fourierExteriorTaylor_integrable hw hA hb J hJ hC)]
  simp_rw [TraceOperator.operator_smul, waveExteriorTaylor_operator]
  have hs (u : ℝ) (X : H →L[ℂ] H) :
      w u • (J.adjoint * X * J) = J.adjoint * (w u • X) * J := by
    rw [← Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm]
  simp_rw [smul_sub, hs, ← Algebra.mul_smul_comm]
  have h₁ := ((operatorFourierTest_integrable hw hA).const_mul J.adjoint).mul_const J
  have h₂ := (operatorFourierTest_integrable hw hb).const_mul (J.adjoint * J)
  have h₃ := (operatorFourierFirst_integrable hw hb).const_mul (J.adjoint * (A * J - J * b))
  rw [integral_sub
    (f := fun u : ℝ => J.adjoint * (w u • waveTaylorSecond A u) * J -
      J.adjoint * J * (w u • waveTaylorSecond b u))
    (g := fun u : ℝ => J.adjoint * (A * J - J * b) * (w u • waveTaylorFirst b u))
    (h₁.sub h₂) h₃,
    integral_sub (f := fun u : ℝ => J.adjoint * (w u • waveTaylorSecond A u) * J)
      (g := fun u : ℝ => J.adjoint * J * (w u • waveTaylorSecond b u)) h₁ h₂]
  rw [integral_mul_const_of_integrable ((operatorFourierTest_integrable hw hA).const_mul J.adjoint),
    integral_const_mul_of_integrable (operatorFourierTest_integrable hw hA),
    integral_const_mul_of_integrable (operatorFourierTest_integrable hw hb),
    integral_const_mul_of_integrable (operatorFourierFirst_integrable hw hb)]
  rfl

theorem fourierExteriorTaylor_trace_norm_le {w : ℝ → ℂ} (hw : Integrable w)
    {A b : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hb : IsSelfAdjoint b) (J : H →L[ℂ] H)
    (hJ : IsHilbertSchmidt J) (hC : IsHilbertSchmidt (A * J - J * b)) :
    ‖TraceOperator.trace (fourierExteriorTaylor w A b J hJ hC)‖ ≤
      (∫ u : ℝ, ‖w u‖) * hilbertSchmidtNorm (A * J - J * b) ^ 2 / 2 := by
  have hi := fourierExteriorTaylor_integrable hw hA hb J hJ hC
  rw [fourierExteriorTaylor,
    show TraceOperator.trace (∫ u, w u • waveExteriorTaylor A b J hJ hC u) =
      ∫ u, TraceOperator.trace (w u • waveExteriorTaylor A b J hJ hC u) from
        ((TraceOperator.trace (H := H)).integral_comp_comm hi).symm]
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ u, ‖w u‖ * (hilbertSchmidtNorm (A * J - J * b) ^ 2 / 2) := by
      apply integral_mono_ae (((TraceOperator.trace (H := H)).integrable_comp hi).norm)
        (hw.norm.mul_const _)
      have hne : ∀ᵐ u : ℝ, u ≠ 0 := ae_iff.mpr (by simp)
      filter_upwards [hne] with u hu
      rw [map_smul, smul_eq_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (waveExteriorTaylor_trace_norm_le hA hb J hJ hC hu)
        (norm_nonneg _)
    _ = _ := by rw [integral_mul_const]; ring

theorem smoothExteriorTaylor_trace_bound {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0)
    {A b J : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hb : IsSelfAdjoint b)
    (hJ : IsHilbertSchmidt J) :
    IsTraceClass (J.adjoint * cfc (fun z : ℂ => f z.re) A * J) ∧
      IsTraceClass (J.adjoint * J * cfc (fun z : ℂ => f z.re) b) ∧
      IsTraceClass (J.adjoint * (A * J - J * b) * cfc (fun z : ℂ => deriv f z.re) b) ∧
      ‖operatorTrace (J.adjoint * cfc (fun z : ℂ => f z.re) A * J -
          J.adjoint * J * cfc (fun z : ℂ => f z.re) b -
          J.adjoint * (A * J - J * b) * cfc (fun z : ℂ => deriv f z.re) b)‖ ≤
        smoothTraceFourierConstant f * hilbertSchmidtNorm (A * J - J * b) ^ 2 / 2 := by
  have hC : IsHilbertSchmidt (A * J - J * b) := (hJ.comp_left A).sub (hJ.comp_right b)
  refine ⟨hilbertSchmidt_mul_isTraceClass
    (hJ.adjoint.comp_right (cfc (fun z : ℂ => f z.re) A)) hJ,
    (hilbertSchmidt_mul_isTraceClass hJ.adjoint hJ).comp_right _,
    (hilbertSchmidt_mul_isTraceClass hJ.adjoint hC).comp_right _, ?_⟩
  have he := fourierExteriorTaylor_operator (smoothTestFourierWeight_integrable hf hcomp)
    hA hb J hJ hC
  rw [operatorFourierTest_eq_smooth hf hcomp hf₀ hf' hA,
    operatorFourierTest_eq_smooth hf hcomp hf₀ hf' hb,
    operatorFourierFirst_eq_smooth_derivative hf hcomp hf' hb] at he
  rw [← he]
  have h := fourierExteriorTaylor_trace_norm_le
    (smoothTestFourierWeight_integrable hf hcomp) hA hb J hJ hC
  rw [smoothTestFourierWeight_norm_integral hf hcomp] at h
  exact h

end HighDimensionalNeumannPolya
