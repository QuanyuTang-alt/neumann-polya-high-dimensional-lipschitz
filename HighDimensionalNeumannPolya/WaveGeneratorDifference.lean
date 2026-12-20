module

public import HighDimensionalNeumannPolya.WavePerturbationDifference

/-!
Continuity of the quadratic nuclear remainder in its free generator.
The perturbation is held fixed. A telescope of its three unitary
factors costs only the operator norm of the generator difference.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

def nuclearSandwich (E : H →L[ℂ] H) (hE : IsHilbertSchmidt E)
    (L W R : H →L[ℂ] H) : TraceOperator H H :=
  TraceOperator.compRight R (TraceOperator.compLeft L (hilbertSchmidtSandwich hE hE W))

theorem nuclearSandwich_norm_le (E : H →L[ℂ] H) (hE : IsHilbertSchmidt E)
    (L W R : H →L[ℂ] H) :
    ‖nuclearSandwich E hE L W R‖ ≤
      ‖R‖ * ‖L‖ * ‖W‖ * hilbertSchmidtNorm E ^ 2 := by
  apply (traceNorm_comp_right_le
    (TraceOperator.compLeft L (hilbertSchmidtSandwich hE hE W)).traceClass R).trans
  change ‖R‖ * ‖TraceOperator.compLeft L (hilbertSchmidtSandwich hE hE W)‖ ≤ _
  calc
    _ ≤ ‖R‖ * (‖L‖ * ‖hilbertSchmidtSandwich hE hE W‖) :=
      mul_le_mul_of_nonneg_left (traceNorm_comp_left_le
        (hilbertSchmidtSandwich hE hE W).traceClass L) (norm_nonneg _)
    _ ≤ ‖R‖ * (‖L‖ * (‖W‖ * hilbertSchmidtNorm E * hilbertSchmidtNorm E)) := by
      gcongr
      exact norm_hilbertSchmidtSandwich_le hE hE W
    _ = _ := by ring

theorem nuclearSandwich_sub (E : H →L[ℂ] H) (hE : IsHilbertSchmidt E)
    (L W R L' W' R' : H →L[ℂ] H) :
    nuclearSandwich E hE L' W' R' - nuclearSandwich E hE L W R =
      nuclearSandwich E hE (L' - L) W' R' +
        nuclearSandwich E hE L (W' - W) R' +
        nuclearSandwich E hE L W (R' - R) := by
  apply TraceOperator.ext
  simp only [nuclearSandwich, TraceOperator.operator_sub, TraceOperator.operator_add,
    TraceOperator.compRight_operator, TraceOperator.compLeft_operator,
    hilbertSchmidtSandwich_operator, ← ContinuousLinearMap.mul_def]
  noncomm_ring

theorem nuclearSandwich_sub_norm_le (E : H →L[ℂ] H) (hE : IsHilbertSchmidt E)
    {L W R L' W' R' : H →L[ℂ] H}
    (hL : ‖L‖ ≤ 1) (hW : ‖W‖ ≤ 1) (hW' : ‖W'‖ ≤ 1) (hR' : ‖R'‖ ≤ 1) :
    ‖nuclearSandwich E hE L' W' R' - nuclearSandwich E hE L W R‖ ≤
      (‖L' - L‖ + ‖W' - W‖ + ‖R' - R‖) * hilbertSchmidtNorm E ^ 2 := by
  rw [nuclearSandwich_sub]
  apply (norm_add_le
    (nuclearSandwich E hE (L' - L) W' R' + nuclearSandwich E hE L (W' - W) R')
    (nuclearSandwich E hE L W (R' - R))).trans
  apply (add_le_add (norm_add_le
    (nuclearSandwich E hE (L' - L) W' R')
    (nuclearSandwich E hE L (W' - W) R')) le_rfl).trans
  apply (add_le_add (add_le_add
    (nuclearSandwich_norm_le E hE (L' - L) W' R')
    (nuclearSandwich_norm_le E hE L (W' - W) R'))
    (nuclearSandwich_norm_le E hE L W (R' - R))).trans
  calc
    _ ≤ 1 * ‖L' - L‖ * 1 * hilbertSchmidtNorm E ^ 2 +
        1 * 1 * ‖W' - W‖ * hilbertSchmidtNorm E ^ 2 +
        ‖R' - R‖ * 1 * 1 * hilbertSchmidtNorm E ^ 2 := by gcongr
    _ = _ := by ring

theorem waveSecondIntegrand_sub_generators_norm_le {A B E : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hSAE : IsSelfAdjoint E)
    (hE : IsHilbertSchmidt E) (u : ℝ) {r s : ℝ}
    (hr : r ∈ Ioc (0 : ℝ) 1) (hs : s ∈ Ioc (0 : ℝ) 1) :
    ‖waveSecondIntegrand B E hE u r s - waveSecondIntegrand A E hE u r s‖ ≤
      |u| * ‖B - A‖ * hilbertSchmidtNorm E ^ 2 := by
  have hsum : B + E - (A + E) = B - A := by abel
  have htime₁ : |(1 - s) * (1 - r) * u| = (1 - s) * (1 - r) * |u| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2),
      abs_of_nonneg (sub_nonneg.mpr hr.2)]
  have htime₂ : |s * (1 - r) * u| = s * (1 - r) * |u| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hs.1.le,
      abs_of_nonneg (sub_nonneg.mpr hr.2)]
  have htime₃ : |r * u| = r * |u| := by rw [abs_mul, abs_of_nonneg hr.1.le]
  have h₁ := norm_operatorWave_sub_le (hA.add hSAE) (hB.add hSAE)
    ((1 - s) * (1 - r) * u)
  rw [hsum, htime₁] at h₁
  have h₂ := norm_operatorWave_sub_le hA hB (s * (1 - r) * u)
  rw [htime₂] at h₂
  have h₃ := norm_operatorWave_sub_le hA hB (r * u)
  rw [htime₃] at h₃
  change ‖nuclearSandwich E hE
    (operatorWave (B + E) ((1 - s) * (1 - r) * u))
    (operatorWave B (s * (1 - r) * u)) (operatorWave B (r * u)) -
    nuclearSandwich E hE
    (operatorWave (A + E) ((1 - s) * (1 - r) * u))
    (operatorWave A (s * (1 - r) * u)) (operatorWave A (r * u))‖ ≤ _
  apply (nuclearSandwich_sub_norm_le E hE
    (norm_operatorWave_le (hA.add hSAE) _) (norm_operatorWave_le hA _)
    (norm_operatorWave_le hB _) (norm_operatorWave_le hB _)).trans
  calc
    _ ≤ ((1 - s) * (1 - r) * |u| * ‖B - A‖ +
        s * (1 - r) * |u| * ‖B - A‖ + r * |u| * ‖B - A‖) *
          hilbertSchmidtNorm E ^ 2 := by gcongr
    _ = _ := by ring

theorem waveSecondInner_sub_generators_norm_le {A B E : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hSAE : IsSelfAdjoint E)
    (hE : IsHilbertSchmidt E) (u : ℝ) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    ‖waveSecondInner B E hE u r - waveSecondInner A E hE u r‖ ≤
      |u| * ‖B - A‖ * hilbertSchmidtNorm E ^ 2 := by
  have hmap : Continuous (fun s : ℝ => (r, s)) :=
    continuous_const.prodMk continuous_id
  have hc (D : H →L[ℂ] H) : Continuous (fun s : ℝ => waveSecondIntegrand D E hE u r s) := by
    convert (waveSecondIntegrand_continuous (H := H) D E hE u).comp hmap using 1
    rfl
  rw [waveSecondInner, waveSecondInner,
    ← intervalIntegral.integral_sub
      (f := fun s : ℝ => waveSecondIntegrand B E hE u r s)
      (g := fun s : ℝ => waveSecondIntegrand A E hE u r s)
      ((hc B).intervalIntegrable 0 1)
      ((hc A).intervalIntegrable 0 1)]
  simpa only [sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (fun s hs => waveSecondIntegrand_sub_generators_norm_le hA hB hSAE hE u hr
        (by simpa only [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hs))

theorem waveSecondNormalized_sub_generators_norm_le {A B E : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hSAE : IsSelfAdjoint E)
    (hE : IsHilbertSchmidt E) (u : ℝ) :
    ‖waveSecondNormalized B E hE u - waveSecondNormalized A E hE u‖ ≤
      |u| * ‖B - A‖ * hilbertSchmidtNorm E ^ 2 / 2 := by
  have hc (D : H →L[ℂ] H) : Continuous (fun r : ℝ =>
      ((1 - r : ℝ) : ℂ) • waveSecondInner D E hE u r) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul
      (waveSecondInner_continuous D E hE u)
  rw [waveSecondNormalized, waveSecondNormalized,
    ← intervalIntegral.integral_sub
      (f := fun r : ℝ => ((1 - r : ℝ) : ℂ) • waveSecondInner B E hE u r)
      (g := fun r : ℝ => ((1 - r : ℝ) : ℂ) • waveSecondInner A E hE u r)
      ((hc B).intervalIntegrable 0 1)
      ((hc A).intervalIntegrable 0 1)]
  simp_rw [← smul_sub]
  have hi := intervalIntegral.norm_integral_le_of_norm_le
    (a := 0) (b := 1) (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    (f := fun r : ℝ => ((1 - r : ℝ) : ℂ) •
      (waveSecondInner B E hE u r - waveSecondInner A E hE u r))
    (g := fun r : ℝ => (1 - r) * (|u| * ‖B - A‖ * hilbertSchmidtNorm E ^ 2))
    (Filter.Eventually.of_forall (fun r hr => by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hr.2)]
      exact mul_le_mul_of_nonneg_left
        (waveSecondInner_sub_generators_norm_le hA hB hSAE hE u hr)
        (sub_nonneg.mpr hr.2)))
    (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1)
  convert hi using 1
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun r : ℝ => r)
      intervalIntegrable_const (continuous_id.intervalIntegrable 0 1),
    intervalIntegral.integral_const, integral_id]
  norm_num
  ring

theorem weightedWaveRemainder_sub_generators_norm_le {w : ℝ → ℂ} (hw : Integrable w)
    (huw : Integrable (fun u => ‖w u‖ * |u|))
    {A B E : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hSAE : IsSelfAdjoint E) (hE : IsHilbertSchmidt E) :
    ‖weightedWaveRemainder w B E hE - weightedWaveRemainder w A E hE‖ ≤
      (∫ u, ‖w u‖ * |u|) * ‖B - A‖ * hilbertSchmidtNorm E ^ 2 / 2 := by
  rw [weightedWaveRemainder, weightedWaveRemainder,
    ← integral_sub (weightedWaveRemainder_integrable hw hB hSAE hE)
      (weightedWaveRemainder_integrable hw hA hSAE hE)]
  simp_rw [← smul_sub]
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ u, (‖w u‖ * |u|) * (‖B - A‖ * hilbertSchmidtNorm E ^ 2 / 2) := by
      apply integral_mono
        (by simpa only [Pi.sub_apply, ← smul_sub] using
          ((weightedWaveRemainder_integrable hw hB hSAE hE).sub
            (weightedWaveRemainder_integrable hw hA hSAE hE)).norm)
        (huw.mul_const _)
      intro u
      dsimp only
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left
        (waveSecondNormalized_sub_generators_norm_le hA hB hSAE hE u)
        (norm_nonneg _)).trans_eq (by ring)
    _ = _ := by rw [integral_mul_const]; ring

end HighDimensionalNeumannPolya
