module

public import HighDimensionalNeumannPolya.PrincipalTraceLog

/-!
The resolvent-integral logarithm acts on each eigenvector by the
scalar principal logarithm. Positive-resolvent units exclude every
positive real eigenvalue, so the scalar branch is justified.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem relativeResolvent_apply_eigenvector (A : H →L[ℂ] H) (z : ℂ) (v : H)
    (hAv : A v = z • v) (hA : IsUnit (1 - A)) (hz : 1 - z ≠ 0) :
    relativeResolvent A v = (1 - z)⁻¹ • v := by
  have he : (1 - A) v = (1 - z) • v := by
    simp only [sub_apply, one_apply_eq_self, hAv,
      sub_smul, one_smul]
  have h := congrArg (fun B : H →L[ℂ] H => B v) (Ring.inverse_mul_cancel (1 - A) hA)
  change relativeResolvent A ((1 - A) v) = v at h
  rw [he, map_smul] at h
  calc
    _ = ((1 - z)⁻¹ * (1 - z)) • relativeResolvent A v := by
      rw [inv_mul_cancel₀ hz, one_smul]
    _ = _ := by rw [mul_smul, h]

omit [CompleteSpace H] in
theorem eigenvector_noPositiveRealValue_of_positive_resolvents
    (A : H →L[ℂ] H) (z : ℂ) (v : H) (hv : v ≠ 0) (hAv : A v = z • v)
    (hA : ∀ Λ : ℝ, 0 < Λ → IsUnit (1 - (Λ⁻¹ : ℂ) • A)) :
    NoPositiveRealValue z := by
  intro r hr hz
  have hu := hA r hr
  have hCv : (1 - (r⁻¹ : ℂ) • A) v = 0 := by
    simp only [sub_apply, one_apply_eq_self,
      smul_apply, hAv, hz, smul_smul,
      inv_mul_cancel₀ (show (r : ℂ) ≠ 0 by exact_mod_cast hr.ne'), one_smul, sub_self]
  have h := congrArg (fun B : H →L[ℂ] H => B v)
    (Ring.inverse_mul_cancel (1 - (r⁻¹ : ℂ) • A) hu)
  change Ring.inverse (1 - (r⁻¹ : ℂ) • A) ((1 - (r⁻¹ : ℂ) • A) v) = v at h
  rw [hCv, map_zero] at h
  exact hv h.symm

namespace TraceOperator

set_option maxHeartbeats 800000 in
theorem logOneSub_apply_eigenvector (A : TraceOperator H H) (z : ℂ) (v : H)
    (hAv : A.operator v = z • v) (hz : NoPositiveRealValue z)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) • A.operator)) :
    (logOneSub A).operator v = Complex.log (1 - z) • v := by
  have hint := logOneSubIntegrand_intervalIntegrable A hA
  have hintOp : IntervalIntegrable
      (fun s : ℝ => relativeResolvent ((s : ℂ) • A.operator) * A.operator) volume 0 1 := by
    constructor
    · change Integrable
        (fun s : ℝ => relativeResolvent ((s : ℂ) • A.operator) * A.operator)
        (volume.restrict (Ioc 0 1))
      simpa only [inclusion_apply, logOneSubIntegrand_operator] using
        (inclusion (H := H) (K := H)).integrable_comp hint.1
    · change Integrable
        (fun s : ℝ => relativeResolvent ((s : ℂ) • A.operator) * A.operator)
        (volume.restrict (Ioc 1 0))
      simpa only [inclusion_apply, logOneSubIntegrand_operator] using
        (inclusion (H := H) (K := H)).integrable_comp hint.2
  have heval := (ContinuousLinearMap.apply ℂ H v).intervalIntegral_comp_comm hintOp
  have hact (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      (relativeResolvent ((s : ℂ) • A.operator) * A.operator) v =
        (z * (1 - (s : ℂ) * z)⁻¹) • v := by
    have hden := Complex.slitPlane_ne_zero (one_sub_scalar_mem_slitPlane hz hs.1)
    have hr := relativeResolvent_apply_eigenvector ((s : ℂ) • A.operator)
      ((s : ℂ) * z) v
      (by simp only [smul_apply, hAv, smul_smul]) (hA s hs) hden
    change relativeResolvent ((s : ℂ) • A.operator) (A.operator v) = _
    rw [hAv, map_smul, hr, smul_smul]
  rw [logOneSub_operator A hA, neg_apply]
  calc
    _ = -(∫ s : ℝ in 0..1,
        (relativeResolvent ((s : ℂ) • A.operator) * A.operator) v) :=
      congrArg (fun w : H => -w) heval.symm
    _ = -(∫ s : ℝ in 0..1, (z * (1 - (s : ℂ) * z)⁻¹) • v) := by
      congr 1
      apply intervalIntegral.integral_congr
      intro s hs
      exact hact s ((uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)) ▸ hs)
    _ = -(∫ s : ℝ in 0..1, z * (1 - (s : ℂ) * z)⁻¹) • v := by
      rw [intervalIntegral.integral_smul_const, neg_smul]
    _ = _ := by rw [← scalarPrincipalLog_eq_resolvent_integral hz]

end TraceOperator

end HighDimensionalNeumannPolya
