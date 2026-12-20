module

public import HighDimensionalNeumannPolya.AnalyticCircleResolvent
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
The actual circle operator acts as the identity on eigenvectors inside
the circle, and as zero on eigenvectors outside its closed disk.
-/

@[expose] public noncomputable section

open Set Metric MeasureTheory
open scoped BoundedContinuousFunction

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem circleIntegral_operator_apply {f : ℂ → H →L[ℂ] H}
    {c : ℂ} {R : ℝ} (hf : CircleIntegrable f c R) (v : H) :
    (∮ z in C(c, R), f z) v = ∮ z in C(c, R), f z v := by
  unfold circleIntegral
  rw [ContinuousLinearMap.intervalIntegral_apply hf.out v]
  simp only [smul_apply]

theorem circleResolvent_continuousOn (c : ℂ) (R : ℝ) (A : H →L[ℂ] H)
    (hu : ∀ z ∈ sphere c R, z ∈ resolventSet ℂ A) :
    ContinuousOn (resolvent A) (sphere c R) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have he : (sphere c R).domRestrict (resolvent A) = circleResolvent c R A := by
    funext z
    exact (circleResolvent_apply c R A hu z).symm
  rw [he]
  exact (circleResolvent c R A).continuous

omit [CompleteSpace H] in
theorem resolvent_operator_apply_eigenvector (A : H →L[ℂ] H) (μ z : ℂ) (v : H)
    (hev : A v = μ • v) (hz : z ∈ resolventSet ℂ A) (hne : z - μ ≠ 0) :
    resolvent A z v = (z - μ)⁻¹ • v := by
  have he : (algebraMap ℂ (H →L[ℂ] H) z - A) v = (z - μ) • v := by
    simp only [Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply,
      one_apply_eq_self, hev, sub_smul]
  have h := congrArg (fun B : H →L[ℂ] H => B v)
    (Ring.inverse_mul_cancel _ hz)
  change resolvent A z ((algebraMap ℂ (H →L[ℂ] H) z - A) v) = v at h
  rw [he, map_smul] at h
  calc
    _ = ((z - μ)⁻¹ * (z - μ)) • resolvent A z v := by
      rw [inv_mul_cancel₀ hne, one_smul]
    _ = _ := by rw [mul_smul, h]

omit [CompleteSpace H] in
theorem operatorEigenvector_mem_spectrum (A : H →L[ℂ] H) (μ : ℂ)
    (v : H) (hv : v ≠ 0) (hev : A v = μ • v) : μ ∈ spectrum ℂ A := by
  by_contra hn
  have hu := spectrum.notMem_iff.mp hn
  have hz : (algebraMap ℂ (H →L[ℂ] H) μ - A) v = 0 := by
    simp only [Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply,
      one_apply_eq_self, hev, sub_self]
  have h := congrArg (fun B : H →L[ℂ] H => B v)
    (Ring.inverse_mul_cancel _ hu)
  change Ring.inverse (algebraMap ℂ (H →L[ℂ] H) μ - A)
    ((algebraMap ℂ (H →L[ℂ] H) μ - A) v) = v at h
  rw [hz, map_zero] at h
  exact hv h.symm

theorem rieszCircleOperator_apply_eigenvector (c : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (A : H →L[ℂ] H) (hu : ∀ z ∈ sphere c R, z ∈ resolventSet ℂ A)
    (μ : ℂ) (hμ : μ ∉ sphere c R) (v : H) (hev : A v = μ • v) :
    rieszCircleOperator c hR A v =
      ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
        (∮ z in C(c, R), (z - μ)⁻¹)) • v := by
  rw [rieszCircleOperator_eq_integral c hR A hu, smul_apply,
    circleIntegral_operator_apply ((circleResolvent_continuousOn c R A hu).circleIntegrable hR)]
  have he : (∮ z in C(c, R), resolvent A z v) =
      (∮ z in C(c, R), (z - μ)⁻¹) • v := by
    rw [← circleIntegral.integral_smul_const]
    apply circleIntegral.integral_congr hR
    intro z hz
    change resolvent A z v = (z - μ)⁻¹ • v
    apply resolvent_operator_apply_eigenvector A μ z v hev (hu z hz)
    intro heq
    exact hμ ((sub_eq_zero.mp heq) ▸ hz)
  rw [he, smul_smul]

theorem rieszCircleOperator_apply_inside (c : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (A : H →L[ℂ] H) (hu : ∀ z ∈ sphere c R, z ∈ resolventSet ℂ A)
    (μ : ℂ) (hμ : μ ∈ ball c R) (v : H) (hev : A v = μ • v) :
    rieszCircleOperator c hR A v = v := by
  have hn : μ ∉ sphere c R := by
    intro hs
    exact (ne_of_lt (mem_ball.mp hμ)) (mem_sphere.mp hs)
  rw [rieszCircleOperator_apply_eigenvector c hR A hu μ hn v hev,
    circleIntegral.integral_sub_inv_of_mem_ball hμ,
    inv_mul_cancel₀ (by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero), one_smul]

theorem circleIntegral_sub_inv_outside (c μ : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hμ : μ ∉ closedBall c R) :
    (∮ z in C(c, R), (z - μ)⁻¹) = 0 := by
  have hn : ∀ z ∈ closedBall c R, z - μ ≠ 0 := by
    intro z hz he
    exact hμ ((sub_eq_zero.mp he) ▸ hz)
  apply Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR
    countable_empty
  · exact (continuousOn_id.sub continuousOn_const).inv₀ hn
  · intro z hz
    exact (differentiableAt_id.sub_const μ).inv (hn z (ball_subset_closedBall hz.1))

theorem rieszCircleOperator_apply_outside (c : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (A : H →L[ℂ] H) (hu : ∀ z ∈ sphere c R, z ∈ resolventSet ℂ A)
    (μ : ℂ) (hμ : μ ∉ closedBall c R) (v : H) (hev : A v = μ • v) :
    rieszCircleOperator c hR A v = 0 := by
  have hn : μ ∉ sphere c R := fun hs => hμ (sphere_subset_closedBall hs)
  rw [rieszCircleOperator_apply_eigenvector c hR A hu μ hn v hev,
    circleIntegral_sub_inv_outside c μ hR hμ, mul_zero, zero_smul]

end HighDimensionalNeumannPolya
