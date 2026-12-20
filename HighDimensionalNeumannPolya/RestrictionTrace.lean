module

public import HighDimensionalNeumannPolya.FrequencyPlane

/-!
Finite orthonormal trace estimates for the genuine Fourier restriction.
No abstract operator norm or trace bound is supplied as a hypothesis.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace FourierTransform
open scoped FourierTransform ENNReal NNReal InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya

theorem integral_L2_norm_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f : Lp ℂ 2 μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  have h : RCLike.re ⟪f, f⟫_ℂ = ‖f‖ ^ 2 :=
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) f).symm
  rw [L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)] at h
  simpa only [inner_self_eq_norm_sq_to_K, RCLike.re_ofReal_pow] using h

namespace ComplexNeumann

open NeumannProduct (Point)

variable {d : ℕ}

theorem coefficientRestriction_integral_coeFn (Ω : Opens (Point d)) (R : ℝ≥0)
    (f : frequencySpace (d := d) R) :
    coefficientRestriction Ω R f =ᵐ[volume.restrict (Ω : Set (Point d))]
      𝓕⁻ (f.val : Point d → ℂ) :=
  (fourierRestriction_coeFn Ω f.val).trans
    (ae_restrict_of_ae (inverseFourierL2_ae_eq_integral f.val
      (frequency_integrable (frequencySpace_hasSupport f))))

theorem integrable_restriction_sq (Ω : Opens (Point d)) (R : ℝ≥0)
    (f : frequencySpace (d := d) R) :
    Integrable (fun x => ‖𝓕⁻ (f.val : Point d → ℂ) x‖ ^ 2)
      (volume.restrict (Ω : Set (Point d))) := by
  have hi := (memLp_two_iff_integrable_sq_norm
    (Lp.aestronglyMeasurable (coefficientRestriction Ω R f))).mp
      (Lp.memLp (coefficientRestriction Ω R f))
  apply hi.congr
  exact (coefficientRestriction_integral_coeFn Ω R f).fun_comp (fun z : ℂ => ‖z‖ ^ 2)

theorem norm_restriction_sq (Ω : Opens (Point d)) (R : ℝ≥0)
    (f : frequencySpace (d := d) R) :
    ‖coefficientRestriction Ω R f‖ ^ 2 =
      ∫ x in (Ω : Set (Point d)), ‖𝓕⁻ (f.val : Point d → ℂ) x‖ ^ 2 := by
  rw [← integral_L2_norm_sq (coefficientRestriction Ω R f)]
  apply integral_congr_ae
  exact (coefficientRestriction_integral_coeFn Ω R f).fun_comp (fun z : ℂ => ‖z‖ ^ 2)

theorem finite_restriction_trace_le {ι : Type*}
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (R : ℝ≥0) (e : ι → frequencySpace (d := d) R) (he : Orthonormal ℂ e)
    (s : Finset ι) :
    ∑ i ∈ s, ‖coefficientRestriction Ω R (e i)‖ ^ 2 ≤
      volume.real (Ω : Set (Point d)) *
        volume.real (Metric.closedBall (0 : Point d) R) := by
  simp_rw [norm_restriction_sq]
  rw [← integral_finsetSum s (fun i _ => integrable_restriction_sq Ω R (e i))]
  calc
    _ ≤ ∫ x in (Ω : Set (Point d)),
        volume.real (Metric.closedBall (0 : Point d) R) := by
      apply integral_mono_ae
        (integrable_finsetSum s (fun i _ => integrable_restriction_sq Ω R (e i)))
        (integrableOn_const hfinite.ne)
      exact Filter.Eventually.of_forall fun x => finite_inverseFourier_bessel R e he s x
    _ = _ := by simp [mul_comm]

theorem finite_gram_trace_le {ι : Type*}
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (R : ℝ≥0) (e : ι → frequencySpace (d := d) R) (he : Orthonormal ℂ e)
    (s : Finset ι) :
    ∑ i ∈ s, (⟪e i, FrozenTrial.gram (coefficientRestriction Ω R) (e i)⟫_ℂ).re ≤
      volume.real (Ω : Set (Point d)) *
        volume.real (Metric.closedBall (0 : Point d) R) := by
  have h : ∀ f : frequencySpace (d := d) R,
      (⟪f, FrozenTrial.gram (coefficientRestriction Ω R) f⟫_ℂ).re =
        ‖coefficientRestriction Ω R f‖ ^ 2 := by
    intro f
    change (⟪f, (coefficientRestriction Ω R).adjoint
      (coefficientRestriction Ω R f)⟫_ℂ).re = _
    have hi := ContinuousLinearMap.adjoint_inner_right (coefficientRestriction Ω R)
      f (coefficientRestriction Ω R f)
    exact (congrArg Complex.re hi).trans
      (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  simp_rw [h]
  exact finite_restriction_trace_le Ω hfinite R e he s

end ComplexNeumann

end HighDimensionalNeumannPolya
