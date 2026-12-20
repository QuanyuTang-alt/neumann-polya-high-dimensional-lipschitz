module

public import HighDimensionalNeumannPolya.FrameSphereLaw
public import HighDimensionalNeumannPolya.GaussianMoments
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-!
The variance-one-half Gaussian is the pushforward of an independent
product of its actual norm law and normalized spherical area. The proof
uses Haar averaging and rotation invariance, including the origin, and
does not postulate a polar decomposition of the Gaussian.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

def gaussianRadius (d : ℕ) : Measure ℝ :=
  (relativeGaussian d).map norm

instance gaussianRadius_probability (d : ℕ) : IsProbabilityMeasure (gaussianRadius d) := by
  unfold gaussianRadius
  infer_instance

def radiusSpherePoint (z : ℝ × UnitSphere d) : Point d :=
  z.1 • (z.2 : Point d)

theorem continuous_radiusSpherePoint : Continuous (radiusSpherePoint (d := d)) :=
  continuous_fst.smul continuous_snd.subtype_val

theorem integral_frame_radial (hd : 0 < d) (f : Point d → ℝ)
    (hf : Continuous f) (x : Point d) :
    (∫ U, f (frameIsometry U x) ∂frameAverage d) =
      ∫ θ : UnitSphere d, f (‖x‖ • (θ : Point d)) ∂sphereAverage d := by
  let := sphereAverage_probability hd
  by_cases hx : x = 0
  · simp only [hx, map_zero, norm_zero, zero_smul, integral_const,
      probReal_univ, one_smul]
  · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    let θ : UnitSphere d := ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ hn]⟩
    have hxθ : ‖x‖ • (θ : Point d) = x := by
      dsimp only [θ]
      rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
    have he (U : OrthogonalFrame d) :
        frameIsometry U x = ‖x‖ • (frameSphere U θ : Point d) := by
      rw [frameSphere_apply, ← (frameIsometry U).map_smul, hxθ]
    simp_rw [he]
    exact integral_frameSphere_continuous hd
      (fun η => f (‖x‖ • (η : Point d)))
      (hf.comp (continuous_subtype_val.const_smul ‖x‖)) θ

theorem gaussianRadius_product_map :
    Measure.map (Prod.map norm id)
      ((relativeGaussian d).prod (sphereAverage d)) =
        (gaussianRadius d).prod (sphereAverage d) := by
  simpa only [gaussianRadius, Measure.map_id] using
    (Measure.map_prod_map (relativeGaussian d) (sphereAverage d)
      measurable_norm measurable_id).symm

theorem integral_relativeGaussian_rotation (R : Point d ≃ₗᵢ[ℝ] Point d)
    (f : Point d → ℝ) (hf : Continuous f) :
    (∫ x, f (R x) ∂relativeGaussian d) = ∫ x, f x ∂relativeGaussian d := by
  have h := integral_map R.continuous.measurable.aemeasurable
    (hf.aestronglyMeasurable : AEStronglyMeasurable f ((relativeGaussian d).map R))
  rw [relativeGaussian_rotation R] at h
  exact h.symm

theorem gaussianRadius_sphere_law (hd : 0 < d) :
    Measure.map (radiusSpherePoint (d := d))
      ((gaussianRadius d).prod (sphereAverage d)) = relativeGaussian d := by
  let := sphereAverage_probability hd
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let C := ‖f.toBoundedContinuousFunction‖
  have hb (x : Point d) : ‖f x‖ ≤ C :=
    f.toBoundedContinuousFunction.norm_coe_le_norm x
  have hir : Integrable
      (fun z : Point d × UnitSphere d => f (‖z.1‖ • (z.2 : Point d)))
      ((relativeGaussian d).prod (sphereAverage d)) := by
    apply (integrable_const C).mono'
    · exact (f.continuous.comp
        (continuous_fst.norm.smul continuous_snd.subtype_val)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun z => hb _
  have hif : Integrable
      (fun z : Point d × OrthogonalFrame d => f (frameIsometry z.2 z.1))
      ((relativeGaussian d).prod (frameAverage d)) := by
    apply (integrable_const C).mono'
    · exact (f.continuous.comp
        (continuous_snd.subtype_val.clm_apply continuous_fst)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun z => hb _
  rw [← gaussianRadius_product_map, Measure.map_map
    continuous_radiusSpherePoint.measurable (measurable_norm.prodMap measurable_id)]
  rw [integral_map (f := fun x => f x)
    (continuous_radiusSpherePoint.measurable.comp
      (measurable_norm.prodMap measurable_id)).aemeasurable
    (show AEStronglyMeasurable (fun x => f x) _ from f.continuous.aestronglyMeasurable)]
  change (∫ z : Point d × UnitSphere d, f (‖z.1‖ • (z.2 : Point d))
    ∂(relativeGaussian d).prod (sphereAverage d)) = _
  calc
    _ = ∫ x : Point d, ∫ θ : UnitSphere d, f (‖x‖ • (θ : Point d))
        ∂sphereAverage d ∂relativeGaussian d := (integral_integral hir).symm
    _ = ∫ x : Point d, ∫ U, f (frameIsometry U x)
        ∂frameAverage d ∂relativeGaussian d := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x =>
        (integral_frame_radial hd (fun x => f x) f.continuous x).symm
    _ = ∫ U, ∫ x : Point d, f (frameIsometry U x)
        ∂relativeGaussian d ∂frameAverage d := integral_integral_swap hif
    _ = ∫ U : OrthogonalFrame d, ∫ x : Point d, f x
        ∂relativeGaussian d ∂frameAverage d := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun U =>
        integral_relativeGaussian_rotation (frameIsometry U) (fun x => f x) f.continuous
    _ = _ := by simp only [integral_const, probReal_univ, one_smul]

theorem radiusSpherePoint_preserves_gaussian (hd : 0 < d) :
    MeasurePreserving (radiusSpherePoint (d := d))
      ((gaussianRadius d).prod (sphereAverage d)) (relativeGaussian d) :=
  ⟨continuous_radiusSpherePoint.measurable, gaussianRadius_sphere_law hd⟩

end HighDimensionalNeumannPolya
