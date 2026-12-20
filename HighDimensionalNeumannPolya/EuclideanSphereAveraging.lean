module

public import HighDimensionalNeumannPolya.FrameSphereLaw

/-!
Exact Euclidean integration by Haar averaging for measurable integrable
functions. The sphere law is the actual normalized Euclidean area law.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

theorem integral_frame_radial_measurable (hd : 0 < d) (f : Point d → ℝ)
    (hf : Measurable f) (x : Point d) :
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
    exact integral_frameSphere hd θ
      (fun η => f (‖x‖ • (η : Point d)))
      ((hf.comp (continuous_subtype_val.const_smul ‖x‖).measurable).aestronglyMeasurable)

theorem integrable_frame_euclidean (f : Point d → ℝ) (hf : Measurable f)
    (hi : Integrable f) :
    Integrable (fun z : OrthogonalFrame d × Point d => f (frameIsometry z.1 z.2))
      ((frameAverage d).prod volume) := by
  have hm : AEStronglyMeasurable
      (fun z : OrthogonalFrame d × Point d => f (frameIsometry z.1 z.2))
      ((frameAverage d).prod volume) :=
    (hf.comp (continuous_fst.subtype_val.clm_apply continuous_snd).measurable).aestronglyMeasurable
  refine (integrable_prod_iff hm).mpr ⟨?_, ?_⟩
  · exact Filter.Eventually.of_forall fun U =>
      (frameIsometry U).measurePreserving.integrable_comp_emb
        (frameIsometry U).toHomeomorph.measurableEmbedding |>.mpr hi
  · have he (U : OrthogonalFrame d) :
        (∫ x : Point d, ‖f (frameIsometry U x)‖) = ∫ x : Point d, ‖f x‖ :=
      (frameIsometry U).measurePreserving.integral_comp
        (frameIsometry U).toHomeomorph.measurableEmbedding (fun x => ‖f x‖)
    simp_rw [he]
    exact integrable_const _

theorem integral_euclidean_sphereAverage (hd : 0 < d) (f : Point d → ℝ)
    (hf : Measurable f) (hi : Integrable f) :
    (∫ x : Point d, f x) =
      ∫ x : Point d, ∫ θ : UnitSphere d,
        f (‖x‖ • (θ : Point d)) ∂sphereAverage d := by
  have hj := integrable_frame_euclidean f hf hi
  calc
    _ = ∫ _U : OrthogonalFrame d, (∫ x : Point d, f x) ∂frameAverage d := by
      simp only [integral_const, probReal_univ, one_smul]
    _ = ∫ U : OrthogonalFrame d, (∫ x : Point d,
        f (frameIsometry U x)) ∂frameAverage d := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun U =>
        ((frameIsometry U).measurePreserving.integral_comp
          (frameIsometry U).toHomeomorph.measurableEmbedding f).symm
    _ = ∫ x : Point d, ∫ U, f (frameIsometry U x) ∂frameAverage d :=
      integral_integral_swap hj
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x =>
        integral_frame_radial_measurable hd f hf x

end HighDimensionalNeumannPolya
