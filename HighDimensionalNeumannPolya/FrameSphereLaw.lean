module

public import HighDimensionalNeumannPolya.OrthogonalFrame
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
The orbit of every unit vector under Haar orthogonal frames has exactly
the normalized Euclidean sphere law. This identifies frame averages
with the geometric sphere averages used in radial coupling.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

theorem integral_frameSphere_independent (f : UnitSphere d → ℝ)
    (θ η : UnitSphere d) :
    (∫ U, f (frameSphere U θ) ∂frameAverage d) =
      ∫ U, f (frameSphere U η) ∂frameAverage d := by
  let R : Point d ≃ₗᵢ[ℝ] Point d :=
    (ℝ ∙ ((θ : Point d) - (η : Point d)))ᗮ.reflection
  have hR : R θ = η := Submodule.reflection_sub
    ((mem_sphere_zero_iff_norm.mp θ.property).trans
      (mem_sphere_zero_iff_norm.mp η.property).symm)
  let V : OrthogonalFrame d := Unitary.linearIsometryEquiv.symm R
  have he (U : OrthogonalFrame d) : frameSphere (U * V) θ = frameSphere U η := by
    apply Subtype.ext
    change frameIsometry U (frameIsometry V θ) = frameIsometry U η
    have hV : frameIsometry V = R := Unitary.linearIsometryEquiv.apply_symm_apply R
    rw [hV, hR]
  have h := integral_frame_right (fun U => f (frameSphere U θ)) V
  simp_rw [he] at h
  exact h.symm

theorem integral_frameSphere_continuous (hd : 0 < d)
    (f : UnitSphere d → ℝ) (hf : Continuous f) (θ : UnitSphere d) :
    (∫ U, f (frameSphere U θ) ∂frameAverage d) =
      ∫ η, f η ∂sphereAverage d := by
  let := sphereAverage_probability hd
  have hi : Integrable
      (fun z : OrthogonalFrame d × UnitSphere d => f (frameSphere z.1 z.2))
      ((frameAverage d).prod (sphereAverage d)) :=
    (hf.comp continuous_frameSphere_joint).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ η : UnitSphere d, ∫ U, f (frameSphere U η)
        ∂frameAverage d ∂sphereAverage d := by
      simp_rw [← integral_frameSphere_independent f θ]
      simp only [integral_const, probReal_univ, one_smul]
    _ = ∫ U, ∫ η : UnitSphere d, f (frameSphere U η)
        ∂sphereAverage d ∂frameAverage d :=
      (integral_integral_swap hi).symm
    _ = ∫ U : OrthogonalFrame d, ∫ η : UnitSphere d, f η
        ∂sphereAverage d ∂frameAverage d := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun U =>
        (sphereRotation_preserves_average (frameIsometry U)).integral_comp
          (sphereRotation (frameIsometry U)).measurableEmbedding f
    _ = _ := by simp only [integral_const, probReal_univ, one_smul]

theorem frameSphere_preserves_average (hd : 0 < d) (θ : UnitSphere d) :
    MeasurePreserving (fun U => frameSphere U θ) (frameAverage d) (sphereAverage d) := by
  refine ⟨(continuous_frameSphere θ).measurable, ?_⟩
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  rw [integral_map (f := fun η => f η)
    (continuous_frameSphere θ).measurable.aemeasurable
    (show AEStronglyMeasurable (fun η => f η) _ from
      f.continuous.aestronglyMeasurable)]
  exact integral_frameSphere_continuous hd f f.continuous θ

theorem integral_frameSphere (hd : 0 < d) (θ : UnitSphere d)
    (f : UnitSphere d → ℝ) (hf : AEStronglyMeasurable f (sphereAverage d)) :
    (∫ U, f (frameSphere U θ) ∂frameAverage d) =
      ∫ η, f η ∂sphereAverage d := by
  have h := frameSphere_preserves_average hd θ
  have hf' : AEStronglyMeasurable f ((frameAverage d).map (fun U => frameSphere U θ)) :=
    h.map_eq.symm ▸ hf
  calc
    _ = ∫ η, f η ∂(frameAverage d).map (fun U => frameSphere U θ) :=
      (integral_map h.measurable.aemeasurable hf').symm
    _ = _ := by rw [h.map_eq]

end HighDimensionalNeumannPolya
