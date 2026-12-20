module

public import HighDimensionalNeumannPolya.RadialIntegration
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
The directional second moment of a radial Euclidean integral is exactly
`1 / d` of its full squared-radius moment. Rotational invariance is
proved on actual Euclidean volume, with no probabilistic substitute.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

theorem integral_radial_inner_unit_eq (f : ℝ → ℝ) (u v : Point d)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (∫ ξ : Point d, ⟪ξ, u⟫_ℝ ^ 2 * f ‖ξ‖) =
      ∫ ξ : Point d, ⟪ξ, v⟫_ℝ ^ 2 * f ‖ξ‖ := by
  let R : Point d ≃ₗᵢ[ℝ] Point d := (ℝ ∙ (u - v))ᗮ.reflection
  have hR : R u = v := Submodule.reflection_sub (hu.trans hv.symm)
  have h := integral_comp R (fun ξ : Point d => ⟪ξ, v⟫_ℝ ^ 2 * f ‖ξ‖)
  calc
    _ = ∫ ξ : Point d, ⟪R ξ, v⟫_ℝ ^ 2 * f ‖R ξ‖ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ξ => by
        dsimp only
        rw [← hR, R.inner_map_map, R.norm_map]
    _ = _ := h

theorem inner_unit_sq_le_norm_sq (ξ e : Point d) (he : ‖e‖ = 1) :
    ⟪ξ, e⟫_ℝ ^ 2 ≤ ‖ξ‖ ^ 2 := by
  have h := abs_real_inner_le_norm ξ e
  rw [he, mul_one] at h
  nlinarith only [h, abs_nonneg ⟪ξ, e⟫_ℝ, norm_nonneg ξ, sq_abs ⟪ξ, e⟫_ℝ]

theorem integrable_radial_inner_unit {f : ℝ → ℝ} (hf : Measurable f)
    (hi : Integrable (fun ξ : Point d => ‖ξ‖ ^ 2 * f ‖ξ‖))
    (e : Point d) (he : ‖e‖ = 1) :
    Integrable (fun ξ : Point d => ⟪ξ, e⟫_ℝ ^ 2 * f ‖ξ‖) := by
  apply hi.norm.mono'
  · exact (((continuous_id.inner continuous_const).pow 2).measurable.mul
      (hf.comp continuous_norm.measurable)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ => by
      simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_norm, sq_abs]
      exact mul_le_mul_of_nonneg_right (inner_unit_sq_le_norm_sq ξ e he) (abs_nonneg _)

theorem integral_radial_directionalMoment (hd : 0 < d) {f : ℝ → ℝ}
    (hf : Measurable f) (hi : Integrable (fun ξ : Point d => ‖ξ‖ ^ 2 * f ‖ξ‖))
    (e : Point d) (he : ‖e‖ = 1) :
    (∫ ξ : Point d, ⟪ξ, e⟫_ℝ ^ 2 * f ‖ξ‖) =
      (∫ ξ : Point d, ‖ξ‖ ^ 2 * f ‖ξ‖) / d := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hb (i : Fin d) : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
  have hsum :
      (d : ℝ) * (∫ ξ : Point d, ⟪ξ, e⟫_ℝ ^ 2 * f ‖ξ‖) =
        ∫ ξ : Point d, ‖ξ‖ ^ 2 * f ‖ξ‖ := by
    calc
      _ = ∑ i : Fin d, ∫ ξ : Point d, ⟪ξ, b i⟫_ℝ ^ 2 * f ‖ξ‖ := by
        simp_rw [← integral_radial_inner_unit_eq f e (b _) he (hb _)]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∫ ξ : Point d, ∑ i : Fin d, ⟪ξ, b i⟫_ℝ ^ 2 * f ‖ξ‖ :=
        (integral_finsetSum Finset.univ
          (fun i _ => integrable_radial_inner_unit hf hi (b i) (hb i))).symm
      _ = _ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun ξ => by
          dsimp only [b]
          simp only [EuclideanSpace.inner_basisFun_real, ← Finset.sum_mul]
          rw [PiLp.norm_sq_eq_of_L2]
          simp only [Real.norm_eq_abs, sq_abs]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  exact (eq_div_iff hd').mpr ((mul_comm _ _).trans hsum)

end HighDimensionalNeumannPolya
