module

public import HighDimensionalNeumannPolya.RadialDirection
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
The actual probability measure induced by Euclidean volume on the unit
sphere, its invariance under every orthogonal transformation, and its
exact directional second moment. No frame average is postulated.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped InnerProductSpace BigOperators Pointwise

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

abbrev UnitSphere (d : ℕ) := sphere (0 : Point d) 1

def sphereAverage (d : ℕ) : Measure (UnitSphere d) :=
  ((volume : Measure (Point d)).toSphere univ)⁻¹ •
    (volume : Measure (Point d)).toSphere

variable {d : ℕ}

theorem sphereAverage_probability (hd : 0 < d) : IsProbabilityMeasure (sphereAverage d) := by
  let : Nontrivial (Point d) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by simpa only [finrank_euclideanSpace, Fintype.card_fin] using hd)
  refine ⟨?_⟩
  rw [sphereAverage, smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel
    (by simpa only [Ne, Measure.measure_univ_eq_zero] using
      (Measure.toSphere_ne_zero (volume : Measure (Point d))))
    (measure_ne_top _ _)

instance sphereAverage_isFiniteMeasure (d : ℕ) : IsFiniteMeasure (sphereAverage d) := by
  by_cases hd : 0 < d
  · let := sphereAverage_probability hd
    infer_instance
  · have hd0 : d = 0 := by omega
    subst d
    have hz : (volume : Measure (Point 0)).toSphere = 0 :=
      (Measure.toSphere_eq_zero_iff_finrank volume).mpr (by simp)
    rw [sphereAverage, hz]
    simp only [smul_zero]
    infer_instance

def sphereRotation (R : Point d ≃ₗᵢ[ℝ] Point d) : UnitSphere d ≃ₜ UnitSphere d where
  toEquiv :=
    { toFun := fun θ => ⟨R θ, by
        simpa only [mem_sphere_zero_iff_norm, R.norm_map] using θ.property⟩
      invFun := fun θ => ⟨R.symm θ, by
        simpa only [mem_sphere_zero_iff_norm, R.symm.norm_map] using θ.property⟩
      left_inv := fun θ => Subtype.ext (R.symm_apply_apply θ)
      right_inv := fun θ => Subtype.ext (R.apply_symm_apply θ) }
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem sphereRotation_apply (R : Point d ≃ₗᵢ[ℝ] Point d) (θ : UnitSphere d) :
    (sphereRotation R θ : Point d) = R θ := rfl

theorem sphereRotation_sector_preimage (R : Point d ≃ₗᵢ[ℝ] Point d)
    (s : Set (UnitSphere d)) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' (sphereRotation R ⁻¹' s)) =
      R ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
  ext x
  constructor
  · rintro ⟨a, ha, y, ⟨θ, hθ, rfl⟩, rfl⟩
    exact ⟨a, ha, R θ, ⟨sphereRotation R θ, hθ, rfl⟩, (R.map_smul a θ).symm⟩
  · rintro ⟨a, ha, y, ⟨θ, hθ, rfl⟩, hx⟩
    refine ⟨a, ha, R.symm θ, ⟨(sphereRotation R).symm θ, ?_, rfl⟩, ?_⟩
    · simpa only [mem_preimage, Homeomorph.apply_symm_apply] using hθ
    · apply R.injective
      rw [R.map_smul, R.apply_symm_apply]
      exact hx

theorem sphereRotation_preserves_area (R : Point d ≃ₗᵢ[ℝ] Point d) :
    MeasurePreserving (sphereRotation R)
      (volume : Measure (Point d)).toSphere (volume : Measure (Point d)).toSphere := by
  refine ⟨(sphereRotation R).measurable, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (sphereRotation R).measurable hs,
    Measure.toSphere_apply' _ ((sphereRotation R).measurable hs),
    Measure.toSphere_apply' _ hs, sphereRotation_sector_preimage]
  congr 1
  exact R.measurePreserving.measure_preimage_emb R.toHomeomorph.measurableEmbedding _

theorem sphereRotation_preserves_average (R : Point d ≃ₗᵢ[ℝ] Point d) :
    MeasurePreserving (sphereRotation R) (sphereAverage d) (sphereAverage d) := by
  refine ⟨(sphereRotation R).measurable, ?_⟩
  rw [sphereAverage, Measure.map_smul _
    (sphereRotation R).measurable.aemeasurable, (sphereRotation_preserves_area R).map_eq]

theorem integral_sphere_inner_unit_eq (u v : Point d)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (∫ θ : UnitSphere d, ⟪(θ : Point d), u⟫_ℝ ^ 2 ∂sphereAverage d) =
      ∫ θ : UnitSphere d, ⟪(θ : Point d), v⟫_ℝ ^ 2 ∂sphereAverage d := by
  let R : Point d ≃ₗᵢ[ℝ] Point d := (ℝ ∙ (u - v))ᗮ.reflection
  have hR : R u = v := Submodule.reflection_sub (hu.trans hv.symm)
  have he (θ : UnitSphere d) : ⟪(θ : Point d), u⟫_ℝ ^ 2 =
      ⟪(sphereRotation R θ : Point d), v⟫_ℝ ^ 2 := by
    rw [sphereRotation_apply, ← hR, R.inner_map_map]
  simp_rw [he]
  exact (sphereRotation_preserves_average R).integral_comp
    (sphereRotation R).measurableEmbedding
      (fun θ : UnitSphere d => ⟪(θ : Point d), v⟫_ℝ ^ 2)

theorem integrable_sphere_inner_sq (e : Point d) :
    Integrable (fun θ : UnitSphere d => ⟪(θ : Point d), e⟫_ℝ ^ 2) (sphereAverage d) := by
  apply (integrable_const (‖e‖ ^ 2)).mono'
  · exact ((continuous_subtype_val.inner continuous_const).pow 2).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun θ => by
      have hθ : ‖(θ : Point d)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
      have h := abs_real_inner_le_norm (θ : Point d) e
      rw [hθ, one_mul] at h
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith only [h, abs_nonneg ⟪(θ : Point d), e⟫_ℝ, norm_nonneg e,
        sq_abs ⟪(θ : Point d), e⟫_ℝ]

theorem integral_sphere_inner_unit_sq (hd : 0 < d) (e : Point d) (he : ‖e‖ = 1) :
    (∫ θ : UnitSphere d, ⟪(θ : Point d), e⟫_ℝ ^ 2 ∂sphereAverage d) = (d : ℝ)⁻¹ := by
  let := sphereAverage_probability hd
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hb (i : Fin d) : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
  have hsum : (d : ℝ) * (∫ θ : UnitSphere d,
      ⟪(θ : Point d), e⟫_ℝ ^ 2 ∂sphereAverage d) = 1 := by
    calc
      _ = ∑ i : Fin d, ∫ θ : UnitSphere d,
          ⟪(θ : Point d), b i⟫_ℝ ^ 2 ∂sphereAverage d := by
        simp_rw [← integral_sphere_inner_unit_eq e (b _) he (hb _)]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∫ θ : UnitSphere d, ∑ i : Fin d,
          ⟪(θ : Point d), b i⟫_ℝ ^ 2 ∂sphereAverage d :=
        (integral_finsetSum Finset.univ (fun i _ => integrable_sphere_inner_sq (b i))).symm
      _ = ∫ _θ : UnitSphere d, (1 : ℝ) ∂sphereAverage d := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun θ => by
          dsimp only [b]
          simp only [EuclideanSpace.inner_basisFun_real]
          have hn := EuclideanSpace.real_norm_sq_eq (θ : Point d)
          rw [← hn, mem_sphere_zero_iff_norm.mp θ.property, one_pow]
      _ = 1 := by simp only [integral_const, probReal_univ, one_smul]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [← one_div]
  apply (eq_div_iff hd').mpr
  exact (mul_comm _ _).trans hsum

theorem integral_sphere_inner_sq (hd : 0 < d) (v : Point d) :
    (∫ θ : UnitSphere d, ⟪(θ : Point d), v⟫_ℝ ^ 2 ∂sphereAverage d) =
      ‖v‖ ^ 2 / d := by
  by_cases hv : v = 0
  · simp only [hv, inner_zero_right, zero_pow (by norm_num : 2 ≠ 0),
      integral_zero, norm_zero, zero_div]
  · let e : Point d := ‖v‖⁻¹ • v
    have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have he : ‖e‖ = 1 := by
      dsimp only [e]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ hn]
    have hv' : v = ‖v‖ • e := by
      dsimp only [e]
      rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
    have hx (θ : UnitSphere d) : ⟪(θ : Point d), v⟫_ℝ ^ 2 =
        ‖v‖ ^ 2 * ⟪(θ : Point d), e⟫_ℝ ^ 2 := by
      conv_lhs => rw [hv', real_inner_smul_right, mul_pow]
    simp_rw [hx]
    rw [integral_const_mul, integral_sphere_inner_unit_sq hd e he, div_eq_mul_inv]

theorem integrable_sphere_abs_inner (v : Point d) :
    Integrable (fun θ : UnitSphere d => |⟪(θ : Point d), v⟫_ℝ|) (sphereAverage d) := by
  apply (integrable_const ‖v‖).mono'
  · exact (continuous_subtype_val.inner continuous_const).abs.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun θ => by
      rw [Real.norm_eq_abs, abs_abs]
      have h := abs_real_inner_le_norm (θ : Point d) v
      rwa [mem_sphere_zero_iff_norm.mp θ.property, one_mul] at h

theorem integral_sphere_abs_inner_sq_le (hd : 0 < d) (v : Point d) :
    (∫ θ : UnitSphere d, |⟪(θ : Point d), v⟫_ℝ| ∂sphereAverage d) ^ 2 ≤
      ‖v‖ ^ 2 / d := by
  let := sphereAverage_probability hd
  let m := ∫ θ : UnitSphere d, |⟪(θ : Point d), v⟫_ℝ| ∂sphereAverage d
  have hpoint (θ : UnitSphere d) :
      (|⟪(θ : Point d), v⟫_ℝ| - m) ^ 2 =
        ⟪(θ : Point d), v⟫_ℝ ^ 2 -
          2 * m * |⟪(θ : Point d), v⟫_ℝ| + m ^ 2 := by
    rw [sub_sq, sq_abs]
    ring
  have hpos : 0 ≤ ∫ θ : UnitSphere d,
      (|⟪(θ : Point d), v⟫_ℝ| - m) ^ 2 ∂sphereAverage d :=
    integral_nonneg fun _ => sq_nonneg _
  simp_rw [hpoint] at hpos
  have hi : Integrable (fun θ : UnitSphere d =>
      ⟪(θ : Point d), v⟫_ℝ ^ 2 - 2 * m * |⟪(θ : Point d), v⟫_ℝ|) (sphereAverage d) := by
    apply ((integrable_sphere_inner_sq v).sub
      ((integrable_sphere_abs_inner v).const_mul (2 * m))).congr
    exact Filter.Eventually.of_forall fun _ => rfl
  rw [integral_add hi (integrable_const _),
    integral_sub (integrable_sphere_inner_sq v)
      ((integrable_sphere_abs_inner v).const_mul (2 * m)),
    integral_const_mul, integral_const, probReal_univ, one_smul,
    integral_sphere_inner_sq hd v] at hpos
  change m ^ 2 ≤ ‖v‖ ^ 2 / d
  change 0 ≤ ‖v‖ ^ 2 / d - 2 * m * m + m ^ 2 at hpos
  nlinarith only [hpos]

theorem integral_sphere_abs_inner_le (hd : 0 < d) (v : Point d) :
    (∫ θ : UnitSphere d, |⟪(θ : Point d), v⟫_ℝ| ∂sphereAverage d) ≤
      ‖v‖ / Real.sqrt d := by
  have h := integral_sphere_abs_inner_sq_le hd v
  have hm : 0 ≤ ∫ θ : UnitSphere d, |⟪(θ : Point d), v⟫_ℝ| ∂sphereAverage d :=
    integral_nonneg fun _ => abs_nonneg _
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hr := Real.sq_sqrt hd'.le
  have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd'
  apply (le_div_iff₀ hs).mpr
  have hmul := (le_div_iff₀ hd').mp h
  nlinarith only [hm, hs, hr, hmul, norm_nonneg v]

end HighDimensionalNeumannPolya
