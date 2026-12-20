module

public import HighDimensionalNeumannPolya.RadialDirection
public import HighDimensionalNeumannPolya.ShellProfiles

/-!
Exact directional second moments on the physical energy shell, with
uniform polynomial moment bounds. All integrals use Euclidean volume.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

theorem integrable_physicalShellProfile {s t : ℝ} (hs : 0 ≤ s) (N : ℕ) :
    Integrable (fun ξ : Point d => ‖ComplexNeumann.physicalMomentum ξ‖ ^ 2 *
      positiveShellProfile s N (shellX d t ξ)) := by
  apply ((integrable_positiveShellProfile hs N).const_mul ((d : ℝ) / 2 + t)).mono'
  · exact (((by unfold ComplexNeumann.physicalMomentum; fun_prop : Continuous fun ξ : Point d =>
      ‖ComplexNeumann.physicalMomentum ξ‖ ^ 2).measurable).mul
      ((measurable_positiveShellProfile s N).comp
        (continuous_shellX d t).measurable)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (sq_nonneg _) (positiveShellProfile_nonneg s N _))]
      by_cases hx : s < shellX d t ξ
      · apply mul_le_mul_of_nonneg_right _ (positiveShellProfile_nonneg s N _)
        unfold shellX at hx
        linarith only [hx, hs]
      · rw [positiveShellProfile, indicator_of_notMem hx, mul_zero, mul_zero]

theorem integral_shell_directionalMoment (hd : 0 < d) (t : ℝ) {f : ℝ → ℝ}
    (hf : Measurable f)
    (hi : Integrable (fun ξ : Point d => ‖ComplexNeumann.physicalMomentum ξ‖ ^ 2 *
      f (shellX d t ξ))) (e : Point d) (he : ‖e‖ = 1) :
    (∫ ξ : Point d, ⟪ComplexNeumann.physicalMomentum ξ, e⟫_ℝ ^ 2 *
      f (shellX d t ξ)) =
      (∫ ξ : Point d, ‖ComplexNeumann.physicalMomentum ξ‖ ^ 2 *
        f (shellX d t ξ)) / d := by
  let g : ℝ → ℝ := fun r => f ((d : ℝ) / 2 + t - (2 * Real.pi * r) ^ 2)
  have hg : Measurable g := hf.comp (by fun_prop)
  have hig : Integrable (fun ξ : Point d => ‖ξ‖ ^ 2 * g ‖ξ‖) := by
    apply (hi.const_mul ((2 * Real.pi) ^ 2)⁻¹).congr
    exact Filter.Eventually.of_forall fun ξ => by
      change ((2 * Real.pi) ^ 2)⁻¹ *
          (‖ComplexNeumann.physicalMomentum ξ‖ ^ 2 * f (shellX d t ξ)) =
        ‖ξ‖ ^ 2 * f ((d : ℝ) / 2 + t - (2 * Real.pi * ‖ξ‖) ^ 2)
      rw [shellX, ComplexNeumann.norm_physicalMomentum, mul_pow]
      field_simp
  have hm := integral_radial_directionalMoment hd hg hig e he
  have hl : (fun ξ : Point d => ⟪ComplexNeumann.physicalMomentum ξ, e⟫_ℝ ^ 2 *
      f (shellX d t ξ)) =
      (fun ξ : Point d => (2 * Real.pi) ^ 2 * (⟪ξ, e⟫_ℝ ^ 2 * g ‖ξ‖)) := by
    funext ξ
    rw [ComplexNeumann.physicalMomentum, real_inner_smul_left]
    change ((2 * Real.pi) * ⟪ξ, e⟫_ℝ) ^ 2 * f (shellX d t ξ) = _
    rw [shellX, ComplexNeumann.norm_physicalMomentum, mul_pow]
    dsimp only [g]
    ring
  have hr : (fun ξ : Point d => ‖ComplexNeumann.physicalMomentum ξ‖ ^ 2 *
      f (shellX d t ξ)) =
      (fun ξ : Point d => (2 * Real.pi) ^ 2 * (‖ξ‖ ^ 2 * g ‖ξ‖)) := by
    funext ξ
    simp only [ComplexNeumann.norm_physicalMomentum, shellX, g, mul_pow, mul_assoc]
  rw [hl, hr, integral_const_mul, integral_const_mul, hm]
  ring

theorem integrable_shell_directionalProfile {s t : ℝ} (hs : 0 ≤ s)
    (N : ℕ) (e : Point d) (he : ‖e‖ = 1) :
    Integrable (fun ξ : Point d => ⟪ComplexNeumann.physicalMomentum ξ, e⟫_ℝ ^ 2 *
      positiveShellProfile s N (shellX d t ξ)) := by
  apply (integrable_physicalShellProfile hs N).norm.mono'
  · exact (((by unfold ComplexNeumann.physicalMomentum; fun_prop : Continuous fun ξ : Point d =>
      ⟪ComplexNeumann.physicalMomentum ξ, e⟫_ℝ ^ 2).measurable).mul
      ((measurable_positiveShellProfile s N).comp
        (continuous_shellX d t).measurable)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ => by
      simp only [Real.norm_eq_abs, abs_mul, abs_pow, sq_abs, abs_norm,
        abs_of_nonneg (positiveShellProfile_nonneg s N _)]
      exact mul_le_mul_of_nonneg_right
        (inner_unit_sq_le_norm_sq (ComplexNeumann.physicalMomentum ξ) e he)
        (positiveShellProfile_nonneg s N _)

theorem normalized_shell_directionalTail_le (hd : 4 ≤ d) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (ht1 : t ≤ 1) (N : ℕ)
    (e : Point d) (he : ‖e‖ = 1) :
    (∫ ξ : Point d, ⟪ComplexNeumann.physicalMomentum ξ, e⟫_ℝ ^ 2 *
      positiveShellProfile s N (shellX d t ξ)) / weyl d 1 ((d : ℝ) / 2) ≤
      4 * polynomialExpConstant N * Real.exp t * Real.exp (-s / 2) := by
  have hd0 : 0 < d := by omega
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd0
  have hp : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  have hw : 0 < weyl d 1 ((d : ℝ) / 2) := weyl_pos d (by norm_num) hp
  have hrad : (∫ ξ : Point d, ‖ComplexNeumann.physicalMomentum ξ‖ ^ 2 *
      positiveShellProfile s N (shellX d t ξ)) ≤
      ((d : ℝ) / 2 + t) * ∫ ξ : Point d, positiveShellProfile s N (shellX d t ξ) := by
    rw [← integral_const_mul]
    apply integral_mono (integrable_physicalShellProfile hs N)
      ((integrable_positiveShellProfile hs N).const_mul _)
    intro ξ
    dsimp only
    by_cases hx : s < shellX d t ξ
    · apply mul_le_mul_of_nonneg_right _ (positiveShellProfile_nonneg s N _)
      unfold shellX at hx
      linarith only [hx, hs]
    · rw [positiveShellProfile, indicator_of_notMem hx, mul_zero, mul_zero]
  have hratio : (((d : ℝ) / 2 + t) / d) ≤ 1 := by
    apply (div_le_iff₀ hdpos).mpr
    linarith only [hd', ht1]
  have hmoment : (∫ ξ : Point d, positiveShellProfile s N (shellX d t ξ)) /
      weyl d 1 ((d : ℝ) / 2) ≤
      4 * polynomialExpConstant N * Real.exp t * Real.exp (-s / 2) :=
    normalized_shellTailMoment_le hd ht hs N
  rw [integral_shell_directionalMoment hd0 t (measurable_positiveShellProfile s N)
    (integrable_physicalShellProfile hs N) e he]
  calc
    _ ≤ ((((d : ℝ) / 2 + t) * ∫ ξ : Point d,
        positiveShellProfile s N (shellX d t ξ)) / d) /
        weyl d 1 ((d : ℝ) / 2) :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hrad hdpos.le) hw.le
    _ = (((d : ℝ) / 2 + t) / d) *
        ((∫ ξ : Point d, positiveShellProfile s N (shellX d t ξ)) /
          weyl d 1 ((d : ℝ) / 2)) := by ring
    _ ≤ (∫ ξ : Point d, positiveShellProfile s N (shellX d t ξ)) /
        weyl d 1 ((d : ℝ) / 2) :=
      mul_le_of_le_one_left (div_nonneg
        (integral_nonneg fun ξ => positiveShellProfile_nonneg s N _) hw.le) hratio
    _ ≤ _ := hmoment

end HighDimensionalNeumannPolya
