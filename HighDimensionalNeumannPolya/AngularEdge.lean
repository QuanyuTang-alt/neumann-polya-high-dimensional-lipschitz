module

public import HighDimensionalNeumannPolya.ShellDirection
public import HighDimensionalNeumannPolya.LogEdgeIntegral
public import HighDimensionalNeumannPolya.EdgeProfiles

/-!
Angular averaging at the square-root edge, using the exact Euclidean
directional moment. The resulting bound is uniform in the dimension.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

def positiveEdgeProfile (r : ℝ) (N : ℕ) : ℝ → ℝ :=
  (Ioi 0).indicator (fun x => (1 + x) ^ N * edgeMinimum r x)

theorem measurable_positiveEdgeProfile (r : ℝ) (N : ℕ) :
    Measurable (positiveEdgeProfile r N) :=
  (((measurable_const.add measurable_id).pow_const N).mul
    (measurable_id.min ((measurable_const.pow_const 2).div measurable_id))).indicator
      measurableSet_Ioi

theorem positiveEdgeProfile_nonneg (r : ℝ) (N : ℕ) (x : ℝ) :
    0 ≤ positiveEdgeProfile r N x := by
  apply indicator_nonneg
  intro y hy
  change 0 < y at hy
  exact mul_nonneg (pow_nonneg (by linarith only [hy] : 0 ≤ 1 + y) N)
    (edgeMinimum_nonneg (le_of_lt hy) r)

theorem positiveEdgeProfile_le {r : ℝ} (hr : 0 < r) (N : ℕ) (x : ℝ) :
    positiveEdgeProfile r N x ≤ r * positiveShellProfile 0 N x := by
  by_cases hx : 0 < x
  · rw [positiveEdgeProfile, positiveShellProfile, indicator_of_mem hx,
      indicator_of_mem hx, sub_zero]
    exact (mul_le_mul_of_nonneg_left (edgeMinimum_le_radius hr hx)
      (by positivity : 0 ≤ (1 + x) ^ N)).trans_eq (mul_comm _ _)
  · rw [positiveEdgeProfile, positiveShellProfile, indicator_of_notMem hx,
      indicator_of_notMem hx, mul_zero]

theorem integrable_shell_edgeProfile {r : ℝ} (hr : 0 < r) (N : ℕ) (t : ℝ) :
    Integrable (fun ξ : Point d => positiveEdgeProfile r N (shellX d t ξ)) := by
  apply ((integrable_positiveShellProfile (le_refl (0 : ℝ)) N).const_mul r).mono'
  · exact ((measurable_positiveEdgeProfile r N).comp
      (continuous_shellX d t).measurable).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (positiveEdgeProfile_nonneg r N _)]
      exact positiveEdgeProfile_le hr N _

theorem integrable_shell_radius_edgeProfile {r : ℝ} (hr : 0 < r) (N : ℕ) (t : ℝ) :
    Integrable (fun ξ : Point d => ‖ComplexNeumann.physicalMomentum ξ‖ ^ 2 *
      positiveEdgeProfile r N (shellX d t ξ)) := by
  apply ((integrable_shell_edgeProfile hr N t).const_mul ((d : ℝ) / 2 + t)).mono'
  · exact (((by unfold ComplexNeumann.physicalMomentum; fun_prop : Continuous
        fun ξ : Point d => ‖ComplexNeumann.physicalMomentum ξ‖ ^ 2).measurable).mul
      ((measurable_positiveEdgeProfile r N).comp
        (continuous_shellX d t).measurable)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (sq_nonneg _) (positiveEdgeProfile_nonneg r N _))]
      by_cases hx : 0 < shellX d t ξ
      · apply mul_le_mul_of_nonneg_right _ (positiveEdgeProfile_nonneg r N _)
        unfold shellX at hx
        linarith only [hx]
      · rw [positiveEdgeProfile, indicator_of_notMem hx, mul_zero, mul_zero]

theorem integrable_shell_direction_edgeProfile {r : ℝ} (hr : 0 < r)
    (N : ℕ) (t : ℝ) (e : Point d) (he : ‖e‖ = 1) :
    Integrable (fun ξ : Point d => ⟪ComplexNeumann.physicalMomentum ξ, e⟫_ℝ ^ 2 *
      positiveEdgeProfile r N (shellX d t ξ)) := by
  apply (integrable_shell_radius_edgeProfile hr N t).norm.mono'
  · exact (((by unfold ComplexNeumann.physicalMomentum; fun_prop : Continuous
        fun ξ : Point d => ⟪ComplexNeumann.physicalMomentum ξ, e⟫_ℝ ^ 2).measurable).mul
      ((measurable_positiveEdgeProfile r N).comp
        (continuous_shellX d t).measurable)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ => by
      simp only [Real.norm_eq_abs, abs_mul, abs_pow, sq_abs, abs_norm,
        abs_of_nonneg (positiveEdgeProfile_nonneg r N _)]
      exact mul_le_mul_of_nonneg_right
        (inner_unit_sq_le_norm_sq (ComplexNeumann.physicalMomentum ξ) e he)
        (positiveEdgeProfile_nonneg r N _)

theorem integral_shell_direction_edgeProfile_le (hd : 4 ≤ d)
    {r t : ℝ} (hr : 0 < r) (ht1 : t ≤ 1) (N : ℕ)
    (e : Point d) (he : ‖e‖ = 1) :
    (∫ ξ : Point d, ⟪ComplexNeumann.physicalMomentum ξ, e⟫_ℝ ^ 2 *
      positiveEdgeProfile r N (shellX d t ξ)) ≤
      ∫ ξ : Point d, positiveEdgeProfile r N (shellX d t ξ) := by
  have hd0 : 0 < d := by omega
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd0
  have hrad :
      (∫ ξ : Point d, ‖ComplexNeumann.physicalMomentum ξ‖ ^ 2 *
        positiveEdgeProfile r N (shellX d t ξ)) ≤
      ((d : ℝ) / 2 + t) *
        ∫ ξ : Point d, positiveEdgeProfile r N (shellX d t ξ) := by
    rw [← integral_const_mul]
    apply integral_mono (integrable_shell_radius_edgeProfile hr N t)
      ((integrable_shell_edgeProfile hr N t).const_mul _)
    intro ξ
    dsimp only
    by_cases hx : 0 < shellX d t ξ
    · apply mul_le_mul_of_nonneg_right _ (positiveEdgeProfile_nonneg r N _)
      unfold shellX at hx
      linarith only [hx]
    · rw [positiveEdgeProfile, indicator_of_notMem hx, mul_zero, mul_zero]
  rw [integral_shell_directionalMoment hd0 t (measurable_positiveEdgeProfile r N)
    (integrable_shell_radius_edgeProfile hr N t) e he]
  calc
    _ ≤ (((d : ℝ) / 2 + t) *
        ∫ ξ : Point d, positiveEdgeProfile r N (shellX d t ξ)) / d :=
      div_le_div_of_nonneg_right hrad hdpos.le
    _ = (((d : ℝ) / 2 + t) / d) *
        ∫ ξ : Point d, positiveEdgeProfile r N (shellX d t ξ) := by ring
    _ ≤ _ := mul_le_of_le_one_left
      (integral_nonneg fun ξ => positiveEdgeProfile_nonneg r N _)
      ((div_le_iff₀ hdpos).mpr (by linarith only [hd', ht1]))

theorem normalized_shell_edgeProfile_le (hd : 4 ≤ d) {r t : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (ht : 0 ≤ t) (N : ℕ) :
    (∫ ξ : Point d, positiveEdgeProfile r N (shellX d t ξ)) /
        weyl d 1 ((d : ℝ) / 2) ≤
      11 * polynomialExpConstant N * Real.exp t * r ^ 2 * Real.log (2 / r) := by
  rw [integral_shellX_normalized (by omega : 0 < d)]
  have heq : (fun x => radialDensity ((d : ℝ) / 2) t x * positiveEdgeProfile r N x) =
      (Ioi (0 : ℝ)).indicator
        (fun x => (1 + x) ^ N * radialDensity ((d : ℝ) / 2) t x * edgeMinimum r x) := by
    funext x
    by_cases hx : 0 < x
    · rw [positiveEdgeProfile, indicator_of_mem hx, indicator_of_mem hx]; ring
    · rw [positiveEdgeProfile, indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
  rw [heq, integral_indicator measurableSet_Ioi]
  apply radial_edgeIntegral_le _ ht hr hr1 N
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  linarith only [hd']

theorem edgeMinimum_angular_le {x r : ℝ} (hx : 0 < x)
    (hr : 0 < r) (hr1 : r ≤ 1) (z : ℝ) :
    edgeMinimum (2 * r * z + r ^ 2) x ≤
      (8 * z ^ 2 + 2) * edgeMinimum r x := by
  have hr2 : r ^ 2 ≤ 1 := by nlinarith only [hr, hr1, sq_nonneg (r - 1)]
  by_cases hxr : x ≤ r
  · have hmin : edgeMinimum r x = x := by
      apply min_eq_left (a := x) (b := r ^ 2 / x)
      apply (le_div_iff₀ hx).mpr
      nlinarith only [hx, hr, hxr]
    rw [hmin]
    exact (min_le_left _ _).trans
      (le_mul_of_one_le_left hx.le (by nlinarith only [sq_nonneg z]))
  · have hmin : edgeMinimum r x = r ^ 2 / x := by
      apply min_eq_right (a := x) (b := r ^ 2 / x)
      apply (div_le_iff₀ hx).mpr
      nlinarith only [hx, hr, le_of_not_ge hxr]
    rw [hmin]
    apply (min_le_right _ _).trans
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hx.le
    have h₁ : (2 * r * z + r ^ 2) ^ 2 ≤
        8 * r ^ 2 * z ^ 2 + 2 * (r ^ 2) ^ 2 := by
      nlinarith only [sq_nonneg (2 * r * z - r ^ 2)]
    have h₂ := mul_le_mul_of_nonneg_left hr2 (sq_nonneg r)
    nlinarith only [h₁, h₂]

theorem normalized_angular_edgeIntegral_le (hd : 4 ≤ d) {r t : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (N : ℕ) (e : Point d) (he : ‖e‖ = 1) :
    (∫ ξ : Point d,
      (8 * ⟪ComplexNeumann.physicalMomentum ξ, e⟫_ℝ ^ 2 + 2) *
        positiveEdgeProfile r N (shellX d t ξ)) / weyl d 1 ((d : ℝ) / 2) ≤
      110 * polynomialExpConstant N * Real.exp t * r ^ 2 * Real.log (2 / r) := by
  have hi := integrable_shell_edgeProfile (d := d) hr N t
  have hid := integrable_shell_direction_edgeProfile hr N t e he
  have heq : (fun ξ : Point d =>
      (8 * ⟪ComplexNeumann.physicalMomentum ξ, e⟫_ℝ ^ 2 + 2) *
        positiveEdgeProfile r N (shellX d t ξ)) =
      (fun ξ : Point d =>
        8 * (⟪ComplexNeumann.physicalMomentum ξ, e⟫_ℝ ^ 2 *
          positiveEdgeProfile r N (shellX d t ξ)) +
        2 * positiveEdgeProfile r N (shellX d t ξ)) := by
    funext ξ; ring
  rw [heq, integral_add (hid.const_mul 8) (hi.const_mul 2),
    integral_const_mul, integral_const_mul]
  have hd0 : (0 : ℝ) < (d : ℝ) / 2 := by
    have h : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  have hw : 0 < weyl d 1 ((d : ℝ) / 2) := weyl_pos d (by norm_num) hd0
  have hm := integral_shell_direction_edgeProfile_le hd hr ht1 N e he
  have hm' := div_le_div_of_nonneg_right
    (show 8 * (∫ ξ : Point d, ⟪ComplexNeumann.physicalMomentum ξ, e⟫_ℝ ^ 2 *
        positiveEdgeProfile r N (shellX d t ξ)) +
        2 * (∫ ξ : Point d, positiveEdgeProfile r N (shellX d t ξ)) ≤
      10 * (∫ ξ : Point d, positiveEdgeProfile r N (shellX d t ξ)) by
        linarith only [hm]) hw.le
  calc
    _ ≤ (10 * ∫ ξ : Point d, positiveEdgeProfile r N (shellX d t ξ)) /
        weyl d 1 ((d : ℝ) / 2) := hm'
    _ = 10 * ((∫ ξ : Point d, positiveEdgeProfile r N (shellX d t ξ)) /
        weyl d 1 ((d : ℝ) / 2)) := by ring
    _ ≤ 10 * (11 * polynomialExpConstant N * Real.exp t * r ^ 2 * Real.log (2 / r)) :=
      mul_le_mul_of_nonneg_left (normalized_shell_edgeProfile_le hd hr hr1 ht N) (by norm_num)
    _ = _ := by ring

end HighDimensionalNeumannPolya
