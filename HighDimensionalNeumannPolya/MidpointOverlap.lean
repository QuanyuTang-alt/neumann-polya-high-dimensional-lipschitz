module

public import HighDimensionalNeumannPolya.ShellProfiles
public import HighDimensionalNeumannPolya.IndicatorSpectrum

/-!
The genuine two-endpoint shell overlap has Gaussian decay in physical
displacement. Polynomial weights depend on the endpoint shell arguments,
so the decay constant is uniform in dimension.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

theorem shellX_midpoint {d : ℕ} (t : ℝ) (ξ v : Point d) :
    shellX d t (ξ + (1 / 2 : ℝ) • v) - momentumLength v ^ 2 / 4 =
      (shellX d t ξ + shellX d t (ξ + v)) / 2 := by
  unfold shellX momentumLength
  simp only [ComplexNeumann.norm_physicalMomentum, mul_pow]
  rw [norm_add_sq_real ξ ((1 / 2 : ℝ) • v), norm_add_sq_real ξ v,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    inner_smul_right]
  ring

def shellOverlapProfile {d : ℕ} (t : ℝ) (N : ℕ) (v : Point d) : Point d → ℝ :=
  {ξ : Point d | 0 < shellX d t ξ ∧ 0 < shellX d t (ξ + v)}.indicator
    (fun ξ => (1 + shellX d t ξ + shellX d t (ξ + v)) ^ N)

theorem measurable_shellOverlapProfile {d : ℕ} (t : ℝ) (N : ℕ) (v : Point d) :
    Measurable (shellOverlapProfile t N v) := by
  have hc : Continuous (fun ξ : Point d => shellX d t (ξ + v)) :=
    (continuous_shellX d t).comp (continuous_id.add continuous_const)
  exact ((continuous_const.add (continuous_shellX d t)).add hc).pow N |>.measurable.indicator
    ((isOpen_lt continuous_const (continuous_shellX d t)).measurableSet.inter
      (isOpen_lt continuous_const hc).measurableSet)

theorem shellOverlapProfile_nonneg {d : ℕ} (t : ℝ) (N : ℕ) (v ξ : Point d) :
    0 ≤ shellOverlapProfile t N v ξ := by
  apply indicator_nonneg
  intro η hη
  exact pow_nonneg (by linarith only [hη.1, hη.2]) N

theorem shellOverlapProfile_le_midpoint {d : ℕ} (t : ℝ) (N : ℕ) (v ξ : Point d) :
    shellOverlapProfile t N v ξ ≤ (2 : ℝ) ^ N *
      positiveShellProfile (momentumLength v ^ 2 / 4) N
        (shellX d t (ξ + (1 / 2 : ℝ) • v)) := by
  by_cases hξ : 0 < shellX d t ξ ∧ 0 < shellX d t (ξ + v)
  · have hmid := shellX_midpoint t ξ v
    have hs : momentumLength v ^ 2 / 4 < shellX d t (ξ + (1 / 2 : ℝ) • v) := by
      linarith only [hmid, hξ.1, hξ.2]
    rw [shellOverlapProfile, indicator_of_mem hξ,
      positiveShellProfile, indicator_of_mem hs, ← mul_pow]
    apply pow_le_pow_left₀ (by linarith only [hξ.1, hξ.2])
    linarith only [hmid]
  · rw [shellOverlapProfile, indicator_of_notMem hξ]
    exact mul_nonneg (by positivity) (positiveShellProfile_nonneg _ _ _)

theorem integrable_shellOverlapProfile {d : ℕ} (t : ℝ) (N : ℕ) (v : Point d) :
    Integrable (shellOverlapProfile t N v) := by
  have hi := (integrable_positiveShellProfile
    (d := d) (t := t) (by positivity : 0 ≤ momentumLength v ^ 2 / 4) N).comp_add_right
      ((1 / 2 : ℝ) • v)
  apply (hi.const_mul ((2 : ℝ) ^ N)).mono'
  · exact (measurable_shellOverlapProfile t N v).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (shellOverlapProfile_nonneg t N v ξ)]
      exact shellOverlapProfile_le_midpoint t N v ξ

theorem normalized_shellOverlap_le {d : ℕ} (hd : 4 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (N : ℕ) (v : Point d) :
    (∫ ξ, shellOverlapProfile t N v ξ) / weyl d 1 ((d : ℝ) / 2) ≤
      (4 * (2 : ℝ) ^ N * polynomialExpConstant N * Real.exp t) *
        Real.exp (-momentumLength v ^ 2 / 8) := by
  have hs : 0 ≤ momentumLength v ^ 2 / 4 := by positivity
  have hi := (integrable_positiveShellProfile (d := d) (t := t) hs N).comp_add_right
    ((1 / 2 : ℝ) • v)
  have hInt := integral_mono (integrable_shellOverlapProfile t N v)
    (hi.const_mul ((2 : ℝ) ^ N)) (shellOverlapProfile_le_midpoint t N v)
  have hshift := integral_add_right_eq_self (μ := volume)
    (fun ξ : Point d => positiveShellProfile (momentumLength v ^ 2 / 4) N (shellX d t ξ))
    ((1 / 2 : ℝ) • v)
  rw [integral_const_mul, hshift] at hInt
  have hp : (0 : ℝ) < (d : ℝ) / 2 := by
    have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    positivity
  have hw := weyl_pos d (by norm_num : (0 : ℝ) < 1) hp
  have hdiv := (div_le_div_of_nonneg_right hInt hw.le)
  have hm := mul_le_mul_of_nonneg_left
    (normalized_shellTailMoment_le hd ht hs N) (by positivity : (0 : ℝ) ≤ 2 ^ N)
  change (∫ ξ, shellOverlapProfile t N v ξ) / weyl d 1 ((d : ℝ) / 2) ≤
    (2 : ℝ) ^ N * (∫ ξ : Point d,
      positiveShellProfile (momentumLength v ^ 2 / 4) N (shellX d t ξ)) /
        weyl d 1 ((d : ℝ) / 2) at hdiv
  rw [mul_div_assoc] at hdiv
  exact (hdiv.trans hm).trans_eq (by
    rw [show -(momentumLength v ^ 2 / 4) / 2 = -momentumLength v ^ 2 / 8 by ring]
    ring)

end HighDimensionalNeumannPolya
