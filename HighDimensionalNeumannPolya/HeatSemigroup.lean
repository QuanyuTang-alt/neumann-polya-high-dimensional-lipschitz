module

public import HighDimensionalNeumannPolya.Heat
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
The Fourier-defined free heat operators form a strongly continuous,
self-adjoint contraction semigroup on the actual Euclidean complex `L²`.
No boundary regularity or spectral discreteness is used.
-/

@[expose] public noncomputable section

open MeasureTheory FourierTransform
open scoped ENNReal NNReal InnerProductSpace Topology

namespace HighDimensionalNeumannPolya

open NeumannProduct

theorem continuous_heatSymbol_time {d : ℕ} (ξ : Point d) :
    Continuous (fun t : ℝ≥0 => heatSymbol t ξ) := by
  unfold heatSymbol
  fun_prop

theorem heatSymbol_sub_sq_le_one {d : ℕ} (s t : ℝ≥0) (ξ : Point d) :
    (heatSymbol s ξ - heatSymbol t ξ) ^ 2 ≤ 1 := by
  have hs := heatSymbol_pos s ξ
  have ht := heatSymbol_pos t ξ
  have hs1 := heatSymbol_le_one s ξ
  have ht1 := heatSymbol_le_one t ξ
  nlinarith only [hs, ht, hs1, ht1,
    sq_nonneg (heatSymbol s ξ + heatSymbol t ξ - 1)]

theorem norm_freeHeat_sub_sq {d : ℕ} (s t : ℝ≥0) (f : FreeL2 d) :
    ‖freeHeat s f - freeHeat t f‖ ^ 2 =
      ∫ ξ, (heatSymbol s ξ - heatSymbol t ξ) ^ 2 * ‖(𝓕 f) ξ‖ ^ 2 := by
  rw [← Lp.norm_fourier_eq (freeHeat s f - freeHeat t f),
    FourierTransform.fourier_sub, fourier_freeHeat, fourier_freeHeat,
    ← integral_norm_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (heatMultiplier s (𝓕 f)) (heatMultiplier t (𝓕 f)),
    heatMultiplier_coeFn s (𝓕 f), heatMultiplier_coeFn t (𝓕 f)] with ξ hsub hs ht
  rw [hsub]
  change ‖heatMultiplier s (𝓕 f) ξ - heatMultiplier t (𝓕 f) ξ‖ ^ 2 =
    (heatSymbol s ξ - heatSymbol t ξ) ^ 2 * ‖(𝓕 f) ξ‖ ^ 2
  rw [hs, ht, ← sub_mul, ← Complex.ofReal_sub, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem continuous_integral_heatSymbol_sub_sq {d : ℕ}
    (t : ℝ≥0) (f : FreeL2 d) :
    Continuous (fun s : ℝ≥0 =>
      ∫ ξ, (heatSymbol s ξ - heatSymbol t ξ) ^ 2 * ‖f ξ‖ ^ 2) := by
  apply continuous_of_dominated (bound := fun ξ => ‖f ξ‖ ^ 2)
  · intro s
    have hs : Continuous (fun ξ : Point d =>
        (heatSymbol s ξ - heatSymbol t ξ) ^ 2) :=
      ((continuous_heatSymbol s).sub (continuous_heatSymbol t)).pow 2
    exact hs.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable f).norm.pow 2)
  · intro s
    apply Filter.Eventually.of_forall
    intro ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (sq_nonneg _) (heatSymbol_sub_sq_le_one s t ξ)
  · exact integrable_norm_sq f
  · apply Filter.Eventually.of_forall
    intro ξ
    have hs : Continuous (fun s : ℝ≥0 => (heatSymbol s ξ - heatSymbol t ξ) ^ 2) :=
      ((continuous_heatSymbol_time ξ).sub continuous_const).pow 2
    exact hs.mul continuous_const

/-- Strong continuity includes time zero. It does not assert operator-norm
continuity, which would fail for the unbounded Laplace generator. -/
theorem continuous_freeHeat {d : ℕ} (f : FreeL2 d) :
    Continuous (fun t : ℝ≥0 => freeHeat t f) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := Real.continuous_sqrt.comp
    (continuous_integral_heatSymbol_sub_sq t (𝓕 f))
  have heq : (fun s : ℝ≥0 =>
      Real.sqrt (∫ ξ, (heatSymbol s ξ - heatSymbol t ξ) ^ 2 * ‖(𝓕 f) ξ‖ ^ 2)) =
      (fun s => ‖freeHeat s f - freeHeat t f‖) := by
    funext s
    rw [← norm_freeHeat_sub_sq, Real.sqrt_sq (norm_nonneg _)]
  change Continuous (fun s : ℝ≥0 =>
    Real.sqrt (∫ ξ, (heatSymbol s ξ - heatSymbol t ξ) ^ 2 * ‖(𝓕 f) ξ‖ ^ 2)) at h
  rw [heq] at h
  simpa only [sub_self, norm_zero] using h.continuousAt.tendsto (x := t)

theorem freeHeat_inner_symm {d : ℕ} (t : ℝ≥0) (f g : FreeL2 d) :
    ⟪freeHeat t f, g⟫_ℂ = ⟪f, freeHeat t g⟫_ℂ := by
  rw [← Lp.inner_fourier_eq (freeHeat t f) g,
    ← Lp.inner_fourier_eq f (freeHeat t g),
    fourier_freeHeat, fourier_freeHeat, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [heatMultiplier_coeFn t (𝓕 f),
    heatMultiplier_coeFn t (𝓕 g)] with ξ hf hg
  rw [hf, hg]
  change inner ℂ ((heatSymbol t ξ : ℂ) • (𝓕 f) ξ) ((𝓕 g) ξ) =
    inner ℂ ((𝓕 f) ξ) ((heatSymbol t ξ : ℂ) • (𝓕 g) ξ)
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]

theorem isSelfAdjoint_freeHeatCLM {d : ℕ} (t : ℝ≥0) :
    IsSelfAdjoint (freeHeatCLM (d := d) t) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  exact freeHeat_inner_symm t f g

theorem isPositive_freeHeatCLM {d : ℕ} (t : ℝ≥0) :
    (freeHeatCLM (d := d) t).IsPositive := by
  apply ContinuousLinearMap.isPositive_def'.mpr
  refine ⟨isSelfAdjoint_freeHeatCLM t, fun f => ?_⟩
  change 0 ≤ RCLike.re ⟪freeHeat t f, f⟫_ℂ
  rw [inner_re_symm, ← heatPairing_eq_inner]
  exact heatPairing_nonneg t f

theorem freeHeatCLM_zero {d : ℕ} :
    freeHeatCLM (d := d) 0 = ContinuousLinearMap.id ℂ (FreeL2 d) := by
  apply ContinuousLinearMap.ext
  intro f
  exact freeHeat_zero f

theorem freeHeatCLM_add_time {d : ℕ} (s t : ℝ≥0) :
    freeHeatCLM (d := d) (s + t) = (freeHeatCLM s).comp (freeHeatCLM t) := by
  apply ContinuousLinearMap.ext
  intro f
  exact freeHeat_add_time s t f

end HighDimensionalNeumannPolya
