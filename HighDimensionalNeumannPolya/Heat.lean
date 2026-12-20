module

public import NeumannProduct.Geometry
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
The free heat operator on the actual complex Euclidean `L²` space.

Mathlib's Fourier transform has phase `exp (-2π i x · ξ)`. Accordingly,
the multiplier for `exp (t Δ)` is `exp (-4π² t |ξ|²)`.
-/

@[expose] public noncomputable section

open MeasureTheory FourierTransform
open scoped ENNReal NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct

/-- Whole-space complex `L²`, with Lebesgue measure. -/
abbrev FreeL2 (d : ℕ) := Lp (α := Point d) ℂ 2 volume

/-- Fourier multiplier of the free heat semigroup. -/
def heatSymbol {d : ℕ} (t : ℝ≥0) (ξ : Point d) : ℝ :=
  Real.exp (-(4 * Real.pi ^ 2 * (t : ℝ) * ‖ξ‖ ^ 2))

theorem heatSymbol_zero {d : ℕ} (ξ : Point d) :
    heatSymbol 0 ξ = 1 := by
  simp only [heatSymbol, NNReal.coe_zero, mul_zero, zero_mul, neg_zero,
    Real.exp_zero]

theorem heatSymbol_add {d : ℕ} (s t : ℝ≥0) (ξ : Point d) :
    heatSymbol (s + t) ξ = heatSymbol s ξ * heatSymbol t ξ := by
  unfold heatSymbol
  rw [NNReal.coe_add, ← Real.exp_add]
  congr 1
  ring

theorem heatSymbol_pos {d : ℕ} (t : ℝ≥0) (ξ : Point d) :
    0 < heatSymbol t ξ :=
  Real.exp_pos _

theorem heatSymbol_le_one {d : ℕ} (t : ℝ≥0) (ξ : Point d) :
    heatSymbol t ξ ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact neg_nonpos.mpr (by positivity)

theorem heatSymbol_lt_one {d : ℕ} {t : ℝ≥0} (ht : 0 < t)
    {ξ : Point d} (hξ : ξ ≠ 0) : heatSymbol t ξ < 1 := by
  apply Real.exp_lt_one_iff.mpr
  have ht' : (0 : ℝ) < t := ht
  have hnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  exact neg_neg_of_pos (by positivity)

theorem continuous_heatSymbol {d : ℕ} (t : ℝ≥0) :
    Continuous (heatSymbol (d := d) t) := by
  unfold heatSymbol
  fun_prop

theorem heatMultiplier_memLp {d : ℕ} (t : ℝ≥0) (f : FreeL2 d) :
    MemLp (fun ξ => (heatSymbol t ξ : ℂ) * f ξ) 2 volume := by
  apply (Lp.memLp f).of_le_mul (c := 1)
  · exact ((Complex.continuous_ofReal.comp
      (continuous_heatSymbol t)).aestronglyMeasurable).mul (Lp.aestronglyMeasurable f)
  · apply Filter.Eventually.of_forall
    intro ξ
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (heatSymbol_pos t ξ), one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (heatSymbol_le_one t ξ)

/-- Bounded multiplication by the real heat symbol on `L²`. -/
def heatMultiplier {d : ℕ} (t : ℝ≥0) (f : FreeL2 d) : FreeL2 d :=
  (heatMultiplier_memLp t f).toLp _

theorem heatMultiplier_coeFn {d : ℕ} (t : ℝ≥0) (f : FreeL2 d) :
    heatMultiplier t f =ᵐ[volume] fun ξ => (heatSymbol t ξ : ℂ) * f ξ :=
  (heatMultiplier_memLp t f).coeFn_toLp

theorem heatMultiplier_zero_time {d : ℕ} (f : FreeL2 d) :
    heatMultiplier 0 f = f := by
  apply Lp.ext
  filter_upwards [heatMultiplier_coeFn 0 f] with ξ hξ
  simpa only [heatSymbol_zero, Complex.ofReal_one, one_mul] using hξ

theorem heatMultiplier_add_time {d : ℕ} (s t : ℝ≥0) (f : FreeL2 d) :
    heatMultiplier (s + t) f = heatMultiplier s (heatMultiplier t f) := by
  apply Lp.ext
  filter_upwards [heatMultiplier_coeFn (s + t) f,
    heatMultiplier_coeFn s (heatMultiplier t f),
    heatMultiplier_coeFn t f] with ξ hst hs ht
  rw [hst, hs, ht, heatSymbol_add, Complex.ofReal_mul, mul_assoc]

theorem heatMultiplier_add {d : ℕ} (t : ℝ≥0) (f g : FreeL2 d) :
    heatMultiplier t (f + g) = heatMultiplier t f + heatMultiplier t g := by
  apply Lp.ext
  filter_upwards [heatMultiplier_coeFn t (f + g), heatMultiplier_coeFn t f,
    heatMultiplier_coeFn t g, Lp.coeFn_add f g,
    Lp.coeFn_add (heatMultiplier t f) (heatMultiplier t g)] with ξ hfg hf hg ha hb
  rw [hfg, ha, hb]
  change (heatSymbol t ξ : ℂ) * (f ξ + g ξ) =
    heatMultiplier t f ξ + heatMultiplier t g ξ
  rw [hf, hg, mul_add]

theorem heatMultiplier_smul {d : ℕ} (t : ℝ≥0) (a : ℂ) (f : FreeL2 d) :
    heatMultiplier t (a • f) = a • heatMultiplier t f := by
  apply Lp.ext
  filter_upwards [heatMultiplier_coeFn t (a • f), heatMultiplier_coeFn t f,
    Lp.coeFn_smul a f, Lp.coeFn_smul a (heatMultiplier t f)] with ξ haf hf ha hb
  rw [haf, ha, hb]
  change (heatSymbol t ξ : ℂ) * (a * f ξ) =
    a * heatMultiplier t f ξ
  rw [hf]
  ring

/-- The free heat operator, defined by its Euclidean Fourier multiplier. -/
def freeHeat {d : ℕ} (t : ℝ≥0) (f : FreeL2 d) : FreeL2 d :=
  𝓕⁻ (heatMultiplier t (𝓕 f))

theorem fourier_freeHeat {d : ℕ} (t : ℝ≥0) (f : FreeL2 d) :
    𝓕 (freeHeat t f) = heatMultiplier t (𝓕 f) := by
  exact fourier_fourierInv_eq _

theorem freeHeat_zero {d : ℕ} (f : FreeL2 d) : freeHeat 0 f = f := by
  rw [freeHeat, heatMultiplier_zero_time, fourierInv_fourier_eq]

theorem freeHeat_add_time {d : ℕ} (s t : ℝ≥0) (f : FreeL2 d) :
    freeHeat (s + t) f = freeHeat s (freeHeat t f) := by
  rw [freeHeat, heatMultiplier_add_time]
  conv_rhs => rw [freeHeat, fourier_freeHeat]

theorem freeHeat_add {d : ℕ} (t : ℝ≥0) (f g : FreeL2 d) :
    freeHeat t (f + g) = freeHeat t f + freeHeat t g := by
  rw [freeHeat, FourierTransform.fourier_add, heatMultiplier_add,
    FourierTransform.fourierInv_add]
  rfl

theorem freeHeat_smul {d : ℕ} (t : ℝ≥0) (a : ℂ) (f : FreeL2 d) :
    freeHeat t (a • f) = a • freeHeat t f := by
  rw [freeHeat, FourierTransform.fourier_smul, heatMultiplier_smul,
    FourierTransform.fourierInv_smul]
  rfl

theorem norm_freeHeat_le {d : ℕ} (t : ℝ≥0) (f : FreeL2 d) :
    ‖freeHeat t f‖ ≤ ‖f‖ := by
  rw [← Lp.norm_fourier_eq (freeHeat t f), fourier_freeHeat,
    ← Lp.norm_fourier_eq f]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [heatMultiplier_coeFn t (𝓕 f)] with ξ hξ
  rw [hξ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (heatSymbol_pos t ξ)]
  exact mul_le_of_le_one_left (norm_nonneg _) (heatSymbol_le_one t ξ)

/-- The free heat operator as a bounded complex-linear map. -/
def freeHeatCLM {d : ℕ} (t : ℝ≥0) : FreeL2 d →L[ℂ] FreeL2 d :=
  LinearMap.mkContinuous
    { toFun := freeHeat t
      map_add' := freeHeat_add t
      map_smul' := freeHeat_smul t }
    1 (by
      intro f
      change ‖freeHeat t f‖ ≤ 1 * ‖f‖
      rw [one_mul]
      exact norm_freeHeat_le t f)

theorem freeHeatCLM_apply {d : ℕ} (t : ℝ≥0) (f : FreeL2 d) :
    freeHeatCLM t f = freeHeat t f := rfl

theorem norm_freeHeatCLM_le_one {d : ℕ} (t : ℝ≥0) :
    ‖freeHeatCLM (d := d) t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  simpa only [freeHeatCLM_apply, one_mul] using norm_freeHeat_le t f

theorem integral_norm_sq {d : ℕ} (f : FreeL2 d) :
    ∫ ξ, ‖f ξ‖ ^ 2 = ‖f‖ ^ 2 := by
  have h := integral_re (L2.integrable_inner (𝕜 := ℂ) f f)
  rw [← L2.inner_def] at h
  simpa only [inner_self_eq_norm_sq_to_K, RCLike.re_ofReal_pow] using h

theorem integrable_norm_sq {d : ℕ} (f : FreeL2 d) :
    Integrable (fun ξ => ‖f ξ‖ ^ 2) volume := by
  have h := (L2.integrable_inner (𝕜 := ℂ) f f).re
  simpa only [inner_self_eq_norm_sq_to_K, RCLike.re_ofReal_pow] using h

theorem heatWeighted_integrable {d : ℕ} (t : ℝ≥0) (f : FreeL2 d) :
    Integrable (fun ξ => heatSymbol t ξ * ‖f ξ‖ ^ 2) volume := by
  apply (integrable_norm_sq f).mono'
  · exact (continuous_heatSymbol t).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable f).norm.pow 2)
  · apply Filter.Eventually.of_forall
    intro ξ
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (heatSymbol_pos t ξ).le (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) (heatSymbol_le_one t ξ)

/-- The real heat pairing in frequency space. -/
def heatPairing {d : ℕ} (t : ℝ≥0) (f : FreeL2 d) : ℝ :=
  ∫ ξ, heatSymbol t ξ * ‖(𝓕 f) ξ‖ ^ 2

theorem heatPairing_nonneg {d : ℕ} (t : ℝ≥0) (f : FreeL2 d) :
    0 ≤ heatPairing t f := by
  exact integral_nonneg fun ξ =>
    mul_nonneg (heatSymbol_pos t ξ).le (sq_nonneg _)

theorem heatPairing_le_norm_sq {d : ℕ} (t : ℝ≥0) (f : FreeL2 d) :
    heatPairing t f ≤ ‖f‖ ^ 2 := by
  rw [← Lp.norm_fourier_eq f, ← integral_norm_sq]
  exact integral_mono (heatWeighted_integrable t (𝓕 f))
    (integrable_norm_sq (𝓕 f)) fun ξ =>
      mul_le_of_le_one_left (sq_nonneg _) (heatSymbol_le_one t ξ)

theorem heatPairing_eq_inner {d : ℕ} (t : ℝ≥0) (f : FreeL2 d) :
    heatPairing t f = RCLike.re ⟪f, freeHeat t f⟫_ℂ := by
  rw [← Lp.inner_fourier_eq f (freeHeat t f), fourier_freeHeat,
    L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ)
      (𝓕 f) (heatMultiplier t (𝓕 f)))]
  apply integral_congr_ae
  filter_upwards [heatMultiplier_coeFn t (𝓕 f)] with ξ hξ
  rw [hξ]
  change heatSymbol t ξ * ‖(𝓕 f) ξ‖ ^ 2 =
    RCLike.re (inner ℂ ((𝓕 f) ξ)
      ((heatSymbol t ξ : ℂ) • ((𝓕 f) ξ)))
  rw [inner_smul_right, ← RCLike.ofReal_eq_complex_ofReal,
    RCLike.re_ofReal_mul, inner_self_eq_norm_sq]

theorem heatWeighted_pos {d : ℕ} (t : ℝ≥0) {f : FreeL2 d}
    (hf : f ≠ 0) :
    0 < ∫ ξ, heatSymbol t ξ * ‖f ξ‖ ^ 2 := by
  by_contra h
  have hz : (∫ ξ, heatSymbol t ξ * ‖f ξ‖ ^ 2) = 0 :=
    le_antisymm (le_of_not_gt h) (integral_nonneg fun ξ =>
      mul_nonneg (heatSymbol_pos t ξ).le (sq_nonneg _))
  have hpoint := (integral_eq_zero_iff_of_nonneg (fun ξ =>
    mul_nonneg (heatSymbol_pos t ξ).le (sq_nonneg _))
      (heatWeighted_integrable t f)).mp hz
  apply hf
  apply Lp.ext
  filter_upwards [hpoint, Lp.coeFn_zero (E := ℂ) (p := 2)
    (μ := volume (α := Point d))] with ξ hξ hzero
  rw [hzero]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hξ).resolve_left (heatSymbol_pos t ξ).ne'))

theorem heatPairing_pos {d : ℕ} (t : ℝ≥0) {f : FreeL2 d}
    (hf : f ≠ 0) : 0 < heatPairing t f := by
  apply heatWeighted_pos t
  intro h
  apply hf
  apply norm_eq_zero.mp
  rw [← Lp.norm_fourier_eq f, h, norm_zero]

theorem heatDeficit_integrable {d : ℕ} (t : ℝ≥0) (f : FreeL2 d) :
    Integrable (fun ξ => (1 - heatSymbol t ξ) * ‖f ξ‖ ^ 2) volume := by
  convert (integrable_norm_sq f).sub (heatWeighted_integrable t f) using 1
  ext ξ
  simp only [Pi.sub_apply, sub_mul, one_mul]

theorem integral_heatDeficit {d : ℕ} (t : ℝ≥0) (f : FreeL2 d) :
    (∫ ξ, (1 - heatSymbol t ξ) * ‖(𝓕 f) ξ‖ ^ 2) =
      ‖f‖ ^ 2 - heatPairing t f := by
  simp_rw [sub_mul, one_mul]
  rw [integral_sub (integrable_norm_sq (𝓕 f))
    (heatWeighted_integrable t (𝓕 f)), integral_norm_sq, Lp.norm_fourier_eq]
  rfl

theorem heatWeightedDeficit_pos {d : ℕ} (hd : 0 < d)
    {t : ℝ≥0} (ht : 0 < t) {f : FreeL2 d} (hf : f ≠ 0) :
    0 < ∫ ξ, (1 - heatSymbol t ξ) * ‖f ξ‖ ^ 2 := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hne : ∀ᵐ ξ : Point d ∂volume, ξ ≠ 0 := by
    simp [ae_iff]
  by_contra h
  have hz : (∫ ξ, (1 - heatSymbol t ξ) * ‖f ξ‖ ^ 2) = 0 :=
    le_antisymm (le_of_not_gt h) (integral_nonneg fun ξ =>
      mul_nonneg (sub_nonneg.mpr (heatSymbol_le_one t ξ)) (sq_nonneg _))
  have hpoint := (integral_eq_zero_iff_of_nonneg (fun ξ =>
    mul_nonneg (sub_nonneg.mpr (heatSymbol_le_one t ξ)) (sq_nonneg _))
      (heatDeficit_integrable t f)).mp hz
  apply hf
  apply Lp.ext
  filter_upwards [hpoint, hne, Lp.coeFn_zero (E := ℂ) (p := 2)
    (μ := volume (α := Point d))] with ξ hξ hξne hzero
  rw [hzero]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hξ).resolve_left
      (sub_pos.mpr (heatSymbol_lt_one ht hξne)).ne'))

theorem heatPairing_lt_norm_sq {d : ℕ} (hd : 0 < d)
    {t : ℝ≥0} (ht : 0 < t) {f : FreeL2 d} (hf : f ≠ 0) :
    heatPairing t f < ‖f‖ ^ 2 := by
  have hfourier : (𝓕 f : FreeL2 d) ≠ 0 := by
    intro h
    apply hf
    apply norm_eq_zero.mp
    rw [← Lp.norm_fourier_eq f, h, norm_zero]
  have h := heatWeightedDeficit_pos hd ht hfourier
  rw [integral_heatDeficit] at h
  exact sub_pos.mp h

end HighDimensionalNeumannPolya
