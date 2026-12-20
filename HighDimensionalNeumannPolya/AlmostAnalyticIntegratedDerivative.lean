module

public import HighDimensionalNeumannPolya.AlmostAnalyticBoundaryCorrection

/-!
The actual cutoff extension has an integrable anti-holomorphic derivative
on every horizontal slice. Its L1 norm vanishes to the Taylor order,
with an explicit coefficient polynomial in the inverse strip height.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HighDimensionalNeumannPolya

def densityDerivativeL1 (f : ℝ → ℂ) (a : ℕ) : ℝ :=
  ∫ s : ℝ, ‖iteratedDeriv a f s‖

theorem densityDerivativeL1_nonneg (f : ℝ → ℂ) (a : ℕ) :
    0 ≤ densityDerivativeL1 f a :=
  integral_nonneg fun _ => norm_nonneg _

theorem integrable_iteratedDeriv_of_compact_smooth {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (a : ℕ) :
    Integrable (iteratedDeriv a f) :=
  (smooth_iteratedDeriv hf a).continuous.integrable_of_hasCompactSupport
    (compactSupport_iteratedDeriv hc a)

theorem deriv_cutoff_eq_zero_of_one_near_zero {χ : ℝ → ℝ} {r v : ℝ}
    (hχ : ∀ x ∈ Icc (0 : ℝ) r, χ x = 1) (hv : v ∈ Ioo (0 : ℝ) r) :
    deriv χ v = 0 := by
  have he : χ =ᶠ[𝓝 v] fun _ => (1 : ℝ) := by
    filter_upwards [Ioo_mem_nhds hv.1 hv.2] with x hx
    exact hχ x ⟨hx.1.le, hx.2.le⟩
  simpa using he.deriv_eq

theorem cutoff_derivative_height_bound {χ : ℝ → ℝ} {B r U u : ℝ}
    (hB : 0 ≤ B) (hr : 0 < r) (hU : 0 < U) (hu : 0 < u) (huU : u ≤ U)
    (hχ : ∀ x ∈ Icc (0 : ℝ) r, χ x = 1)
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, |deriv χ x| ≤ B) (N : ℕ) :
    |deriv χ (u / U) / U| ≤
      (B / U) * ((r * U) ^ N)⁻¹ * u ^ N := by
  have hrU : 0 < r * U := mul_pos hr hU
  by_cases hsmall : u < r * U
  · rw [deriv_cutoff_eq_zero_of_one_near_zero hχ
      ⟨div_pos hu hU, (div_lt_iff₀ hU).mpr hsmall⟩, zero_div, abs_zero]
    positivity
  · have hp : (r * U) ^ N ≤ u ^ N :=
      pow_le_pow_left₀ hrU.le (le_of_not_gt hsmall) N
    have hpow : 1 ≤ ((r * U) ^ N)⁻¹ * u ^ N := by
      rw [mul_comm, ← div_eq_mul_inv]
      exact (one_le_div (pow_pos hrU N)).mpr hp
    calc
      _ ≤ B / U := by
        rw [abs_div, abs_of_pos hU]
        exact div_le_div_of_nonneg_right
          (hderiv _ ⟨(div_pos hu hU).le, (div_le_one hU).mpr huU⟩) hU.le
      _ ≤ (B / U) * (((r * U) ^ N)⁻¹ * u ^ N) := by
        exact le_mul_of_one_le_right (div_nonneg hB hU.le) hpow
      _ = _ := by ring

theorem almostAnalyticTaylor_horizontal_integrable {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (N : ℕ) (u : ℝ) :
    Integrable (fun s : ℝ => almostAnalyticTaylor f N ((s : ℂ) + Complex.I * u)) := by
  unfold almostAnalyticTaylor
  apply integrable_finsetSum
  intro a _
  simpa only [almostAnalyticTaylorTerm, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul,
    one_mul, sub_zero, add_zero, Complex.add_im, Complex.mul_im, zero_add] using
    (integrable_iteratedDeriv_of_compact_smooth hf hc a).const_mul
      ((a.factorial : ℂ)⁻¹ * (Complex.I * u) ^ a)

theorem almostAnalyticExtension_anti_horizontal_integrable
    {f : ℝ → ℂ} {χ : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hχ : ContDiff ℝ ∞ χ)
    (N : ℕ) (U u : ℝ) :
    Integrable (fun s : ℝ =>
      antiHolomorphicDerivative (almostAnalyticExtension f χ N U)
        ((s : ℂ) + Complex.I * u)) := by
  have ht := almostAnalyticTaylor_horizontal_integrable hf hc N u
  have hd := integrable_iteratedDeriv_of_compact_smooth hf hc (N + 1)
  have hh := (hd.const_mul ((χ (u / U) : ℂ) * Complex.I *
    (N.factorial : ℂ)⁻¹ * (Complex.I * u) ^ N)).sub
      (ht.const_mul ((deriv χ (u / U) / U : ℝ) : ℂ))
  change Integrable (fun s : ℝ => (χ (u / U) : ℂ) * Complex.I *
    (N.factorial : ℂ)⁻¹ * (Complex.I * u) ^ N * iteratedDeriv (N + 1) f s -
      ((deriv χ (u / U) / U : ℝ) : ℂ) *
        almostAnalyticTaylor f N ((s : ℂ) + Complex.I * u)) at hh
  simp_rw [almostAnalyticExtension_antiHolomorphicDerivative hf hχ]
  simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero,
    Complex.add_im, Complex.mul_im, zero_add, ← mul_assoc] using hh

def almostAnalyticL1Coefficient (f : ℝ → ℂ) (N : ℕ) (A B r U : ℝ) : ℝ :=
  A * (N.factorial : ℝ)⁻¹ * densityDerivativeL1 f (N + 1) +
    (B / U) * ((r * U) ^ N)⁻¹ *
      ∑ a ∈ Finset.range (N + 1), (a.factorial : ℝ)⁻¹ * densityDerivativeL1 f a

theorem integral_norm_almostAnalyticExtension_anti_le
    {f : ℝ → ℂ} {χ : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hχ : ContDiff ℝ ∞ χ)
    {A B r U u : ℝ} (_hA : 0 ≤ A) (hB : 0 ≤ B)
    (hr : 0 < r) (hU : 0 < U) (hu : 0 < u) (huU : u ≤ U) (hu₁ : u ≤ 1)
    (hcut : ∀ v ∈ Icc (0 : ℝ) r, χ v = 1)
    (hχbound : ∀ v ∈ Icc (0 : ℝ) 1, |χ v| ≤ A)
    (hdχbound : ∀ v ∈ Icc (0 : ℝ) 1, |deriv χ v| ≤ B) (N : ℕ) :
    (∫ s : ℝ, ‖antiHolomorphicDerivative (almostAnalyticExtension f χ N U)
      ((s : ℂ) + Complex.I * u)‖) ≤
        almostAnalyticL1Coefficient f N A B r U * u ^ N := by
  let D := (B / U) * ((r * U) ^ N)⁻¹
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hcutb : |χ (u / U)| ≤ A :=
    hχbound _ ⟨(div_pos hu hU).le, (div_le_one hU).mpr huU⟩
  have hdcutb : |deriv χ (u / U) / U| ≤ D * u ^ N :=
    cutoff_derivative_height_bound hB hr hU hu huU hcut hdχbound N
  have hi (a : ℕ) : Integrable (fun s : ℝ => ‖iteratedDeriv a f s‖) :=
    (integrable_iteratedDeriv_of_compact_smooth hf hc a).norm
  have hsumi : Integrable (fun s : ℝ => ∑ a ∈ Finset.range (N + 1),
      (a.factorial : ℝ)⁻¹ * ‖iteratedDeriv a f s‖) :=
    integrable_finsetSum _ fun a _ => (hi a).const_mul _
  have hmajor : Integrable (fun s : ℝ =>
      (A * (N.factorial : ℝ)⁻¹ * ‖iteratedDeriv (N + 1) f s‖ +
        D * ∑ a ∈ Finset.range (N + 1),
          (a.factorial : ℝ)⁻¹ * ‖iteratedDeriv a f s‖) * u ^ N) :=
    ((hi (N + 1)).const_mul _ |>.add (hsumi.const_mul D)).mul_const _
  calc
    _ ≤ ∫ s : ℝ,
        (A * (N.factorial : ℝ)⁻¹ * ‖iteratedDeriv (N + 1) f s‖ +
          D * ∑ a ∈ Finset.range (N + 1),
            (a.factorial : ℝ)⁻¹ * ‖iteratedDeriv a f s‖) * u ^ N := by
      apply integral_mono
        (almostAnalyticExtension_anti_horizontal_integrable hf hc hχ N U u).norm hmajor
      intro s
      have hb := norm_almostAnalyticExtension_antiHolomorphicDerivative_le hf hχ N U
        ((s : ℂ) + Complex.I * u)
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero,
        Complex.add_im, Complex.mul_im, zero_add, abs_of_pos hu] at hb
      apply hb.trans
      have hsum : (∑ a ∈ Finset.range (N + 1),
          (a.factorial : ℝ)⁻¹ * u ^ a * ‖iteratedDeriv a f s‖) ≤
          ∑ a ∈ Finset.range (N + 1),
            (a.factorial : ℝ)⁻¹ * ‖iteratedDeriv a f s‖ := by
        apply Finset.sum_le_sum
        intro a _
        simpa only [mul_one] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_one₀ hu.le hu₁)
            (inv_nonneg.mpr (Nat.cast_nonneg a.factorial))) (norm_nonneg _)
      have hfirst := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcutb
            (inv_nonneg.mpr (Nat.cast_nonneg N.factorial))) (pow_nonneg hu.le N))
        (norm_nonneg (iteratedDeriv (N + 1) f s))
      have hsecond := mul_le_mul hdcutb hsum
        (Finset.sum_nonneg fun _ _ => by positivity)
        (mul_nonneg hD (pow_nonneg hu.le N))
      exact (add_le_add hfirst hsecond).trans_eq (by ring)
    _ = almostAnalyticL1Coefficient f N A B r U * u ^ N := by
      rw [integral_mul_const, integral_add ((hi (N + 1)).const_mul _)
        (hsumi.const_mul _), integral_const_mul, integral_const_mul,
        integral_finsetSum _ (fun a _ => (hi a).const_mul _)]
      simp_rw [integral_const_mul]
      rfl

def almostAnalyticL1HeightCoefficient (f : ℝ → ℂ) (N : ℕ) (A B r : ℝ) : ℝ :=
  A * (N.factorial : ℝ)⁻¹ * densityDerivativeL1 f (N + 1) +
    B * (r ^ N)⁻¹ *
      ∑ a ∈ Finset.range (N + 1), (a.factorial : ℝ)⁻¹ * densityDerivativeL1 f a

theorem almostAnalyticL1HeightCoefficient_nonneg (f : ℝ → ℂ) (N : ℕ)
    {A B r : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 ≤ r) :
    0 ≤ almostAnalyticL1HeightCoefficient f N A B r := by
  unfold almostAnalyticL1HeightCoefficient
  exact add_nonneg (mul_nonneg (mul_nonneg hA
    (inv_nonneg.mpr (Nat.cast_nonneg _))) (densityDerivativeL1_nonneg _ _))
    (mul_nonneg (mul_nonneg hB (inv_nonneg.mpr (pow_nonneg hr _)))
      (Finset.sum_nonneg fun _ _ => mul_nonneg
        (inv_nonneg.mpr (Nat.cast_nonneg _)) (densityDerivativeL1_nonneg _ _)))

theorem almostAnalyticL1Coefficient_le_inverse_height (f : ℝ → ℂ) (N : ℕ)
    {A B r U : ℝ} (hA : 0 ≤ A) (hU : 0 < U) (hU₁ : U ≤ 1) :
    almostAnalyticL1Coefficient f N A B r U ≤
      almostAnalyticL1HeightCoefficient f N A B r * (U ^ (N + 1))⁻¹ := by
  have hinv : 1 ≤ (U ^ (N + 1))⁻¹ := by
    exact (one_le_inv₀ (pow_pos hU _)).mpr (pow_le_one₀ hU.le hU₁)
  have hfirst : 0 ≤ A * (N.factorial : ℝ)⁻¹ * densityDerivativeL1 f (N + 1) :=
    mul_nonneg (mul_nonneg hA (inv_nonneg.mpr (Nat.cast_nonneg _)))
      (densityDerivativeL1_nonneg _ _)
  have hsecond : (B / U) * ((r * U) ^ N)⁻¹ =
      B * (r ^ N)⁻¹ * (U ^ (N + 1))⁻¹ := by
    simp only [div_eq_mul_inv, mul_pow, pow_succ, mul_inv_rev]
    ring
  unfold almostAnalyticL1Coefficient almostAnalyticL1HeightCoefficient
  rw [hsecond, add_mul]
  exact add_le_add (le_mul_of_one_le_right hfirst hinv) (le_of_eq (by ring))

theorem exists_integral_norm_almostAnalyticExtension_anti_height_bound
    {f : ℝ → ℂ} {χ : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hχ : ContDiff ℝ ∞ χ)
    {r : ℝ} (hr : 0 < r) (hcut : ∀ v ∈ Icc (0 : ℝ) r, χ v = 1) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ U ∈ Ioc (0 : ℝ) 1, ∀ u ∈ Ioc (0 : ℝ) U,
      (∫ s : ℝ, ‖antiHolomorphicDerivative (almostAnalyticExtension f χ N U)
        ((s : ℂ) + Complex.I * u)‖) ≤ C * (U ^ (N + 1))⁻¹ * u ^ N := by
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hχ.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((smooth_iteratedDeriv hχ 1).continuous.continuousOn (s := Icc (0 : ℝ) 1))
  have hχbound : ∀ v ∈ Icc (0 : ℝ) 1, |χ v| ≤ |A| := by
    intro v hv
    calc
      _ ≤ A := by simpa only [Real.norm_eq_abs] using hA v hv
      _ ≤ |A| := le_abs_self _
  have hdχbound : ∀ v ∈ Icc (0 : ℝ) 1, |deriv χ v| ≤ |B| := by
    intro v hv
    calc
      _ ≤ B := by simpa only [iteratedDeriv_one, Real.norm_eq_abs] using hB v hv
      _ ≤ |B| := le_abs_self _
  let C := almostAnalyticL1HeightCoefficient f N |A| |B| r + 1
  have hC : 0 < C := by
    have := almostAnalyticL1HeightCoefficient_nonneg f N
      (abs_nonneg A) (abs_nonneg B) hr.le
    dsimp only [C]
    linarith
  refine ⟨C, hC, ?_⟩
  intro U hU u hu
  calc
    _ ≤ almostAnalyticL1Coefficient f N |A| |B| r U * u ^ N :=
      integral_norm_almostAnalyticExtension_anti_le hf hc hχ (abs_nonneg _) (abs_nonneg _)
        hr hU.1 hu.1 hu.2 (hu.2.trans hU.2) hcut hχbound hdχbound N
    _ ≤ almostAnalyticL1HeightCoefficient f N |A| |B| r *
        (U ^ (N + 1))⁻¹ * u ^ N :=
      mul_le_mul_of_nonneg_right
        (almostAnalyticL1Coefficient_le_inverse_height f N (abs_nonneg _) hU.1 hU.2)
        (pow_nonneg hu.1.le _)
    _ ≤ C * (U ^ (N + 1))⁻¹ * u ^ N :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith)
          (inv_nonneg.mpr (pow_nonneg hU.1.le _))) (pow_nonneg hu.1.le _)

end HighDimensionalNeumannPolya
