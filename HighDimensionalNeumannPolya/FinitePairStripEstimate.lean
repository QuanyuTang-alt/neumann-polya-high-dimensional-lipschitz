module

public import HighDimensionalNeumannPolya.UniformDensityDerivativeBudget

/-!
The elementary strip estimate for finite-dimensional spectral averaging.
The density cost retains the height weight of each derivative, and the
cutoff constant is chosen before the density, height and holomorphic
function. Both inverse powers one and two use Taylor order two.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HighDimensionalNeumannPolya

def scaledDensityDerivativeCost (f : ℝ → ℂ) (N : ℕ) (U : ℝ) : ℝ :=
  ∑ a ∈ Finset.range (N + 2), U ^ a * densityDerivativeL1 f a

theorem scaledDensityDerivativeCost_nonneg (f : ℝ → ℂ) (N : ℕ)
    {U : ℝ} (hU : 0 ≤ U) : 0 ≤ scaledDensityDerivativeCost f N U :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hU _) (densityDerivativeL1_nonneg _ _)

theorem scaledDensityDerivativeCost_term_le (f : ℝ → ℂ) (N : ℕ)
    {U : ℝ} (hU : 0 ≤ U) (a : ℕ) (ha : a ≤ N + 1) :
    U ^ a * densityDerivativeL1 f a ≤ scaledDensityDerivativeCost f N U := by
  unfold scaledDensityDerivativeCost
  exact Finset.single_le_sum (s := Finset.range (N + 2)) (a := a)
    (f := fun k => U ^ k * densityDerivativeL1 f k)
    (fun _ _ => mul_nonneg (pow_nonneg hU _) (densityDerivativeL1_nonneg _ _))
    (Finset.mem_range.mpr (by omega))

def scaledAlmostAnalyticL1Coefficient (f : ℝ → ℂ) (N : ℕ) (A B r U : ℝ) : ℝ :=
  A * (N.factorial : ℝ)⁻¹ * densityDerivativeL1 f (N + 1) +
    (B / U) * ((r * U) ^ N)⁻¹ *
      ∑ a ∈ Finset.range (N + 1), (a.factorial : ℝ)⁻¹ * U ^ a * densityDerivativeL1 f a

theorem integral_norm_almostAnalyticExtension_anti_scaled_le
    {f : ℝ → ℂ} {χ : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hχ : ContDiff ℝ ∞ χ)
    {A B r U u : ℝ} (_hA : 0 ≤ A) (hB : 0 ≤ B)
    (hr : 0 < r) (hU : 0 < U) (hu : 0 < u) (huU : u ≤ U)
    (hcut : ∀ v ∈ Icc (0 : ℝ) r, χ v = 1)
    (hχbound : ∀ v ∈ Icc (0 : ℝ) 1, |χ v| ≤ A)
    (hdχbound : ∀ v ∈ Icc (0 : ℝ) 1, |deriv χ v| ≤ B) (N : ℕ) :
    (∫ s : ℝ, ‖antiHolomorphicDerivative (almostAnalyticExtension f χ N U)
      ((s : ℂ) + Complex.I * u)‖) ≤
        scaledAlmostAnalyticL1Coefficient f N A B r U * u ^ N := by
  let D := (B / U) * ((r * U) ^ N)⁻¹
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hcutb := hχbound _ ⟨(div_pos hu hU).le, (div_le_one hU).mpr huU⟩
  have hdcutb : |deriv χ (u / U) / U| ≤ D * u ^ N :=
    cutoff_derivative_height_bound hB hr hU hu huU hcut hdχbound N
  have hi (a : ℕ) : Integrable (fun s : ℝ => ‖iteratedDeriv a f s‖) :=
    (integrable_iteratedDeriv_of_compact_smooth hf hc a).norm
  have hsumi : Integrable (fun s : ℝ => ∑ a ∈ Finset.range (N + 1),
      (a.factorial : ℝ)⁻¹ * U ^ a * ‖iteratedDeriv a f s‖) :=
    integrable_finsetSum _ fun a _ => (hi a).const_mul _
  have hmajor : Integrable (fun s : ℝ =>
      (A * (N.factorial : ℝ)⁻¹ * ‖iteratedDeriv (N + 1) f s‖ +
        D * ∑ a ∈ Finset.range (N + 1),
          (a.factorial : ℝ)⁻¹ * U ^ a * ‖iteratedDeriv a f s‖) * u ^ N) :=
    ((hi (N + 1)).const_mul _ |>.add (hsumi.const_mul D)).mul_const _
  calc
    _ ≤ ∫ s : ℝ,
        (A * (N.factorial : ℝ)⁻¹ * ‖iteratedDeriv (N + 1) f s‖ +
          D * ∑ a ∈ Finset.range (N + 1),
            (a.factorial : ℝ)⁻¹ * U ^ a * ‖iteratedDeriv a f s‖) * u ^ N := by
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
            (a.factorial : ℝ)⁻¹ * U ^ a * ‖iteratedDeriv a f s‖ := by
        apply Finset.sum_le_sum
        intro a _
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le huU a)
            (by positivity)) (norm_nonneg _)
      have hfirst := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcutb
            (inv_nonneg.mpr (Nat.cast_nonneg N.factorial))) (pow_nonneg hu.le N))
        (norm_nonneg (iteratedDeriv (N + 1) f s))
      have hsecond := mul_le_mul hdcutb hsum
        (Finset.sum_nonneg fun _ _ => by positivity)
        (mul_nonneg hD (pow_nonneg hu.le N))
      exact (add_le_add hfirst hsecond).trans_eq (by ring)
    _ = scaledAlmostAnalyticL1Coefficient f N A B r U * u ^ N := by
      rw [integral_mul_const, integral_add ((hi (N + 1)).const_mul _)
        (hsumi.const_mul _), integral_const_mul, integral_const_mul,
        integral_finsetSum _ (fun a _ => (hi a).const_mul _)]
      simp_rw [integral_const_mul]
      rfl

theorem inverse_factorial_le_one (a : ℕ) : (a.factorial : ℝ)⁻¹ ≤ 1 := by
  have ha : (1 : ℝ) ≤ a.factorial := by exact_mod_cast Nat.factorial_pos a
  simpa only [inv_one] using
    (inv_le_inv₀ (Nat.cast_pos.mpr (Nat.factorial_pos a)) zero_lt_one).mpr ha

theorem scaledAlmostAnalyticL1Coefficient_le_cost (f : ℝ → ℂ) (N : ℕ)
    {A B r U : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 < r) (hU : 0 < U) :
    scaledAlmostAnalyticL1Coefficient f N A B r U ≤
      (A + B * (r ^ N)⁻¹ * (N + 1)) *
        scaledDensityDerivativeCost f N U * (U ^ (N + 1))⁻¹ := by
  let D := scaledDensityDerivativeCost f N U
  have hD := scaledDensityDerivativeCost_nonneg f N hU.le
  have htop := scaledDensityDerivativeCost_term_le f N hU.le (N + 1) le_rfl
  have hder : densityDerivativeL1 f (N + 1) ≤ D * (U ^ (N + 1))⁻¹ := by
    apply (le_div_iff₀ (pow_pos hU _)).mpr
    simpa only [mul_comm, div_eq_mul_inv, D] using htop
  have hsum : (∑ a ∈ Finset.range (N + 1),
      (a.factorial : ℝ)⁻¹ * U ^ a * densityDerivativeL1 f a) ≤ (N + 1 : ℕ) * D := by
    calc
      _ ≤ ∑ _a ∈ Finset.range (N + 1), D := by
        apply Finset.sum_le_sum
        intro a ha
        exact ((mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (inverse_factorial_le_one a) (pow_nonneg hU.le _))
          (densityDerivativeL1_nonneg _ _)).trans_eq (by ring)).trans
            (scaledDensityDerivativeCost_term_le f N hU.le a (by
              exact (Finset.mem_range.mp ha).le))
      _ = _ := by simp
  have hc : (B / U) * ((r * U) ^ N)⁻¹ =
      B * (r ^ N)⁻¹ * (U ^ (N + 1))⁻¹ := by
    simp only [div_eq_mul_inv, mul_pow, pow_succ, mul_inv_rev]
    ring
  unfold scaledAlmostAnalyticL1Coefficient
  have hfirst : A * (N.factorial : ℝ)⁻¹ * densityDerivativeL1 f (N + 1) ≤
      A * (D * (U ^ (N + 1))⁻¹) := by
    apply (mul_le_mul (mul_le_mul_of_nonneg_left (inverse_factorial_le_one N) hA)
      hder (densityDerivativeL1_nonneg _ _) (by positivity)).trans_eq
    ring
  have hsecond := mul_le_mul_of_nonneg_left hsum
    (show 0 ≤ (B / U) * ((r * U) ^ N)⁻¹ by positivity)
  exact (add_le_add hfirst hsecond).trans_eq (by
    rw [hc]
    dsimp only [D]
    simp only [Nat.cast_add, Nat.cast_one]
    ring)

theorem exists_uniform_scaled_density_anti_height_bound
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {r : ℝ}
    (hr : 0 < r) (hcut : ∀ v ∈ Icc (0 : ℝ) r, χ v = 1) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ U : ℝ, 0 < U → ∀ u ∈ Ioc (0 : ℝ) U,
        (∫ s : ℝ, ‖antiHolomorphicDerivative (almostAnalyticExtension f χ N U)
          ((s : ℂ) + Complex.I * u)‖) ≤
            C * scaledDensityDerivativeCost f N U * (U ^ (N + 1))⁻¹ * u ^ N := by
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hχ.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((smooth_iteratedDeriv hχ 1).continuous.continuousOn (s := Icc (0 : ℝ) 1))
  let C := |A| + |B| * (r ^ N)⁻¹ * (N + 1)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C + 1, by linarith, ?_⟩
  intro f hf hc U hU u hu
  have hχbound : ∀ v ∈ Icc (0 : ℝ) 1, |χ v| ≤ |A| := by
    intro v hv
    exact (show |χ v| ≤ A by simpa only [Real.norm_eq_abs] using hA v hv).trans
      (le_abs_self A)
  have hdχbound : ∀ v ∈ Icc (0 : ℝ) 1, |deriv χ v| ≤ |B| := by
    intro v hv
    exact (show |deriv χ v| ≤ B by
      simpa only [iteratedDeriv_one, Real.norm_eq_abs] using hB v hv).trans (le_abs_self B)
  calc
    _ ≤ scaledAlmostAnalyticL1Coefficient f N |A| |B| r U * u ^ N :=
      integral_norm_almostAnalyticExtension_anti_scaled_le hf hc hχ (abs_nonneg _) (abs_nonneg _)
        hr hU hu.1 hu.2 hcut hχbound hdχbound N
    _ ≤ C * scaledDensityDerivativeCost f N U * (U ^ (N + 1))⁻¹ * u ^ N :=
      mul_le_mul_of_nonneg_right
        (scaledAlmostAnalyticL1Coefficient_le_cost f N (abs_nonneg _) (abs_nonneg _) hr hU)
        (pow_nonneg hu.1.le _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : C ≤ C + 1)
        (scaledDensityDerivativeCost_nonneg f N hU.le)) (by positivity))
          (pow_nonneg hu.1.le _)

theorem orderTwo_strip_height_factor_le {U : ℝ} (hU : 0 < U)
    {q : ℕ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    (U ^ 3)⁻¹ * (U ^ (2 - q + 1) / ((2 - q : ℕ) + 1 : ℝ)) ≤ U⁻¹ ^ q := by
  interval_cases q
  · norm_num
    field_simp [hU.ne']
    nlinarith
  · norm_num
    field_simp [hU.ne']
    norm_num

theorem exists_finitePair_strip_im_boundary_estimate
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {r : ℝ}
    (hr : 0 < r) (hcut : ∀ v ∈ Icc (0 : ℝ) r, χ v = 1) (hχtop : χ 1 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ →
      ∀ U : ℝ, 0 < U → U ≤ 1 → ∀ q : ℕ, 1 ≤ q → q ≤ 2 →
        ∀ x y : ℝ, x ≤ y → x ∉ tsupport ρ → y ∉ tsupport ρ →
          ∀ B : ℝ, 0 ≤ B → ∀ L : ℂ → ℂ,
            (∀ s ∈ Icc x y, ∀ u ∈ Ioc (0 : ℝ) U,
              DifferentiableAt ℂ L ((s : ℂ) + u * Complex.I)) →
            (∀ u ∈ Ioc (0 : ℝ) U, ∀ s ∈ Icc x y,
              ‖L ((s : ℂ) + u * Complex.I)‖ ≤ B * u⁻¹ ^ q) →
              ∀ A : ℝ, Tendsto (fun u : ℝ => ∫ s in Icc x y,
                (realDensityAlmostAnalyticExtension ρ χ 2 U ((s : ℂ) + Complex.I * u) *
                  L ((s : ℂ) + Complex.I * u)).im) (𝓝[>] 0) (𝓝 A) →
                  |A| ≤ C * B * U⁻¹ ^ q *
                    scaledDensityDerivativeCost (fun s => (ρ s : ℂ)) 2 U := by
  obtain ⟨C, hC, hanti⟩ := exists_uniform_scaled_density_anti_height_bound hχ hr hcut 2
  refine ⟨C, hC, ?_⟩
  intro ρ hρ hc U hU _hU1 q hq1 hq2 x y hxy hleft hright B hB L hL hnorm A hlim
  have hf : ContDiff ℝ ∞ (fun s => (ρ s : ℂ)) := Complex.ofRealCLM.contDiff.comp hρ
  have hD := scaledDensityDerivativeCost_nonneg (fun s => (ρ s : ℂ)) 2 hU.le
  have hbound := almostAnalytic_density_boundary_bound_of_anti hρ hc hχ hχtop
    (mul_nonneg hC.le hD) hB hU hxy hleft hright 2 q hq2
    (hanti _ hf (compactSupport_real_to_complex hc) U hU) hL hnorm hlim
  calc
    _ ≤ B * (C * scaledDensityDerivativeCost (fun s => (ρ s : ℂ)) 2 U) *
        (U ^ 3)⁻¹ * (U ^ (2 - q + 1) / ((2 - q : ℕ) + 1 : ℝ)) := hbound
    _ = (C * B * scaledDensityDerivativeCost (fun s => (ρ s : ℂ)) 2 U) *
        ((U ^ 3)⁻¹ * (U ^ (2 - q + 1) / ((2 - q : ℕ) + 1 : ℝ))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (orderTwo_strip_height_factor_le hU hq1 hq2)
      (mul_nonneg (mul_nonneg hC.le hB) hD)).trans_eq (by ac_rfl)

theorem exists_finitePair_strip_complex_boundary_estimate
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {r : ℝ}
    (hr : 0 < r) (hcut : ∀ v ∈ Icc (0 : ℝ) r, χ v = 1) (hχtop : χ 1 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ U : ℝ, 0 < U → U ≤ 1 → ∀ q : ℕ, 1 ≤ q → q ≤ 2 →
        ∀ x y : ℝ, x ≤ y → x ∉ tsupport f → y ∉ tsupport f →
          ∀ B : ℝ, 0 ≤ B → ∀ L : ℂ → ℂ,
            (∀ s ∈ Icc x y, ∀ u ∈ Ioc (0 : ℝ) U,
              DifferentiableAt ℂ L ((s : ℂ) + u * Complex.I)) →
            (∀ u ∈ Ioc (0 : ℝ) U, ∀ s ∈ Icc x y,
              ‖L ((s : ℂ) + u * Complex.I)‖ ≤ B * u⁻¹ ^ q) →
              ∀ A : ℂ, Tendsto (fun u : ℝ => ∫ s in Icc x y,
                almostAnalyticExtension f χ 2 U ((s : ℂ) + Complex.I * u) *
                  L ((s : ℂ) + Complex.I * u)) (𝓝[>] 0) (𝓝 A) →
                  ‖A‖ ≤ C * B * U⁻¹ ^ q * scaledDensityDerivativeCost f 2 U := by
  obtain ⟨C, hC, hanti⟩ := exists_uniform_scaled_density_anti_height_bound hχ hr hcut 2
  refine ⟨C, hC, ?_⟩
  intro f hf hc U hU _hU1 q hq1 hq2 x y hxy hleft hright B hB L hL hnorm A hlim
  have hD := scaledDensityDerivativeCost_nonneg f 2 hU.le
  apply le_of_tendsto hlim.norm
  have hsmall : ∀ᶠ η : ℝ in 𝓝[>] 0, η ≤ U :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds hU)).mono fun _ h => h.le
  filter_upwards [hsmall, self_mem_nhdsWithin] with η hηU hη
  have hbound := almostAnalytic_bottom_bound_of_anti hf hc hχ hχtop
    (mul_nonneg hC.le hD) hB hU hη hηU hxy hleft hright 2 q hq2
    (hanti f hf hc U hU)
    (fun s hs u hu => hL s hs u ⟨hη.trans_le hu.1, hu.2⟩)
    (fun u hu s hs => hnorm u ⟨hη.trans hu.1, hu.2⟩ s hs)
  have he : (∫ s in Icc x y, almostAnalyticExtension f χ 2 U
      ((s : ℂ) + Complex.I * η) * L ((s : ℂ) + Complex.I * η)) =
      ∫ s : ℝ in x..y, almostAnalyticExtension f χ 2 U
        ((s : ℂ) + η * Complex.I) * L ((s : ℂ) + η * Complex.I) := by
    simp only [intervalIntegral.integral_of_le hxy, integral_Icc_eq_integral_Ioc,
      mul_comm Complex.I]
  rw [he]
  calc
    _ ≤ B * (C * scaledDensityDerivativeCost f 2 U) * (U ^ 3)⁻¹ *
        (U ^ (2 - q + 1) / ((2 - q : ℕ) + 1 : ℝ)) := hbound
    _ = (C * B * scaledDensityDerivativeCost f 2 U) *
        ((U ^ 3)⁻¹ * (U ^ (2 - q + 1) / ((2 - q : ℕ) + 1 : ℝ))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (orderTwo_strip_height_factor_le hU hq1 hq2)
      (mul_nonneg (mul_nonneg hC.le hB) hD)).trans_eq (by ac_rfl)

theorem scaledDensityDerivativeCost_real (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (N : ℕ) (U : ℝ) :
    scaledDensityDerivativeCost (fun s => (ρ s : ℂ)) N U =
      ∑ a ∈ Finset.range (N + 2), U ^ a * ∫ s : ℝ, |iteratedDeriv a ρ s| := by
  simp only [scaledDensityDerivativeCost, densityDerivativeL1,
    iteratedDeriv_real_to_complex hρ, Complex.norm_real, Real.norm_eq_abs]

end HighDimensionalNeumannPolya
