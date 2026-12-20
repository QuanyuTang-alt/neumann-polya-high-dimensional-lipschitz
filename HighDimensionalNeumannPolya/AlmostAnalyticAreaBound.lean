module

public import HighDimensionalNeumannPolya.AlmostAnalyticIntegratedDerivative
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
The actual anti-holomorphic extension derivative absorbs an inverse
power bound on the logarithmic error, first on horizontal slices and
then over the strip. The integration constants use the actual density.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HighDimensionalNeumannPolya

theorem inverse_height_power_mul_power {u : ℝ} (hu : u ≠ 0)
    {q N : ℕ} (hq : q ≤ N) :
    u⁻¹ ^ q * u ^ N = u ^ (N - q) := by
  have hp : u ^ N = u ^ (N - q) * u ^ q := by
    rw [← pow_add, Nat.sub_add_cancel hq]
  calc
    _ = u ^ (N - q) * (u⁻¹ ^ q * u ^ q) := by rw [hp]; ring
    _ = _ := by rw [← mul_pow, inv_mul_cancel₀ hu, one_pow, mul_one]

theorem norm_integral_almostAnalytic_anti_mul_le
    {f : ℝ → ℂ} {χ : ℝ → ℝ} {L : ℂ → ℂ} {K : Set ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hχ : ContDiff ℝ ∞ χ)
    (hK : MeasurableSet K) {B C U u : ℝ} (hB : 0 ≤ B) (hu : 0 < u)
    (N q : ℕ) (hq : q ≤ N)
    (hanti : (∫ s : ℝ, ‖antiHolomorphicDerivative (almostAnalyticExtension f χ N U)
      ((s : ℂ) + Complex.I * u)‖) ≤ C * u ^ N)
    (hL : ∀ s ∈ K, ‖L ((s : ℂ) + Complex.I * u)‖ ≤ B * u⁻¹ ^ q) :
    ‖∫ s in K, antiHolomorphicDerivative (almostAnalyticExtension f χ N U)
      ((s : ℂ) + Complex.I * u) * L ((s : ℂ) + Complex.I * u)‖ ≤
        B * C * u ^ (N - q) := by
  have hi := (almostAnalyticExtension_anti_horizontal_integrable hf hc hχ N U u).norm
  have hb : 0 ≤ B * u⁻¹ ^ q := mul_nonneg hB (pow_nonneg (inv_nonneg.mpr hu.le) _)
  have hmem : ∀ᵐ s : ℝ ∂volume.restrict K, s ∈ K := self_mem_ae_restrict hK
  calc
    _ ≤ ∫ s in K, (B * u⁻¹ ^ q) *
        ‖antiHolomorphicDerivative (almostAnalyticExtension f χ N U)
          ((s : ℂ) + Complex.I * u)‖ := by
      apply norm_integral_le_of_norm_le ((hi.const_mul _).integrableOn)
      filter_upwards [hmem] with s hs
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hL s hs) (norm_nonneg _)
    _ ≤ (B * u⁻¹ ^ q) * ∫ s : ℝ,
        ‖antiHolomorphicDerivative (almostAnalyticExtension f χ N U)
          ((s : ℂ) + Complex.I * u)‖ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hi (Eventually.of_forall fun _ => norm_nonneg _)) hb
    _ ≤ (B * u⁻¹ ^ q) * (C * u ^ N) := mul_le_mul_of_nonneg_left hanti hb
    _ = _ := by
      calc
        _ = B * C * (u⁻¹ ^ q * u ^ N) := by ring
        _ = _ := by rw [inverse_height_power_mul_power hu.ne' hq]

theorem exists_almostAnalytic_strip_area_bound
    {f : ℝ → ℂ} {χ : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hχ : ContDiff ℝ ∞ χ)
    {r : ℝ} (hr : 0 < r) (hcut : ∀ v ∈ Icc (0 : ℝ) r, χ v = 1)
    (N q : ℕ) (hq : q ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ U ∈ Ioc (0 : ℝ) 1, ∀ η ∈ Ioc (0 : ℝ) U,
      ∀ B : ℝ, 0 ≤ B → ∀ K : Set ℝ, MeasurableSet K → ∀ L : ℂ → ℂ,
        (∀ u ∈ Ioc η U, ∀ s ∈ K,
          ‖L ((s : ℂ) + Complex.I * u)‖ ≤ B * u⁻¹ ^ q) →
        ‖∫ u : ℝ in η..U, ∫ s in K,
          antiHolomorphicDerivative (almostAnalyticExtension f χ N U)
            ((s : ℂ) + Complex.I * u) * L ((s : ℂ) + Complex.I * u)‖ ≤
          B * C * (U ^ (N + 1))⁻¹ * (U ^ (N - q + 1) / ((N - q : ℕ) + 1 : ℝ)) := by
  obtain ⟨C, hC, hanti⟩ :=
    exists_integral_norm_almostAnalyticExtension_anti_height_bound hf hc hχ hr hcut N
  refine ⟨C, hC, ?_⟩
  intro U hU η hη B hB K hK L hL
  let D := B * C * (U ^ (N + 1))⁻¹
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg hB hC.le)
    (inv_nonneg.mpr (pow_nonneg hU.1.le _))
  calc
    _ ≤ ∫ u : ℝ in η..U, D * u ^ (N - q) := by
      apply intervalIntegral.norm_integral_le_of_norm_le hη.2 ?_
        ((continuous_const.mul (continuous_pow _)).intervalIntegrable _ _)
      exact Eventually.of_forall fun u hu => by
        change _ ≤ D * u ^ (N - q)
        have hup := hη.1.trans hu.1
        exact (norm_integral_almostAnalytic_anti_mul_le hf hc hχ hK hB hup N q hq
          (hanti U hU u ⟨hup, hu.2⟩) (hL u hu)).trans_eq (by dsimp [D]; ring)
    _ ≤ D * (U ^ (N - q + 1) / ((N - q : ℕ) + 1 : ℝ)) := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      apply mul_le_mul_of_nonneg_left _ hD
      exact div_le_div_of_nonneg_right
        (sub_le_self _ (pow_nonneg hη.1.le _)) (add_nonneg (Nat.cast_nonneg _) zero_le_one)
    _ = _ := rfl

end HighDimensionalNeumannPolya
