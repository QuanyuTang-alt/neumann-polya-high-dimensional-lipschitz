module

public import HighDimensionalNeumannPolya.AlmostAnalyticBoundaryEstimate

/-!
Explicit Cauchy--Green estimates in terms of the actual integrated
anti-holomorphic derivative. This separates the common cutoff constant
from the varying density; the density coefficient is not hidden in an
existential constant chosen after that density.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HighDimensionalNeumannPolya

theorem almostAnalytic_strip_area_bound_of_anti
    {f : ℝ → ℂ} {χ : ℝ → ℝ} {L : ℂ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hχ : ContDiff ℝ ∞ χ)
    {C B U η : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hU : 0 < U)
    (hη : 0 < η) (hηU : η ≤ U) (N q : ℕ) (hq : q ≤ N)
    (hanti : ∀ u ∈ Ioc (0 : ℝ) U,
      (∫ s : ℝ, ‖antiHolomorphicDerivative (almostAnalyticExtension f χ N U)
        ((s : ℂ) + Complex.I * u)‖) ≤ C * (U ^ (N + 1))⁻¹ * u ^ N)
    {K : Set ℝ} (hK : MeasurableSet K)
    (hL : ∀ u ∈ Ioc η U, ∀ s ∈ K,
      ‖L ((s : ℂ) + Complex.I * u)‖ ≤ B * u⁻¹ ^ q) :
    ‖∫ u : ℝ in η..U, ∫ s in K,
      antiHolomorphicDerivative (almostAnalyticExtension f χ N U)
        ((s : ℂ) + Complex.I * u) * L ((s : ℂ) + Complex.I * u)‖ ≤
      B * C * (U ^ (N + 1))⁻¹ *
        (U ^ (N - q + 1) / ((N - q : ℕ) + 1 : ℝ)) := by
  let D := B * C * (U ^ (N + 1))⁻¹
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  calc
    _ ≤ ∫ u : ℝ in η..U, D * u ^ (N - q) := by
      apply intervalIntegral.norm_integral_le_of_norm_le hηU ?_
        ((continuous_const.mul (continuous_pow _)).intervalIntegrable _ _)
      exact Eventually.of_forall fun u hu => by
        change _ ≤ D * u ^ (N - q)
        have hup := hη.trans hu.1
        exact (norm_integral_almostAnalytic_anti_mul_le hf hc hχ hK hB hup N q hq
          (hanti u ⟨hup, hu.2⟩) (hL u hu)).trans_eq (by dsimp only [D]; ring)
    _ ≤ D * (U ^ (N - q + 1) / ((N - q : ℕ) + 1 : ℝ)) := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (sub_le_self _ (pow_nonneg hη.le _))
        (add_nonneg (Nat.cast_nonneg _) zero_le_one)) hD
    _ = _ := rfl

theorem almostAnalytic_bottom_bound_of_anti
    {f : ℝ → ℂ} {χ : ℝ → ℝ} {L : ℂ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hχ : ContDiff ℝ ∞ χ)
    (hχtop : χ 1 = 0) {C B U η x y : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hU : 0 < U) (hη : 0 < η) (hηU : η ≤ U) (hxy : x ≤ y)
    (hleft : x ∉ tsupport f) (hright : y ∉ tsupport f)
    (N q : ℕ) (hq : q ≤ N)
    (hanti : ∀ u ∈ Ioc (0 : ℝ) U,
      (∫ s : ℝ, ‖antiHolomorphicDerivative (almostAnalyticExtension f χ N U)
        ((s : ℂ) + Complex.I * u)‖) ≤ C * (U ^ (N + 1))⁻¹ * u ^ N)
    (hL : ∀ s ∈ Icc x y, ∀ u ∈ Icc η U,
      DifferentiableAt ℂ L ((s : ℂ) + u * Complex.I))
    (hnorm : ∀ u ∈ Ioc η U, ∀ s ∈ Icc x y,
      ‖L ((s : ℂ) + u * Complex.I)‖ ≤ B * u⁻¹ ^ q) :
    ‖∫ s : ℝ in x..y, almostAnalyticExtension f χ N U
      ((s : ℂ) + η * Complex.I) * L ((s : ℂ) + η * Complex.I)‖ ≤
      B * C * (U ^ (N + 1))⁻¹ *
        (U ^ (N - q + 1) / ((N - q : ℕ) + 1 : ℝ)) := by
  rw [almostAnalytic_bottom_eq_area hf hχ hχtop N hxy hη hηU hleft hright hL,
    almostAnalytic_area_integral_swap hf hχ N U hxy hηU hL]
  have he : (∫ u : ℝ in η..U, ∫ s : ℝ in x..y,
      antiHolomorphicDerivative (almostAnalyticExtension f χ N U)
        ((s : ℂ) + u * Complex.I) * L ((s : ℂ) + u * Complex.I)) =
      ∫ u : ℝ in η..U, ∫ s in Icc x y,
        antiHolomorphicDerivative (almostAnalyticExtension f χ N U)
          ((s : ℂ) + Complex.I * u) * L ((s : ℂ) + Complex.I * u) := by
    simp_rw [intervalIntegral.integral_of_le hxy, integral_Icc_eq_integral_Ioc,
      mul_comm Complex.I]
  rw [he]
  exact almostAnalytic_strip_area_bound_of_anti hf hc hχ hC hB hU hη hηU N q hq hanti
    measurableSet_Icc (fun u hu s hs => by
      simpa only [mul_comm Complex.I] using hnorm u hu s hs)

theorem almostAnalytic_density_boundary_bound_of_anti
    {ρ χ : ℝ → ℝ} {L : ℂ → ℂ} {C B U x y A : ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (hχ : ContDiff ℝ ∞ χ)
    (hχtop : χ 1 = 0) (hC : 0 ≤ C) (hB : 0 ≤ B) (hU : 0 < U) (hxy : x ≤ y)
    (hleft : x ∉ tsupport ρ) (hright : y ∉ tsupport ρ)
    (N q : ℕ) (hq : q ≤ N)
    (hanti : ∀ u ∈ Ioc (0 : ℝ) U,
      (∫ s : ℝ, ‖antiHolomorphicDerivative
        (almostAnalyticExtension (fun s => (ρ s : ℂ)) χ N U)
          ((s : ℂ) + Complex.I * u)‖) ≤ C * (U ^ (N + 1))⁻¹ * u ^ N)
    (hL : ∀ s ∈ Icc x y, ∀ u ∈ Ioc (0 : ℝ) U,
      DifferentiableAt ℂ L ((s : ℂ) + u * Complex.I))
    (hnorm : ∀ u ∈ Ioc (0 : ℝ) U, ∀ s ∈ Icc x y,
      ‖L ((s : ℂ) + u * Complex.I)‖ ≤ B * u⁻¹ ^ q)
    (hlim : Tendsto (fun u : ℝ => ∫ s in Icc x y,
      (realDensityAlmostAnalyticExtension ρ χ N U ((s : ℂ) + Complex.I * u) *
        L ((s : ℂ) + Complex.I * u)).im) (𝓝[>] 0) (𝓝 A)) :
    |A| ≤ B * C * (U ^ (N + 1))⁻¹ *
      (U ^ (N - q + 1) / ((N - q : ℕ) + 1 : ℝ)) := by
  have hf : ContDiff ℝ ∞ (fun s => (ρ s : ℂ)) := Complex.ofRealCLM.contDiff.comp hρ
  apply le_of_tendsto hlim.abs
  have hsmall : ∀ᶠ η : ℝ in 𝓝[>] 0, η ≤ U :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds hU)).mono fun _ h => h.le
  filter_upwards [hsmall, self_mem_nhdsWithin] with η hηU hη
  have hd : ∀ s ∈ Icc x y, ∀ u ∈ Icc η U,
      DifferentiableAt ℂ L ((s : ℂ) + u * Complex.I) :=
    fun s hs u hu => hL s hs u ⟨hη.trans_le hu.1, hu.2⟩
  have hi : IntegrableOn (fun s : ℝ =>
      realDensityAlmostAnalyticExtension ρ χ N U ((s : ℂ) + Complex.I * η) *
        L ((s : ℂ) + Complex.I * η)) (Icc x y) := by
    have hmap : Continuous (fun s : ℝ => (s : ℂ) + Complex.I * η) := by fun_prop
    have hLc : ContinuousOn (fun s : ℝ => L ((s : ℂ) + Complex.I * η)) (Icc x y) := by
      intro s hs
      have hd' : DifferentiableAt ℂ L ((s : ℂ) + Complex.I * η) := by
        simpa only [mul_comm Complex.I] using hL s hs η ⟨hη, hηU⟩
      exact (hd'.continuousAt.comp (f := fun s : ℝ => (s : ℂ) + Complex.I * η)
        hmap.continuousAt).continuousWithinAt
    exact (((almostAnalyticExtension_contDiff hf hχ N U).continuous.comp hmap).continuousOn.mul
      hLc).integrableOn_compact isCompact_Icc
  have he : (∫ s in Icc x y,
      (realDensityAlmostAnalyticExtension ρ χ N U ((s : ℂ) + Complex.I * η) *
        L ((s : ℂ) + Complex.I * η)).im) =
      (∫ s : ℝ in x..y, almostAnalyticExtension (fun s => (ρ s : ℂ)) χ N U
        ((s : ℂ) + η * Complex.I) * L ((s : ℂ) + η * Complex.I)).im := by
    have him : (∫ s in Icc x y,
        realDensityAlmostAnalyticExtension ρ χ N U ((s : ℂ) + Complex.I * η) *
          L ((s : ℂ) + Complex.I * η)).im =
        ∫ s in Icc x y,
          (realDensityAlmostAnalyticExtension ρ χ N U ((s : ℂ) + Complex.I * η) *
            L ((s : ℂ) + Complex.I * η)).im := (integral_im hi).symm
    rw [← him]
    simp only [realDensityAlmostAnalyticExtension, integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le hxy, mul_comm Complex.I]
  rw [he]
  exact (Complex.abs_im_le_norm _).trans
    (almostAnalytic_bottom_bound_of_anti hf (compactSupport_real_to_complex hc) hχ hχtop
      hC hB hU hη hηU hxy (by rwa [tsupport_real_to_complex])
      (by rwa [tsupport_real_to_complex]) N q hq hanti hd
      (fun u hu s hs => hnorm u ⟨hη.trans hu.1, hu.2⟩ s hs))

end HighDimensionalNeumannPolya
