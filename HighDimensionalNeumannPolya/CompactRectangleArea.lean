module

public import HighDimensionalNeumannPolya.AlmostAnalyticAreaBound
public import HighDimensionalNeumannPolya.AlmostAnalyticCauchyGreen
public import Mathlib.MeasureTheory.Integral.Prod

/-!
Fubini on the compact real rectangle discharges product integrability
from continuity. The actual almost-analytic area can therefore be
estimated in the horizontal-slice order.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Topology ContDiff

namespace HighDimensionalNeumannPolya

theorem interval_integral_integral_swap_of_continuousOn
    {F : ℝ × ℝ → ℂ} {a b η U : ℝ} (hab : a ≤ b) (hηU : η ≤ U)
    (hF : ContinuousOn F (Icc a b ×ˢ Icc η U)) :
    (∫ s : ℝ in a..b, ∫ u : ℝ in η..U, F (s, u)) =
      ∫ u : ℝ in η..U, ∫ s : ℝ in a..b, F (s, u) := by
  have hi : IntegrableOn F (Icc a b ×ˢ Icc η U) (volume.prod volume) :=
    hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hj := hi.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [IntegrableOn, ← Measure.prod_restrict] at hj
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hηU]
  exact integral_integral_swap hj

theorem almostAnalytic_area_integral_swap
    {f : ℝ → ℂ} {χ : ℝ → ℝ} {L : ℂ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hχ : ContDiff ℝ ∞ χ) (N : ℕ) (U : ℝ)
    {a b η : ℝ} (hab : a ≤ b) (hηU : η ≤ U)
    (hL : ∀ s ∈ Icc a b, ∀ u ∈ Icc η U,
      DifferentiableAt ℂ L ((s : ℂ) + u * Complex.I)) :
    (∫ s : ℝ in a..b, ∫ u : ℝ in η..U,
      antiHolomorphicDerivative (almostAnalyticExtension f χ N U)
        ((s : ℂ) + u * Complex.I) * L ((s : ℂ) + u * Complex.I)) =
      ∫ u : ℝ in η..U, ∫ s : ℝ in a..b,
        antiHolomorphicDerivative (almostAnalyticExtension f χ N U)
          ((s : ℂ) + u * Complex.I) * L ((s : ℂ) + u * Complex.I) := by
  apply interval_integral_integral_swap_of_continuousOn
    (F := fun x : ℝ × ℝ =>
      antiHolomorphicDerivative (almostAnalyticExtension f χ N U)
        ((x.1 : ℂ) + x.2 * Complex.I) * L ((x.1 : ℂ) + x.2 * Complex.I)) hab hηU
  have hmap : Continuous (fun x : ℝ × ℝ => (x.1 : ℂ) + x.2 * Complex.I) := by
    fun_prop
  have hLc : ContinuousOn (fun x : ℝ × ℝ => L ((x.1 : ℂ) + x.2 * Complex.I))
      (Icc a b ×ˢ Icc η U) := by
    intro x hx
    exact ((hL x.1 hx.1 x.2 hx.2).continuousAt.comp
      (f := fun x : ℝ × ℝ => (x.1 : ℂ) + x.2 * Complex.I)
      hmap.continuousAt).continuousWithinAt
  exact ((continuous_antiHolomorphicDerivative
    (almostAnalyticExtension_contDiff hf hχ N U)).comp hmap).continuousOn.mul hLc

theorem exists_almostAnalytic_rectangle_area_bound
    {f : ℝ → ℂ} {χ : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hχ : ContDiff ℝ ∞ χ)
    {r : ℝ} (hr : 0 < r) (hcut : ∀ v ∈ Icc (0 : ℝ) r, χ v = 1)
    (N q : ℕ) (hq : q ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ U ∈ Ioc (0 : ℝ) 1, ∀ η ∈ Ioc (0 : ℝ) U,
      ∀ a b : ℝ, a ≤ b → ∀ B : ℝ, 0 ≤ B → ∀ L : ℂ → ℂ,
        (∀ s ∈ Icc a b, ∀ u ∈ Icc η U,
          DifferentiableAt ℂ L ((s : ℂ) + u * Complex.I)) →
        (∀ u ∈ Ioc η U, ∀ s ∈ Icc a b,
          ‖L ((s : ℂ) + u * Complex.I)‖ ≤ B * u⁻¹ ^ q) →
        ‖∫ s : ℝ in a..b, ∫ u : ℝ in η..U,
          antiHolomorphicDerivative (almostAnalyticExtension f χ N U)
            ((s : ℂ) + u * Complex.I) * L ((s : ℂ) + u * Complex.I)‖ ≤
          B * C * (U ^ (N + 1))⁻¹ *
            (U ^ (N - q + 1) / ((N - q : ℕ) + 1 : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := exists_almostAnalytic_strip_area_bound hf hc hχ hr hcut N q hq
  refine ⟨C, hC, ?_⟩
  intro U hU η hη a b hab B hB L hL hnorm
  rw [almostAnalytic_area_integral_swap hf hχ N U hab hη.2 hL]
  have he : (∫ u : ℝ in η..U, ∫ s : ℝ in a..b,
      antiHolomorphicDerivative (almostAnalyticExtension f χ N U)
        ((s : ℂ) + u * Complex.I) * L ((s : ℂ) + u * Complex.I)) =
      ∫ u : ℝ in η..U, ∫ s in Icc a b,
        antiHolomorphicDerivative (almostAnalyticExtension f χ N U)
          ((s : ℂ) + Complex.I * u) * L ((s : ℂ) + Complex.I * u) := by
    simp_rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc,
      mul_comm Complex.I]
  rw [he]
  apply hbound U hU η hη B hB (Icc a b) measurableSet_Icc L
  intro u hu s hs
  simpa only [mul_comm Complex.I] using hnorm u hu s hs

end HighDimensionalNeumannPolya
