module

public import HighDimensionalNeumannPolya.ScalarDensityBoundary
public import Mathlib.Topology.Order.Compact

/-!
Uniform logarithmic growth of a rational principal logarithm with real
numerator. A positive real denominator lower bound controls the value;
a positive imaginary denominator lower bound controls its inverse.
Compact parameter and frequency supports provide the other constants.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace HighDimensionalNeumannPolya

theorem norm_principalLog_le_of_value_inverse_bounds
    {z : ℂ} {u A B : ℝ} (hu : 0 < u) (hz : z ≠ 0)
    (_hA : 0 < A) (hB : 0 < B) (hv : ‖z‖ ≤ A) (hi : ‖z⁻¹‖ ≤ B / u) :
    ‖Complex.log z‖ ≤ |Real.log A| + |Real.log B| + |Real.log u| + Real.pi := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hl₁ := Real.log_le_log hn hv
  have hl₂ := Real.log_le_log (inv_pos.mpr hn) (by simpa only [norm_inv] using hi)
  rw [Real.log_inv, Real.log_div hB.ne' hu.ne'] at hl₂
  have hl : |Real.log ‖z‖| ≤ |Real.log A| + |Real.log B| + |Real.log u| := by
    apply abs_le.mpr
    constructor
    · linarith only [hl₂, le_abs_self (Real.log B), neg_abs_le (Real.log u),
        abs_nonneg (Real.log A)]
    · linarith only [hl₁, le_abs_self (Real.log A),
        abs_nonneg (Real.log B), abs_nonneg (Real.log u)]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by
    rw [Complex.log_re]
    exact add_le_add hl (abs_principalLog_im_le_pi z))

theorem rational_scalarLog_uniform_growth {c k Q M : ℝ}
    (hc : 0 < c) (hk : 0 < k) (hQ : 0 ≤ Q) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℂ) (n u : ℝ), 0 < u →
      c ≤ q.re → ‖q‖ ≤ Q → |n| ≤ M → (n ≠ 0 → k * u ≤ q.im) →
      ‖Complex.log (1 - (n : ℂ) / q)‖ ≤ C * (1 + |Real.log u|) := by
  let A := 1 + M / c
  let B := 1 + Q / k
  let C := |Real.log A| + |Real.log B| + Real.pi + 1
  have hA : 0 < A := by dsimp only [A]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro q n u hu hqr hqn hn him
  by_cases hn₀ : n = 0
  · simp only [hn₀, Complex.ofReal_zero, zero_div, sub_zero, Complex.log_one, norm_zero]
    positivity
  have hqpos : 0 < ‖q‖ := hc.trans_le (hqr.trans (Complex.re_le_norm q))
  have hq₀ : q ≠ 0 := norm_pos_iff.mp hqpos
  have hz : 1 - (n : ℂ) / q ≠ 0 :=
    complex_scalar_relative_denominator_ne_zero (mul_pos hk hu) (him hn₀)
  have hv : ‖1 - (n : ℂ) / q‖ ≤ A := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖(n : ℂ) / q‖ := norm_sub_le _ _
      _ = 1 + |n| / ‖q‖ := by
        rw [norm_one, norm_div, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := add_le_add (le_refl 1)
        (div_le_div₀ hM hn hc (hqr.trans (Complex.re_le_norm q)))
  have hi : ‖(1 - (n : ℂ) / q)⁻¹‖ ≤ B / u := by
    calc
      _ ≤ ‖q‖ / (k * u) :=
        complex_scalar_relative_norm_le (mul_pos hk hu) (him hn₀)
      _ ≤ Q / (k * u) := div_le_div_of_nonneg_right hqn (mul_pos hk hu).le
      _ = (Q / k) / u := by rw [div_div]
      _ ≤ _ := div_le_div_of_nonneg_right (by dsimp only [B]; linarith) hu.le
  have hb := norm_principalLog_le_of_value_inverse_bounds hu hz hA hB hv hi
  exact hb.trans (by
    dsimp only [C]
    nlinarith only [abs_nonneg (Real.log u),
      mul_nonneg (by positivity : 0 ≤ |Real.log A| + |Real.log B| + Real.pi)
        (abs_nonneg (Real.log u))])

open NeumannProduct (Point)

variable {d : ℕ}

theorem compact_rational_scalarLog_growth
    {N : Point d → ℝ} {q : ℂ × Point d → ℂ}
    {F : Set (Point d)} {K : Set ℝ} {U c k : ℝ}
    (hN : Continuous N) (hq : Continuous q) (hF : IsCompact F) (hK : IsCompact K)
    (_hU : 0 < U) (hc : 0 < c) (hk : 0 < k)
    (hsupp : ∀ ξ, ξ ∉ F → N ξ = 0)
    (hreal : ∀ s ∈ K, ∀ u ∈ Ioc (0 : ℝ) U, ∀ ξ ∈ F,
      c ≤ (q ((s : ℂ) + Complex.I * u, ξ)).re)
    (him : ∀ s ∈ K, ∀ u ∈ Ioc (0 : ℝ) U, ∀ ξ ∈ F, N ξ ≠ 0 →
      k * u ≤ (q ((s : ℂ) + Complex.I * u, ξ)).im) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ K, ∀ u ∈ Ioc (0 : ℝ) U,
      Integrable (fun ξ => Complex.log
        (1 - (N ξ : ℂ) / q ((s : ℂ) + Complex.I * u, ξ))) ∧
      ‖∫ ξ, Complex.log (1 - (N ξ : ℂ) / q ((s : ℂ) + Complex.I * u, ξ))‖ ≤
        C * (1 + |Real.log u|) := by
  obtain ⟨M₀, hM₀⟩ := hF.bddAbove_image hN.abs.continuousOn
  let M := |M₀| + 1
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hMN : ∀ ξ ∈ F, |N ξ| ≤ M := by
    intro ξ hξ
    exact (hM₀ (mem_image_of_mem _ hξ)).trans
      (by dsimp only [M]; linarith only [le_abs_self M₀])
  let S := (fun p : ℝ × ℝ => (p.1 : ℂ) + Complex.I * p.2) '' (K ×ˢ Icc 0 U)
  have hS : IsCompact S := (hK.prod isCompact_Icc).image (by fun_prop)
  obtain ⟨Q₀, hQ₀⟩ := (hS.prod hF).bddAbove_image hq.norm.continuousOn
  let Q := |Q₀| + 1
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hQN : ∀ s ∈ K, ∀ u ∈ Ioc (0 : ℝ) U, ∀ ξ ∈ F,
      ‖q ((s : ℂ) + Complex.I * u, ξ)‖ ≤ Q := by
    intro s hs u hu ξ hξ
    apply (hQ₀ (mem_image_of_mem _ (show
      ((s : ℂ) + Complex.I * u, ξ) ∈ S ×ˢ F from
        ⟨⟨(s, u), ⟨hs, hu.1.le, hu.2⟩, rfl⟩, hξ⟩))).trans
    dsimp only [Q]
    linarith only [le_abs_self Q₀]
  obtain ⟨C₀, hC₀, hb⟩ := rational_scalarLog_uniform_growth hc hk hQ hM
  let C := volume.real F * C₀ + 1
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro s hs u hu
  let f : Point d → ℂ := fun ξ =>
    Complex.log (1 - (N ξ : ℂ) / q ((s : ℂ) + Complex.I * u, ξ))
  let g : Point d → ℝ := F.indicator (fun _ => C₀ * (1 + |Real.log u|))
  have hg : Integrable g :=
    (integrable_indicator_iff hF.measurableSet).mpr
      (integrableOn_const hF.measure_lt_top.ne)
  have hfg : ∀ ξ, ‖f ξ‖ ≤ g ξ := by
    intro ξ
    by_cases hξ : ξ ∈ F
    · rw [show g ξ = C₀ * (1 + |Real.log u|) from indicator_of_mem hξ _]
      exact hb _ _ _ hu.1 (hreal s hs u hu ξ hξ) (hQN s hs u hu ξ hξ)
        (hMN ξ hξ) (him s hs u hu ξ hξ)
    · simp only [f, hsupp ξ hξ, Complex.ofReal_zero, zero_div, sub_zero,
        Complex.log_one, norm_zero, g, indicator_of_notMem hξ, le_refl]
  have hf : AEStronglyMeasurable f := by
    apply Measurable.aestronglyMeasurable
    exact Complex.measurable_log.comp (measurable_const.sub
      ((Complex.continuous_ofReal.comp hN).measurable.div
        (hq.comp (continuous_const.prodMk continuous_id)).measurable))
  refine ⟨hg.mono' hf (Eventually.of_forall hfg), ?_⟩
  calc
    _ ≤ ∫ ξ, g ξ := norm_integral_le_of_norm_le hg (Eventually.of_forall hfg)
    _ = volume.real F * (C₀ * (1 + |Real.log u|)) := by
      change (∫ ξ, F.indicator (fun _ : Point d => C₀ * (1 + |Real.log u|)) ξ) = _
      rw [integral_indicator_const _ hF.measurableSet, smul_eq_mul]
    _ ≤ C * (1 + |Real.log u|) := by
      dsimp only [C]
      nlinarith only [abs_nonneg (Real.log u)]

end HighDimensionalNeumannPolya
