module

public import HighDimensionalNeumannPolya.AnalyticDenominatorNorm
public import HighDimensionalNeumannPolya.OriginalScalarBoundary

/-!
Uniform bounds for the literal ordinary denominator at a shifted
upper-strip parameter. The frozen translation remains fixed and the
active momentum need not be bounded.
-/

@[expose] public noncomputable section

open scoped NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem ordinaryDenominatorPolynomial_translate (Y v l m s : ℝ) (z : ℂ) :
    ordinaryDenominatorPolynomial Y v l m ((s : ℂ) + z) =
      ordinaryDenominatorPolynomial (Y + 2 * v * s + s ^ 2) (v + s) l m z := by
  unfold ordinaryDenominatorPolynomial
  push_cast
  ring

variable {d : ℕ}

theorem ordinaryActive_small_bounds (ε : ℝ≥0) (r ξ : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) {σ h : ℝ} (hσ : |σ| = 1)
    (hh : |h| ≤ ε * decayWeight j.val) :
    |h| ≤ ε ∧
      |h| * |σ * (physicalMomentum ξ j + r j)| ≤
        regularization ε ξ / 20 + (ε : ℝ) ^ 2 := by
  have hhe : |h| ≤ ε := hh.trans (by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (decayWeight_le_one j.val) ε.coe_nonneg)
  have hre : |r j| ≤ ε := (hr j).trans (by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (decayWeight_le_one j.val) ε.coe_nonneg)
  have hv : |σ * (physicalMomentum ξ j + r j)| ≤ |physicalMomentum ξ j| + ε := by
    rw [abs_mul, hσ, one_mul]
    exact (abs_add_le _ _).trans (add_le_add_right hre _)
  refine ⟨hhe, ?_⟩
  calc
    _ ≤ |h| * (|physicalMomentum ξ j| + ε) :=
      mul_le_mul_of_nonneg_left hv (abs_nonneg h)
    _ = |h| * |physicalMomentum ξ j| + |h| * ε := by ring
    _ ≤ (ε * decayWeight j.val) * |physicalMomentum ξ j| + ε * ε :=
      add_le_add (mul_le_mul_of_nonneg_right hh (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hhe ε.coe_nonneg)
    _ ≤ _ := by nlinarith only [regularization_coordinate_lower ε ξ j]

theorem ordinaryFrozenDenominator_shifted_upper_bounds (ε : ℝ≥0)
    {δ t l s u σ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r ξ : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (hu : 0 ≤ u) (huε : u ≤ ε * decayWeight j.val) :
    (frozenDSymbol ε t r ξ) ^ 2 / 2 ≤
        (ordinaryFrozenDenominatorPolynomial ε t l r ξ j σ
          ((s : ℂ) + Complex.I * u)).re ∧
      (1 / 25 ≤ σ * physicalMomentum ξ j →
        3 / 50 * δ * u ≤
          (ordinaryFrozenDenominatorPolynomial ε t l r ξ j σ
            ((s : ℂ) + Complex.I * u)).im) := by
  let Y := frozenDSymbol ε t r ξ
  let g := regularization ε ξ
  let v := σ * (physicalMomentum ξ j + r j)
  have hYg : t + 9 / 10 * g ≤ Y := frozenDSymbol_regularization_lower ε t r ξ hr
  have hY : δ ≤ Y := hδt.trans (frozenDSymbol_ge ε t r ξ hr)
  have hg : 0 ≤ g := regularization_nonneg ε ξ
  obtain ⟨hse, hsp⟩ := ordinaryActive_small_bounds ε r ξ hr j hσ hs
  obtain ⟨hue, hup⟩ := ordinaryActive_small_bounds ε r ξ hr j hσ
    (by rwa [abs_of_nonneg hu])
  rw [abs_of_nonneg hu] at hue hup
  have hesq : (ε : ℝ) ^ 2 ≤ δ / 1000 := by
    have he1 : (ε : ℝ) ≤ 1 := hε.trans (by norm_num)
    exact (by nlinarith only [he1, ε.coe_nonneg] : (ε : ℝ) ^ 2 ≤ ε).trans hεδ
  have husq := pow_le_pow_left₀ hu hue 2
  have hvs : -(2 * (g / 20 + (ε : ℝ) ^ 2)) ≤ 2 * v * s := by
    have hh := neg_abs_le (2 * v * s)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hh
    change |s| * |v| ≤ g / 20 + _ at hsp
    nlinarith only [hh, hsp]
  have hbase : 3 * Y / 4 ≤ Y + 2 * v * s + s ^ 2 - u ^ 2 := by
    nlinarith only [hvs, husq, hesq, hYg, hδt, hg, hδ, sq_nonneg s]
  have hprod : u * |v + s| ≤ g / 20 + 2 * (ε : ℝ) ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left (abs_add_le v s) hu
    have he := mul_le_mul hue hse (abs_nonneg s) ε.coe_nonneg
    change u * |v| ≤ g / 20 + _ at hup
    nlinarith only [hh, hup, he]
  have him : |2 * u * (v + s)| ≤ Y / 4 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg hu]
    nlinarith only [hprod, hesq, hYg, hδt, hg, hδ]
  have hY₀ : 0 ≤ Y := hδ.le.trans hY
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 3 * Y / 4) hbase 2
  have hisq := pow_le_pow_left₀ (abs_nonneg (2 * u * (v + s))) him 2
  rw [sq_abs] at hisq
  have hm := FrozenTrial.centralCutoff_nonneg
    (‖physicalMomentum ξ‖ ^ 2 / ((d : ℝ) / 2))
  change 0 ≤ physicalCentralCutoff ((d : ℝ) / 2) (physicalMomentum ξ) at hm
  constructor
  · change Y ^ 2 / 2 ≤ (ordinaryDenominatorPolynomial Y v l
      (physicalCentralCutoff ((d : ℝ) / 2) (physicalMomentum ξ))
        ((s : ℂ) + Complex.I * u)).re
    rw [ordinaryDenominatorPolynomial_translate, ordinaryDenominatorPolynomial_upper_re]
    nlinarith only [hsq, hisq, mul_nonneg hl hm]
  · intro hang
    have hre : |r j| ≤ ε := (hr j).trans (by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (decayWeight_le_one j.val) ε.coe_nonneg)
    have hsr : -(ε : ℝ) ≤ σ * r j := by
      have hh := neg_abs_le (σ * r j)
      rw [abs_mul, hσ, one_mul] at hh
      linarith only [hh, hre]
    have hv : 1 / 50 ≤ v + s := by
      dsimp only [v]
      rw [mul_add]
      linarith only [hang, hsr, neg_abs_le s, hse, hε]
    have hB : 3 * δ / 4 ≤ Y + 2 * v * s + s ^ 2 - u ^ 2 := by
      linarith only [hbase, hY]
    have hh := mul_le_mul hv hB (by positivity : 0 ≤ 3 * δ / 4)
      (by linarith only [hv] : 0 ≤ v + s)
    have hh' := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 4 * u)
    change _ ≤ (ordinaryDenominatorPolynomial Y v l _ ((s : ℂ) + Complex.I * u)).im
    rw [ordinaryDenominatorPolynomial_shifted_im]
    nlinarith only [hh']

theorem ordinaryFrozenDenominator_shifted_norm_upper (ε : ℝ≥0)
    {t l s u σ : ℝ} (ht : 0 < t) (hl : 0 ≤ l) (hl₂ : l ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000)
    (r ξ : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (hu : 0 ≤ u) (huε : u ≤ ε * decayWeight j.val) :
    ‖ordinaryFrozenDenominatorPolynomial ε t l r ξ j σ
      ((s : ℂ) + Complex.I * u)‖ ≤
        (t + 3) ^ 2 * (1 + regularization ε ξ) ^ 2 := by
  let Y := frozenDSymbol ε t r ξ
  let g := regularization ε ξ
  let v := σ * (physicalMomentum ξ j + r j)
  let B := Y + 2 * v * s + s ^ 2
  have hg : 0 ≤ g := regularization_nonneg ε ξ
  have hY : 0 ≤ Y := ht.le.trans (frozenDSymbol_ge ε t r ξ hr)
  have hYup : Y ≤ t + 11 / 10 * g + 4 * (ε : ℝ) ^ 2 :=
    frozenDSymbol_regularization_upper ε t r ξ hr
  obtain ⟨hse, hsp⟩ := ordinaryActive_small_bounds ε r ξ hr j hσ hs
  obtain ⟨hue, hup⟩ := ordinaryActive_small_bounds ε r ξ hr j hσ
    (by rwa [abs_of_nonneg hu])
  rw [abs_of_nonneg hu] at hue hup
  have he1 : (ε : ℝ) ≤ 1 := hε.trans (by norm_num)
  have hesq : (ε : ℝ) ^ 2 ≤ 1 / 1000 := by
    have hh := mul_le_mul_of_nonneg_left he1 ε.coe_nonneg
    nlinarith only [hh, hε]
  have hssq := pow_le_pow_left₀ (abs_nonneg s) hse 2
  rw [sq_abs] at hssq
  have husq := pow_le_pow_left₀ hu hue 2
  have hBabs : |B| ≤ Y + 2 * |s| * |v| + s ^ 2 := by
    calc
      _ ≤ |Y + 2 * v * s| + |s ^ 2| := abs_add_le _ _
      _ ≤ |Y| + |2 * v * s| + |s ^ 2| :=
        add_le_add (abs_add_le _ _) le_rfl
      _ = _ := by
        rw [abs_of_nonneg hY, abs_of_nonneg (sq_nonneg s), abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring
  have hprod : u * |v + s| ≤ g / 20 + 2 * (ε : ℝ) ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left (abs_add_le v s) hu
    have he := mul_le_mul hue hse (abs_nonneg s) ε.coe_nonneg
    change u * |v| ≤ g / 20 + _ at hup
    nlinarith only [hh, hup, he]
  have hq : |B| + u ^ 2 + |2 * u * (v + s)| ≤ (t + 2) * (1 + g) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg hu]
    change |s| * |v| ≤ g / 20 + _ at hsp
    nlinarith only [hBabs, hsp, hYup, hssq, husq, hprod, hesq, hg, ht]
  let q : ℂ := (B : ℂ) + 2 * ((v + s : ℝ) : ℂ) * (Complex.I * u) +
    (Complex.I * u) ^ 2
  have hqn : ‖q‖ ≤ |B| + u ^ 2 + |2 * u * (v + s)| := by
    have hqeq : q = ((B - u ^ 2 : ℝ) : ℂ) + Complex.I * (2 * u * (v + s) : ℝ) := by
      apply Complex.ext <;>
        simp only [q, pow_two, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      · norm_num; ring
      · norm_num; ring
    rw [hqeq]
    calc
      _ ≤ ‖((B - u ^ 2 : ℝ) : ℂ)‖ + ‖Complex.I * (2 * u * (v + s) : ℝ)‖ :=
        norm_add_le _ _
      _ = |B - u ^ 2| + |2 * u * (v + s)| := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ _ := by
        have hh : |B - u ^ 2| ≤ |B| + |u ^ 2| := by
          simpa only [sub_eq_add_neg, abs_neg] using abs_add_le B (-u ^ 2)
        rw [abs_of_nonneg (sq_nonneg u)] at hh
        linarith only [hh]
  have hsq := pow_le_pow_left₀ (norm_nonneg q) (hqn.trans hq) 2
  let m := physicalCentralCutoff ((d : ℝ) / 2) (physicalMomentum ξ)
  have hm : 0 ≤ m := FrozenTrial.centralCutoff_nonneg _
  have hm₁ : m ≤ 1 := FrozenTrial.centralCutoff_le_one _
  have hlm : l * m ≤ 2 :=
    (mul_le_mul_of_nonneg_left hm₁ hl).trans (by simpa only [mul_one] using hl₂)
  have hn : ‖q ^ 2 + ((l * m : ℝ) : ℂ)‖ ≤ ‖q‖ ^ 2 + l * m := by
    calc
      _ ≤ ‖q ^ 2‖ + ‖((l * m : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = _ := by rw [norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hl hm)]
  have hF : 1 ≤ (1 + g) ^ 2 := by nlinarith only [hg, sq_nonneg g]
  have hc : (t + 2) ^ 2 + 2 ≤ (t + 3) ^ 2 := by nlinarith only [ht]
  have hcmp := mul_le_mul_of_nonneg_right hc (sq_nonneg (1 + g))
  change ‖ordinaryDenominatorPolynomial Y v l m ((s : ℂ) + Complex.I * u)‖ ≤ _
  rw [ordinaryDenominatorPolynomial_translate]
  change ‖q ^ 2 + ((l * m : ℝ) : ℂ)‖ ≤ (t + 3) ^ 2 * (1 + g) ^ 2
  nlinarith only [hn, hsq, hlm, hF, hcmp]

end HighDimensionalNeumannPolya
