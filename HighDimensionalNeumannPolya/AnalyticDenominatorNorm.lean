module

public import HighDimensionalNeumannPolya.AnalyticDenominatorRoot

/-!
Dimension-independent upper bounds for the actual ordinary and central
continued denominators in units of (1 + g)^2. The ordinary estimate
retains the regularization's coordinate bound and permits unbounded
active momentum.
-/

@[expose] public noncomputable section

open scoped NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem frozenDSymbol_regularization_upper (ε : ℝ≥0) (t : ℝ) (r ξ : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    frozenDSymbol ε t r ξ ≤ t + 11 / 10 * regularization ε ξ + 4 * (ε : ℝ) ^ 2 := by
  have hi := (le_abs_self ⟪physicalMomentum ξ, r⟫_ℝ).trans
    (modulation_inner_le_regularization ε r ξ hr)
  have hn := pow_le_pow_left₀ (norm_nonneg r) (norm_translation_le ε r hr) 2
  unfold frozenDSymbol
  nlinarith only [hi, hn]

theorem ordinaryDenominatorPolynomial_upper_norm {Y v l m u : ℝ}
    (hY : 0 ≤ Y) (hl : 0 ≤ l) (hm : 0 ≤ m) :
    ‖ordinaryDenominatorPolynomial Y v l m (Complex.I * u)‖ ≤
      (Y + u ^ 2 + |2 * u * v|) ^ 2 + l * m := by
  let q : ℂ := (Y : ℂ) + 2 * (v : ℂ) * (Complex.I * u) + (Complex.I * u) ^ 2
  have he : q = ((Y - u ^ 2 : ℝ) : ℂ) + Complex.I * (2 * u * v : ℝ) := by
    apply Complex.ext <;>
      simp only [q, pow_two, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    · norm_num; ring
    · norm_num; ring
  have hn : ‖q‖ ≤ Y + u ^ 2 + |2 * u * v| := by
    rw [he]
    calc
      _ ≤ ‖((Y - u ^ 2 : ℝ) : ℂ)‖ + ‖Complex.I * (2 * u * v : ℝ)‖ := norm_add_le _ _
      _ = |Y - u ^ 2| + |2 * u * v| := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ _ := add_le_add
        (abs_le.mpr ⟨by nlinarith only [hY], by nlinarith only [sq_nonneg u]⟩) le_rfl
  change ‖q ^ 2 + ((l * m : ℝ) : ℂ)‖ ≤ _
  calc
    _ ≤ ‖q ^ 2‖ + ‖((l * m : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = ‖q‖ ^ 2 + l * m := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hl hm)]
    _ ≤ _ := add_le_add (pow_le_pow_left₀ (norm_nonneg q) hn 2) le_rfl

theorem ordinaryFrozenDenominator_norm_upper (ε : ℝ≥0)
    {t l u σ : ℝ} (ht : 0 < t) (hl : 0 ≤ l) (hl₂ : l ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000)
    (r ξ : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 ≤ u) (huε : u ≤ ε * decayWeight j.val) :
    ‖ordinaryFrozenDenominatorPolynomial ε t l r ξ j σ (Complex.I * u)‖ ≤
      (t + 3) ^ 2 * (1 + regularization ε ξ) ^ 2 := by
  let g := regularization ε ξ
  let Y := frozenDSymbol ε t r ξ
  let v := σ * (physicalMomentum ξ j + r j)
  have hg : 0 ≤ g := regularization_nonneg ε ξ
  have hY : 0 ≤ Y := ht.le.trans (frozenDSymbol_ge ε t r ξ hr)
  have hYup := frozenDSymbol_regularization_upper ε t r ξ hr
  have hε1 : (ε : ℝ) ≤ 1 := hε.trans (by norm_num)
  have hεsq : (ε : ℝ) ^ 2 ≤ 1 / 1000 := by
    have hmul := mul_le_mul_of_nonneg_left hε1 ε.coe_nonneg
    nlinarith only [hmul, hε]
  have huε' : u ≤ ε := huε.trans
    (by simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left (decayWeight_le_one j.val) ε.coe_nonneg))
  have hrε : |r j| ≤ ε := (hr j).trans
    (by simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left (decayWeight_le_one j.val) ε.coe_nonneg))
  have hvabs : |v| ≤ |physicalMomentum ξ j| + ε := by
    dsimp only [v]
    rw [abs_mul, hσ, one_mul]
    exact (abs_add_le _ _).trans (add_le_add_right hrε _)
  have hcoord := regularization_coordinate_lower ε ξ j
  have hprod : u * |v| ≤ g / 20 + (ε : ℝ) ^ 2 := by
    calc
      _ ≤ u * (|physicalMomentum ξ j| + ε) :=
        mul_le_mul_of_nonneg_left hvabs hu
      _ = u * |physicalMomentum ξ j| + u * ε := by ring
      _ ≤ (ε * decayWeight j.val) * |physicalMomentum ξ j| + ε * ε :=
        add_le_add (mul_le_mul_of_nonneg_right huε (abs_nonneg _))
          (mul_le_mul_of_nonneg_right huε' ε.coe_nonneg)
      _ ≤ _ := by dsimp only [g]; nlinarith only [hcoord]
  have hu₂ := pow_le_pow_left₀ hu huε' 2
  have hq : Y + u ^ 2 + |2 * u * v| ≤ (t + 2) * (1 + g) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hu]
    change _ ≤ (t + 2) * (1 + regularization ε ξ)
    nlinarith only [hYup, hu₂, hprod, hεsq, hg, ht]
  have hm₀ := FrozenTrial.centralCutoff_nonneg
    (‖physicalMomentum ξ‖ ^ 2 / ((d : ℝ) / 2))
  have hm₁ := FrozenTrial.centralCutoff_le_one
    (‖physicalMomentum ξ‖ ^ 2 / ((d : ℝ) / 2))
  have hlm : l * physicalCentralCutoff ((d : ℝ) / 2) (physicalMomentum ξ) ≤ 2 :=
    (mul_le_mul_of_nonneg_left hm₁ hl).trans (by simpa only [mul_one] using hl₂)
  have hbase : 0 ≤ Y + u ^ 2 + |2 * u * v| := by positivity
  have hs := pow_le_pow_left₀ hbase hq 2
  have hnorm := ordinaryDenominatorPolynomial_upper_norm hY hl hm₀ (v := v) (u := u)
  change ‖ordinaryFrozenDenominatorPolynomial ε t l r ξ j σ (Complex.I * u)‖ ≤ _ at hnorm
  have hF : 1 ≤ (1 + g) ^ 2 := by nlinarith only [hg, sq_nonneg g]
  have hc : (t + 2) ^ 2 + 2 ≤ (t + 3) ^ 2 := by nlinarith only [ht]
  have hcmp := mul_le_mul_of_nonneg_right hc (sq_nonneg (1 + g))
  have hn : ‖ordinaryFrozenDenominatorPolynomial ε t l r ξ j σ (Complex.I * u)‖ ≤
      ((t + 2) * (1 + g)) ^ 2 +
        l * physicalCentralCutoff ((d : ℝ) / 2) (physicalMomentum ξ) :=
    hnorm.trans (add_le_add hs le_rfl)
  exact hn.trans
    (by change _ ≤ (t + 3) ^ 2 * (1 + g) ^ 2; nlinarith only [hlm, hF, hcmp])

theorem centralFrozenDenominator_norm_upper (ε : ℝ≥0)
    {t s u : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (hs₂ : s ≤ 2)
    (hu : |u| ≤ 1 / 2) (hε : (ε : ℝ) ≤ 1 / 1000)
    (r ξ : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    ‖centralFrozenDenominatorPolynomial ε t r ξ ((s : ℂ) + Complex.I * u)‖ ≤
      (t + 3) ^ 2 * (1 + regularization ε ξ) ^ 2 := by
  let g := regularization ε ξ
  let Y := frozenDSymbol ε t r ξ
  let m := physicalCentralCutoff ((d : ℝ) / 2) (physicalMomentum ξ)
  have hg : 0 ≤ g := regularization_nonneg ε ξ
  have hY : 0 ≤ Y := ht.le.trans (frozenDSymbol_ge ε t r ξ hr)
  have hYup := frozenDSymbol_regularization_upper ε t r ξ hr
  have hε1 : (ε : ℝ) ≤ 1 := hε.trans (by norm_num)
  have hεsq : (ε : ℝ) ^ 2 ≤ 1 / 1000 := by
    have hmul := mul_le_mul_of_nonneg_left hε1 ε.coe_nonneg
    nlinarith only [hmul, hε]
  have hq : Y ≤ (t + 2) * (1 + g) := by
    nlinarith only [hYup, hεsq, hg, ht]
  have hm₀ : 0 ≤ m := FrozenTrial.centralCutoff_nonneg _
  have hm₁ : m ≤ 1 := FrozenTrial.centralCutoff_le_one _
  have hsNorm : ‖(s : ℂ) + Complex.I * u‖ ≤ 3 := by
    calc
      _ ≤ ‖(s : ℂ)‖ + ‖Complex.I * u‖ := norm_add_le _ _
      _ = s + |u| := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs]
      _ ≤ _ := by linarith only [hs₂, hu]
  have hn : ‖centralFrozenDenominatorPolynomial ε t r ξ
      ((s : ℂ) + Complex.I * u)‖ ≤ Y ^ 2 + 3 := by
    change ‖Complex.ofReal (Y ^ 2) + ((s : ℂ) + Complex.I * u) * (m : ℂ)‖ ≤ _
    calc
      _ ≤ ‖Complex.ofReal (Y ^ 2)‖ + ‖((s : ℂ) + Complex.I * u) * (m : ℂ)‖ :=
        norm_add_le _ _
      _ = Y ^ 2 + ‖(s : ℂ) + Complex.I * u‖ * m := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg (sq_nonneg Y), abs_of_nonneg hm₀]
      _ ≤ _ := add_le_add le_rfl
        (by simpa only [mul_one] using mul_le_mul hsNorm hm₁ hm₀ (by norm_num))
  have hsq := pow_le_pow_left₀ hY hq 2
  have hF : 1 ≤ (1 + g) ^ 2 := by nlinarith only [hg, sq_nonneg g]
  have hc : (t + 2) ^ 2 + 3 ≤ (t + 3) ^ 2 := by nlinarith only [ht]
  have hcmp := mul_le_mul_of_nonneg_right hc (sq_nonneg (1 + g))
  exact (hn.trans (add_le_add hsq le_rfl)).trans
    (by change _ ≤ (t + 3) ^ 2 * (1 + g) ^ 2; nlinarith only [hF, hcmp])

theorem frozenDSymbol_regularization_min_lower (ε : ℝ≥0)
    {δ t : ℝ} (hδt : δ ≤ t) (r ξ : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    min δ (9 / 10) * (1 + regularization ε ξ) ≤ frozenDSymbol ε t r ξ := by
  have hl := frozenDSymbol_regularization_lower ε t r ξ hr
  have hg := regularization_nonneg ε ξ
  have hmg := mul_le_mul_of_nonneg_right (min_le_right δ (9 / 10)) hg
  nlinarith only [hl, hδt, hmg, min_le_left δ (9 / 10)]

theorem ordinaryFrozenDenominator_re_regularization_lower (ε : ℝ≥0)
    {δ t l u σ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r ξ : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val) :
    (min δ (9 / 10)) ^ 2 / 2 * (1 + regularization ε ξ) ^ 2 ≤
      (ordinaryFrozenDenominatorPolynomial ε t l r ξ j σ (Complex.I * u)).re := by
  have hmin : 0 ≤ min δ (9 / 10) := le_min hδ.le (by norm_num)
  have hg := regularization_nonneg ε ξ
  have hsq := pow_le_pow_left₀
    (mul_nonneg hmin (by linarith : 0 ≤ 1 + regularization ε ξ))
    (frozenDSymbol_regularization_min_lower ε hδt r ξ hr) 2
  have h := (ordinaryFrozenDenominator_upper_bounds ε hδ hδt hl hε hεδ
    r ξ hr j hσ hu huε).1
  nlinarith only [hsq, h]

theorem centralFrozenDenominator_re_regularization_lower (ε : ℝ≥0)
    {δ t s : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (hs : 0 ≤ s)
    (r ξ : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (u : ℝ) :
    (min δ (9 / 10)) ^ 2 * (1 + regularization ε ξ) ^ 2 ≤
      (centralFrozenDenominatorPolynomial ε t r ξ ((s : ℂ) + Complex.I * u)).re := by
  have hmin : 0 ≤ min δ (9 / 10) := le_min hδ.le (by norm_num)
  have hg := regularization_nonneg ε ξ
  have hsq := pow_le_pow_left₀
    (mul_nonneg hmin (by linarith : 0 ≤ 1 + regularization ε ξ))
    (frozenDSymbol_regularization_min_lower ε hδt r ξ hr) 2
  rw [mul_pow] at hsq
  exact hsq.trans (centralFrozenDenominator_upper_re_lower ε t r ξ hs u)

theorem ordinaryFrozenDenominator_root_weighted_norm (ε : ℝ≥0)
    {t l u σ : ℝ} (ht : 0 < t) (hl : 0 ≤ l) (hl₂ : l ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000)
    (r ξ : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 ≤ u) (huε : u ≤ ε * decayWeight j.val) :
    ‖Complex.sqrt (ordinaryFrozenDenominatorPolynomial ε t l r ξ j σ (Complex.I * u)) /
        ((1 + regularization ε ξ : ℝ) : ℂ)‖ ≤ t + 3 :=
  principalRoot_weighted_norm_le (by linarith)
    (by have hg := regularization_nonneg ε ξ; linarith)
    (ordinaryFrozenDenominator_norm_upper ε ht hl hl₂ hε r ξ hr j hσ hu huε)

theorem centralFrozenDenominator_root_weighted_norm (ε : ℝ≥0)
    {t s u : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (hs₂ : s ≤ 2)
    (hu : |u| ≤ 1 / 2) (hε : (ε : ℝ) ≤ 1 / 1000)
    (r ξ : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    ‖Complex.sqrt (centralFrozenDenominatorPolynomial ε t r ξ ((s : ℂ) + Complex.I * u)) /
        ((1 + regularization ε ξ : ℝ) : ℂ)‖ ≤ t + 3 :=
  principalRoot_weighted_norm_le (by linarith)
    (by have hg := regularization_nonneg ε ξ; linarith)
    (centralFrozenDenominator_norm_upper ε ht hs hs₂ hu hε r ξ hr)

end HighDimensionalNeumannPolya
