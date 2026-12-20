module

public import HighDimensionalNeumannPolya.PhysicalInverseDenominator
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
The ordinary active-coordinate polynomial for the original penalized
denominator. Its upper-strip real part stays positive on all momentum
space and its imaginary part has a uniform lower bound on the actual
ordinary angular support. No upper bound on the active momentum is used.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def ordinaryDenominatorPolynomial (Y v l m : ℝ) (z : ℂ) : ℂ :=
  ((Y : ℂ) + 2 * (v : ℂ) * z + z ^ 2) ^ 2 + (l * m : ℝ)

theorem differentiable_ordinaryDenominatorPolynomial (Y v l m : ℝ) :
    Differentiable ℂ (ordinaryDenominatorPolynomial Y v l m) := by
  unfold ordinaryDenominatorPolynomial
  fun_prop

theorem ordinaryDenominatorPolynomial_upper_re (Y v l m u : ℝ) :
    (ordinaryDenominatorPolynomial Y v l m (Complex.I * u)).re =
      (Y - u ^ 2) ^ 2 - (2 * u * v) ^ 2 + l * m := by
  simp only [ordinaryDenominatorPolynomial, pow_two, Complex.add_re, Complex.mul_re,
    Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  norm_num; ring

theorem ordinaryDenominatorPolynomial_upper_im (Y v l m u : ℝ) :
    (ordinaryDenominatorPolynomial Y v l m (Complex.I * u)).im =
      4 * u * v * (Y - u ^ 2) := by
  simp only [ordinaryDenominatorPolynomial, pow_two, Complex.add_re, Complex.mul_re,
    Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  norm_num; ring

theorem ordinaryDenominatorPolynomial_upper_re_lower {Y v l m u : ℝ}
    (hY : 0 ≤ Y) (hu₂ : u ^ 2 ≤ Y / 4) (huv : |2 * u * v| ≤ Y / 4)
    (hl : 0 ≤ l) (hm : 0 ≤ m) :
    Y ^ 2 / 2 ≤ (ordinaryDenominatorPolynomial Y v l m (Complex.I * u)).re := by
  have hsub : 3 * Y / 4 ≤ Y - u ^ 2 := by linarith
  have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ 3 * Y / 4) hsub 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg (2 * u * v)) huv 2
  rw [sq_abs] at h₂
  rw [ordinaryDenominatorPolynomial_upper_re]
  nlinarith only [h₁, h₂, mul_nonneg hl hm]

theorem ordinaryDenominatorPolynomial_upper_im_lower {δ Y v l m u : ℝ}
    (hδ : 0 < δ) (hY : δ ≤ Y) (hu : 0 < u) (hu₂ : u ^ 2 ≤ Y / 4)
    (hv : 1 / 50 ≤ v) :
    3 / 50 * δ * u ≤ (ordinaryDenominatorPolynomial Y v l m (Complex.I * u)).im := by
  have hv₀ : 0 < v := lt_of_lt_of_le (by norm_num) hv
  rw [ordinaryDenominatorPolynomial_upper_im]
  calc
    _ = (3 * u) * ((1 / 50) * δ) := by ring
    _ ≤ (3 * u) * (v * Y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hv hY hδ.le hv₀.le) (by positivity)
    _ = (4 * u * v) * (3 * Y / 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

variable {d : ℕ}

theorem decayWeight_le_one (n : ℕ) : decayWeight n ≤ 1 := by
  unfold decayWeight
  have hn : 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith only [Nat.cast_nonneg (α := ℝ) n]
  simpa only [one_div_one] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hn

theorem frozenDSymbol_regularization_lower (ε : ℝ≥0) (t : ℝ) (r ξ : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    t + 9 / 10 * regularization ε ξ ≤ frozenDSymbol ε t r ξ := by
  have hi := modulation_inner_le_regularization ε r ξ hr
  have hl := (neg_le_neg hi).trans (neg_abs_le ⟪physicalMomentum ξ, r⟫_ℝ)
  unfold frozenDSymbol
  linarith only [hl, sq_nonneg ‖r‖]

theorem regularization_coordinate_lower (ε : ℝ≥0) (ξ : Point d) (j : Fin d) :
    20 * ε * decayWeight j.val * |physicalMomentum ξ j| ≤ regularization ε ξ := by
  have hsum := Finset.single_le_sum
    (s := Finset.univ) (f := fun i : Fin d =>
      decayWeight i.val * Real.sqrt (1 + (physicalMomentum ξ i) ^ 2))
    (fun i _ => mul_nonneg (decayWeight_pos i.val).le (Real.sqrt_nonneg _))
    (Finset.mem_univ j)
  calc
    _ ≤ 20 * ε * (decayWeight j.val * Real.sqrt (1 + (physicalMomentum ξ j) ^ 2)) :=
      by nlinarith only [abs_le_sqrt_one_add_sq (physicalMomentum ξ j),
        mul_nonneg ε.coe_nonneg (decayWeight_pos j.val).le]
    _ ≤ 20 * ε * ∑ i : Fin d,
        decayWeight i.val * Real.sqrt (1 + (physicalMomentum ξ i) ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := rfl

def ordinaryFrozenDenominatorPolynomial (ε : ℝ≥0) (t l : ℝ)
    (r ξ : Point d) (j : Fin d) (σ : ℝ) (z : ℂ) : ℂ :=
  ordinaryDenominatorPolynomial (frozenDSymbol ε t r ξ)
    (σ * (physicalMomentum ξ j + r j)) l
    (physicalCentralCutoff ((d : ℝ) / 2) (physicalMomentum ξ)) z

theorem ordinaryFrozenDenominator_upper_bounds (ε : ℝ≥0)
    {δ t l u σ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r ξ : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val) :
    (frozenDSymbol ε t r ξ) ^ 2 / 2 ≤
        (ordinaryFrozenDenominatorPolynomial ε t l r ξ j σ (Complex.I * u)).re ∧
      (1 / 25 ≤ σ * physicalMomentum ξ j →
        3 / 50 * δ * u ≤
          (ordinaryFrozenDenominatorPolynomial ε t l r ξ j σ (Complex.I * u)).im) := by
  let Y := frozenDSymbol ε t r ξ
  let g := regularization ε ξ
  let v := σ * (physicalMomentum ξ j + r j)
  have hY : δ ≤ Y := hδt.trans (frozenDSymbol_ge ε t r ξ hr)
  have hYg : t + 9 / 10 * g ≤ Y := frozenDSymbol_regularization_lower ε t r ξ hr
  have hg : 0 ≤ g := regularization_nonneg ε ξ
  have huε' : u ≤ ε := huε.trans
    (by simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left (decayWeight_le_one j.val) ε.coe_nonneg))
  have hrε : |r j| ≤ ε := (hr j).trans
    (by simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left (decayWeight_le_one j.val) ε.coe_nonneg))
  have hεsq : (ε : ℝ) ^ 2 ≤ δ / 1000 := by
    have hε1 : (ε : ℝ) ≤ 1 := hε.trans (by norm_num)
    exact (by nlinarith only [hε1, ε.coe_nonneg] : (ε : ℝ) ^ 2 ≤ ε).trans hεδ
  have hu₂ : u ^ 2 ≤ Y / 4 := by
    have hsq := pow_le_pow_left₀ hu.le huε' 2
    linarith only [hsq, hεsq, hY, hδ]
  have hvabs : |v| ≤ |physicalMomentum ξ j| + ε := by
    dsimp only [v]
    rw [abs_mul, hσ, one_mul]
    exact (abs_add_le _ _).trans (add_le_add_right hrε _)
  have hcoord := regularization_coordinate_lower ε ξ j
  have hprod : u * |v| ≤ g / 20 + (ε : ℝ) ^ 2 := by
    calc
      _ ≤ u * (|physicalMomentum ξ j| + ε) :=
        mul_le_mul_of_nonneg_left hvabs hu.le
      _ = u * |physicalMomentum ξ j| + u * ε := by ring
      _ ≤ (ε * decayWeight j.val) * |physicalMomentum ξ j| + ε * ε :=
        add_le_add (mul_le_mul_of_nonneg_right huε (abs_nonneg _))
          (mul_le_mul_of_nonneg_right huε' ε.coe_nonneg)
      _ ≤ _ := by change _ ≤ regularization ε ξ / 20 + _; nlinarith only [hcoord]
  have huv : |2 * u * v| ≤ Y / 4 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hu]
    nlinarith only [hprod, hεsq, hYg, hδt, hY, hδ, hg]
  refine ⟨ordinaryDenominatorPolynomial_upper_re_lower (hδ.le.trans hY) hu₂ huv hl
    (FrozenTrial.centralCutoff_nonneg _), ?_⟩
  intro hangular
  have hσr : σ * r j ≥ -ε := by
    have he : |σ * r j| = |r j| := by rw [abs_mul, hσ, one_mul]
    linarith only [neg_abs_le (σ * r j), he, hrε]
  have hv : 1 / 50 ≤ v := by dsimp only [v]; nlinarith only [hangular, hσr, hε]
  exact ordinaryDenominatorPolynomial_upper_im_lower hδ hY hu hu₂ hv

end HighDimensionalNeumannPolya
