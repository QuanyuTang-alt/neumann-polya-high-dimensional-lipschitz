module

public import HighDimensionalNeumannPolya.OrdinaryAnalyticDenominator

/-!
The literal central angular region and the continuation in its penalty
parameter. The central cutoff is exactly one on this region; hence the
imaginary part of the denominator is the strip height itself.
-/

@[expose] public noncomputable section

open Set
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem centralAngular_norm_sq_le (y : Point d)
    (hy : ∀ i : Fin d, |y i| ≤ 1 / 5) :
    ‖y‖ ^ 2 ≤ (d : ℝ) / 25 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin d, (1 / 25 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have h := pow_le_pow_left₀ (abs_nonneg (y i)) (hy i) 2
      rw [sq_abs] at h
      norm_num at h
      exact h
    _ = _ := by simp; ring

theorem physicalCentralCutoff_eq_one_on_central {d : ℕ} (hd : 0 < d)
    (y : Point d) (hy : ∀ i : Fin d, |y i| ≤ 1 / 5) :
    physicalCentralCutoff ((d : ℝ) / 2) y = 1 := by
  apply FrozenTrial.centralCutoff_eq_one
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) / 2)).mpr
  have h := centralAngular_norm_sq_le y hy
  linarith only [h, hd₀]

def centralDenominatorPolynomial (Y m : ℝ) (z : ℂ) : ℂ :=
  Complex.ofReal (Y ^ 2) + z * Complex.ofReal m

theorem hasDerivAt_centralDenominatorPolynomial (Y m : ℝ) (z : ℂ) :
    HasDerivAt (centralDenominatorPolynomial Y m) (m : ℂ) z := by
  unfold centralDenominatorPolynomial
  convert
    (hasDerivAt_const z ((Y ^ 2 : ℝ) : ℂ)).add
      ((hasDerivAt_id z).mul_const (m : ℂ)) using 1 <;> simp
  funext w
  rfl

theorem centralDenominatorPolynomial_upper_re (Y m s u : ℝ) :
    (centralDenominatorPolynomial Y m ((s : ℂ) + Complex.I * u)).re =
      Y ^ 2 + s * m := by
  simp only [centralDenominatorPolynomial, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_im, Complex.add_im,
    Complex.I_re, Complex.I_im]
  ring

theorem centralDenominatorPolynomial_upper_im (Y m s u : ℝ) :
    (centralDenominatorPolynomial Y m ((s : ℂ) + Complex.I * u)).im = u * m := by
  simp only [centralDenominatorPolynomial, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_im, Complex.add_im,
    Complex.I_re, Complex.I_im]
  ring

def centralFrozenDenominatorPolynomial (ε : ℝ≥0) (t : ℝ)
    (r ξ : Point d) (z : ℂ) : ℂ :=
  centralDenominatorPolynomial (frozenDSymbol ε t r ξ)
    (physicalCentralCutoff ((d : ℝ) / 2) (physicalMomentum ξ)) z

theorem centralFrozenDenominator_upper_re_lower (ε : ℝ≥0)
    (t : ℝ) (r ξ : Point d) {s : ℝ} (hs : 0 ≤ s) (u : ℝ) :
    (frozenDSymbol ε t r ξ) ^ 2 ≤
      (centralFrozenDenominatorPolynomial ε t r ξ ((s : ℂ) + Complex.I * u)).re := by
  rw [centralFrozenDenominatorPolynomial, centralDenominatorPolynomial_upper_re]
  exact le_add_of_nonneg_right (mul_nonneg hs (FrozenTrial.centralCutoff_nonneg _))

theorem centralFrozenDenominator_upper_im_on_central (ε : ℝ≥0)
    (hd : 0 < d) (t : ℝ) (r ξ : Point d)
    (hξ : ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5) (s u : ℝ) :
    (centralFrozenDenominatorPolynomial ε t r ξ ((s : ℂ) + Complex.I * u)).im = u := by
  rw [centralFrozenDenominatorPolynomial, centralDenominatorPolynomial_upper_im,
    physicalCentralCutoff_eq_one_on_central hd (physicalMomentum ξ) hξ, mul_one]

theorem centralFrozenDenominator_deriv_on_central (ε : ℝ≥0)
    (hd : 0 < d) (t : ℝ) (r ξ : Point d)
    (hξ : ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5) (z : ℂ) :
    HasDerivAt (centralFrozenDenominatorPolynomial ε t r ξ) 1 z := by
  unfold centralFrozenDenominatorPolynomial
  rw [physicalCentralCutoff_eq_one_on_central hd (physicalMomentum ξ) hξ]
  simpa only [Complex.ofReal_one] using
    hasDerivAt_centralDenominatorPolynomial (frozenDSymbol ε t r ξ) 1 z

end HighDimensionalNeumannPolya
