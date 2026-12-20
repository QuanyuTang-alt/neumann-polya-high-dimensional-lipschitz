module

public import HighDimensionalNeumannPolya.Weyl
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
The normalized radial density at the energy shell `p + t`, and its
dimension-independent exponential bounds. The coordinate is
`x = p + t - |physical momentum|²`. The identification with the actual
Euclidean integral is developed separately.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace HighDimensionalNeumannPolya

def radialDensity (p t x : ℝ) : ℝ :=
  (Iio (p + t)).indicator (fun x => (1 + (t - x) / p) ^ (p - 1)) x

theorem measurable_radialDensity {p : ℝ} (hp : 1 ≤ p) (t : ℝ) :
    Measurable (radialDensity p t) := by
  exact ((Real.continuous_rpow_const (by linarith only [hp] : 0 ≤ p - 1)).comp
    (by fun_prop : Continuous fun x : ℝ => 1 + (t - x) / p)).measurable.indicator
      measurableSet_Iio

theorem radialDensity_nonneg {p t : ℝ} (hp : 0 < p) (x : ℝ) :
    0 ≤ radialDensity p t x := by
  apply indicator_nonneg
  intro y hy
  change y < p + t at hy
  apply Real.rpow_nonneg
  have h : 0 < 1 + (t - y) / p := by
    have hdiv : -1 < (t - y) / p :=
      (lt_div_iff₀ hp).mpr (by linarith only [hy])
    linarith only [hdiv]
  exact h.le

theorem radialDensity_le_exp {p t x : ℝ} (hp : 2 ≤ p)
    (ht : 0 ≤ t) (hx : 0 ≤ x) :
    radialDensity p t x ≤ Real.exp t * Real.exp (-x / 2) := by
  by_cases hxt : x < p + t
  · rw [radialDensity, indicator_of_mem hxt]
    have hp0 : 0 < p := by linarith only [hp]
    have hb : 0 < 1 + (t - x) / p := by
      have hdiv : -1 < (t - x) / p := (lt_div_iff₀ hp0).mpr (by linarith only [hxt])
      linarith only [hdiv]
    have hlog := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hb)
      (show 0 ≤ p - 1 by linarith only [hp])
    have hratio : (t - x) / p * (p - 1) ≤ t - x / 2 := by
      have htx : 0 ≤ t + (p / 2 - 1) * x :=
        add_nonneg ht (mul_nonneg (by linarith only [hp]) hx)
      have heq : (t - x) / p * (p - 1) = ((t - x) * (p - 1)) / p := by ring
      rw [heq, div_le_iff₀ hp0]
      nlinarith only [htx]
    rw [Real.rpow_def_of_pos hb, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have heq : (1 + (t - x) / p - 1) * (p - 1) = (t - x) / p * (p - 1) := by ring
    rw [heq] at hlog
    exact (hlog.trans hratio).trans_eq (by ring)
  · rw [radialDensity, indicator_of_notMem hxt]
    positivity

theorem radialDensity_le_exp_negative {p t x : ℝ} (hp : 2 ≤ p)
    (ht : 0 ≤ t) (hx : x ≤ 0) :
    radialDensity p t x ≤ Real.exp (t - x) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hxt : x < p + t := by linarith only [hp0, ht, hx]
  have hu : 0 ≤ (t - x) / p := div_nonneg (sub_nonneg.mpr (hx.trans ht)) hp0.le
  rw [radialDensity, indicator_of_mem hxt,
    Real.rpow_def_of_pos (by linarith only [hu] : 0 < 1 + (t - x) / p)]
  apply Real.exp_le_exp.mpr
  have hlog := mul_le_mul_of_nonneg_right
    (Real.log_le_sub_one_of_pos (by linarith only [hu] : 0 < 1 + (t - x) / p))
    (show 0 ≤ p - 1 by linarith only [hp])
  calc
    _ ≤ ((1 + (t - x) / p) - 1) * (p - 1) := hlog
    _ = (t - x) / p * (p - 1) := by ring
    _ ≤ (t - x) / p * p := mul_le_mul_of_nonneg_left (by linarith) hu
    _ = t - x := div_mul_cancel₀ _ hp0.ne'

def polynomialExpConstant (N : ℕ) : ℝ :=
  4 ^ N * (N.factorial : ℝ) * Real.exp (1 / 4)

theorem polynomialExpConstant_pos (N : ℕ) : 0 < polynomialExpConstant N := by
  unfold polynomialExpConstant
  positivity

theorem polynomial_exp_le (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ N * Real.exp (-x / 2) ≤
      polynomialExpConstant N * Real.exp (-x / 4) := by
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have h := (div_le_iff₀ hf).mp
    (Real.pow_div_factorial_le_exp ((1 + x) / 4)
      (by positivity : 0 ≤ (1 + x) / 4) N)
  have heq : (1 + x) ^ N = 4 ^ N * ((1 + x) / 4) ^ N := by
    rw [← mul_pow]
    congr 1
    ring
  have hm := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 4 ^ N by positivity)
  have hm' := mul_le_mul_of_nonneg_right hm (Real.exp_pos (-x / 2)).le
  rw [← heq] at hm'
  calc
    _ ≤ (4 ^ N * (Real.exp ((1 + x) / 4) * N.factorial)) *
        Real.exp (-x / 2) := hm'
    _ = _ := by
      unfold polynomialExpConstant
      rw [show (1 + x) / 4 = 1 / 4 + x / 4 by ring, Real.exp_add]
      have hexp : Real.exp (x / 4) * Real.exp (-x / 2) = Real.exp (-x / 4) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        _ = (4 ^ N * (N.factorial : ℝ) * Real.exp (1 / 4)) *
            (Real.exp (x / 4) * Real.exp (-x / 2)) := by ring
        _ = _ := by rw [hexp]

end HighDimensionalNeumannPolya
