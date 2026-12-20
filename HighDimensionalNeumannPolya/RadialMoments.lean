module

public import HighDimensionalNeumannPolya.RadialIntegration

/-!
Uniform polynomial radial moments and shifted tails. These bounds keep
the exact normalization by the classical Weyl volume.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

theorem radialTailProfile_le {p t s x : ℝ} (hp : 2 ≤ p)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hx : s ≤ x) (N : ℕ) :
    (1 + x - s) ^ N * radialDensity p t x ≤
      (polynomialExpConstant N * Real.exp t * Real.exp (-s / 4)) *
        Real.exp (-x / 4) := by
  have hu : 0 ≤ x - s := sub_nonneg.mpr hx
  have hρ := mul_le_mul_of_nonneg_left
    (radialDensity_le_exp hp ht (hs.trans hx))
    (pow_nonneg (by linarith only [hu] : 0 ≤ 1 + x - s) N)
  have hm := mul_le_mul_of_nonneg_left (polynomial_exp_le N hu)
    (mul_nonneg (Real.exp_pos t).le (Real.exp_pos (-s / 2)).le)
  have heq : Real.exp (-x / 2) =
      Real.exp (-s / 2) * Real.exp (-(x - s) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have heq' : Real.exp (-s / 2) * Real.exp (-(x - s) / 4) =
      Real.exp (-s / 4) * Real.exp (-x / 4) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ (1 + x - s) ^ N * (Real.exp t * Real.exp (-x / 2)) := hρ
    _ = (Real.exp t * Real.exp (-s / 2)) *
        ((1 + (x - s)) ^ N * Real.exp (-(x - s) / 2)) := by
      rw [heq, show 1 + x - s = 1 + (x - s) by ring]
      ring
    _ ≤ (Real.exp t * Real.exp (-s / 2)) *
        (polynomialExpConstant N * Real.exp (-(x - s) / 4)) := hm
    _ = _ := by
      calc
        _ = (polynomialExpConstant N * Real.exp t) *
            (Real.exp (-s / 2) * Real.exp (-(x - s) / 4)) := by ring
        _ = _ := by rw [heq']; ring

theorem integrableOn_radialTail {p t s : ℝ} (hp : 2 ≤ p)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (N : ℕ) :
    IntegrableOn (fun x => (1 + x - s) ^ N * radialDensity p t x) (Ioi s) := by
  have hi : IntegrableOn (fun x : ℝ => Real.exp (-x / 4)) (Ioi s) := by
    apply (integrableOn_exp_mul_Ioi (by norm_num : (-1 / 4 : ℝ) < 0) s).congr
    exact Filter.Eventually.of_forall fun x => by
      change Real.exp ((-1 / 4) * x) = Real.exp (-x / 4)
      congr 1
      ring
  apply (hi.const_mul (polynomialExpConstant N * Real.exp t * Real.exp (-s / 4))).mono'
  · exact ((by fun_prop : Continuous fun x : ℝ => (1 + x - s) ^ N).measurable.mul
      (measurable_radialDensity (by linarith only [hp]) t)).aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change s < x at hx
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (pow_nonneg (by linarith only [hx] : 0 ≤ 1 + x - s) N)
        (radialDensity_nonneg (by linarith only [hp]) x))]
    exact radialTailProfile_le hp ht hs hx.le N

theorem radialTailMoment_le {p t s : ℝ} (hp : 2 ≤ p)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (N : ℕ) :
    (∫ x in Ioi s, (1 + x - s) ^ N * radialDensity p t x) ≤
      4 * polynomialExpConstant N * Real.exp t * Real.exp (-s / 2) := by
  have hi : IntegrableOn (fun x : ℝ => Real.exp (-x / 4)) (Ioi s) := by
    apply (integrableOn_exp_mul_Ioi (by norm_num : (-1 / 4 : ℝ) < 0) s).congr
    exact Filter.Eventually.of_forall fun x => by
      change Real.exp ((-1 / 4) * x) = Real.exp (-x / 4)
      congr 1
      ring
  have h := integral_mono_ae (integrableOn_radialTail hp ht hs N)
    (hi.const_mul (polynomialExpConstant N * Real.exp t * Real.exp (-s / 4)))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact radialTailProfile_le hp ht hs hx.le N)
  have hInt : (∫ x in Ioi s, Real.exp (-x / 4)) = 4 * Real.exp (-s / 4) := by
    have heq : (fun x : ℝ => Real.exp (-x / 4)) =
        (fun x => Real.exp ((-1 / 4) * x)) := by
      funext x
      congr 1
      ring
    rw [heq, integral_exp_mul_Ioi (by norm_num : (-1 / 4 : ℝ) < 0)]
    rw [show (-1 / 4 : ℝ) * s = -s / 4 by ring]
    ring
  rw [integral_const_mul, hInt] at h
  have heq : Real.exp (-s / 4) * Real.exp (-s / 4) = Real.exp (-s / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  exact h.trans_eq (by
    calc
      _ = (4 * polynomialExpConstant N * Real.exp t) *
          (Real.exp (-s / 4) * Real.exp (-s / 4)) := by ring
      _ = _ := by rw [heq])

theorem radialMoment_le {p t : ℝ} (hp : 2 ≤ p) (ht : 0 ≤ t) (N : ℕ) :
    (∫ x in Ioi (0 : ℝ), (1 + x) ^ N * radialDensity p t x) ≤
      4 * polynomialExpConstant N * Real.exp t := by
  simpa only [sub_zero, neg_zero, zero_div, Real.exp_zero, mul_one] using
    radialTailMoment_le hp ht (le_refl (0 : ℝ)) N

theorem normalized_shellTailMoment_le {d : ℕ} (hd : 4 ≤ d)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (N : ℕ) :
    (∫ ξ : Point d, (Ioi s).indicator (fun x => (1 + x - s) ^ N) (shellX d t ξ)) /
        weyl d 1 ((d : ℝ) / 2) ≤
      4 * polynomialExpConstant N * Real.exp t * Real.exp (-s / 2) := by
  rw [integral_shellX_normalized (by omega : 0 < d)]
  have heq : (fun x => radialDensity ((d : ℝ) / 2) t x *
      (Ioi s).indicator (fun x => (1 + x - s) ^ N) x) =
      (Ioi s).indicator (fun x => (1 + x - s) ^ N *
        radialDensity ((d : ℝ) / 2) t x) := by
    funext x
    by_cases hx : x ∈ Ioi s
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      ring
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
  rw [heq, integral_indicator measurableSet_Ioi]
  apply radialTailMoment_le _ ht hs N
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  linarith only [hd']

end HighDimensionalNeumannPolya
