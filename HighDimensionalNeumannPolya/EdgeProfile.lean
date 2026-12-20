module

public import HighDimensionalNeumannPolya.EdgeDifference

/-!
Polynomial square-root-edge bounds. The hypotheses in this auxiliary
structure will be proved for every actual profile used in the manuscript.
-/

@[expose] public noncomputable section

open Set

namespace HighDimensionalNeumannPolya

structure HasEdgeBounds (f : ℝ → ℝ) (C : ℝ) (M : ℕ) : Prop where
  constant_nonneg : 0 ≤ C
  zero : ∀ x, x ≤ 0 → f x = 0
  differentiable : ∀ x, 0 < x → DifferentiableAt ℝ f x
  size : ∀ x, 0 < x → ‖f x‖ ≤ C * (1 + x) ^ M * Real.sqrt x
  derivative : ∀ x, 0 < x → ‖deriv f x‖ ≤ C * (1 + x) ^ M / Real.sqrt x

namespace HasEdgeBounds

variable {f : ℝ → ℝ} {C : ℝ} {M : ℕ}

theorem norm_le_at_larger (h : HasEdgeBounds f C M)
    {x y : ℝ} (hx : 0 < x) (hy : y ≤ x) :
    ‖f y‖ ≤ C * (1 + x) ^ M * Real.sqrt x := by
  by_cases hy0 : 0 < y
  · apply (h.size y hy0).trans
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hy0]) (by
        linarith only [hy]) M) h.constant_nonneg)
      (Real.sqrt_le_sqrt hy) (Real.sqrt_nonneg y)
      (mul_nonneg h.constant_nonneg (by positivity))
  · rw [h.zero y (le_of_not_gt hy0), norm_zero]
    exact mul_nonneg (mul_nonneg h.constant_nonneg (by positivity))
      (Real.sqrt_nonneg x)

theorem difference_le_size (h : HasEdgeBounds f C M)
    {x y : ℝ} (hx : 0 < x) (hy : y ≤ x) :
    ‖f x - f y‖ ≤ 2 * C * (1 + x) ^ M * Real.sqrt x := by
  have h₁ := h.size x hx
  have h₂ := h.norm_le_at_larger hx hy
  exact (norm_sub_le _ _).trans (by linarith only [h₁, h₂])

theorem difference_near_le (h : HasEdgeBounds f C M)
    {x y : ℝ} (hx : 0 < x) (hy : y ≤ x) (hynear : x / 2 ≤ y) :
    ‖f x - f y‖ ≤
      (2 * C * (1 + x) ^ M / Real.sqrt x) * ‖x - y‖ := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  apply Convex.norm_image_sub_le_of_norm_deriv_le
    (s := Icc y x) (f := f)
    (fun z hz => h.differentiable z (by linarith only [hx, hynear, hz.1]))
    _ (convex_Icc y x) ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩
  intro z hz
  have hz0 : 0 < z := by linarith only [hx, hynear, hz.1]
  have hsz : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz0
  have hpoly : C * (1 + z) ^ M ≤ C * (1 + x) ^ M :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith only [hz.2]) M)
      h.constant_nonneg
  apply (h.derivative z hz0).trans
  apply (div_le_div_iff₀ hsz hsx).mpr
  have h₁ := mul_le_mul_of_nonneg_right hpoly hsx.le
  have h₂ := mul_le_mul_of_nonneg_left
    (sqrt_le_twice_sqrt hx (hynear.trans hz.1))
    (show 0 ≤ C * (1 + x) ^ M from mul_nonneg h.constant_nonneg (by positivity))
  nlinarith only [h₁, h₂]

theorem difference_sq_le_edge (h : HasEdgeBounds f C M)
    {x y : ℝ} (hx : 0 < x) (hy : y ≤ x) :
    (f x - f y) ^ 2 ≤
      (16 * C ^ 2 * (1 + x) ^ (2 * M)) * edgeMinimum (x - y) x := by
  have hA : 0 ≤ C * (1 + x) ^ M := mul_nonneg h.constant_nonneg (by positivity)
  have hsize := h.difference_le_size hx hy
  have hsizesq := mul_self_le_mul_self (norm_nonneg _) hsize
  simp only [Real.norm_eq_abs, ← sq, sq_abs, mul_pow, Real.sq_sqrt hx.le] at hsizesq
  have hp : ((1 + x) ^ M) ^ 2 = (1 + x) ^ (2 * M) := by
    rw [← pow_mul, Nat.mul_comm]
  rw [hp] at hsizesq
  have hK : 0 ≤ 16 * C ^ 2 * (1 + x) ^ (2 * M) := by positivity
  rw [edgeMinimum, mul_min_of_nonneg _ _ hK]
  apply le_min
  · nlinarith only [hsizesq, sq_nonneg C,
      mul_nonneg (sq_nonneg C) (pow_nonneg (by positivity : 0 ≤ 1 + x) (2 * M)),
      hx]
  · by_cases hynear : x / 2 ≤ y
    · have hn := h.difference_near_le hx hy hynear
      have hnsq := mul_self_le_mul_self (norm_nonneg _) hn
      simp only [Real.norm_eq_abs, ← sq, sq_abs, mul_pow, div_pow,
        Real.sq_sqrt hx.le, hp] at hnsq
      have hr : 0 ≤ (x - y) ^ 2 / x := div_nonneg (sq_nonneg _) hx.le
      calc
        _ ≤ 4 * C ^ 2 * (1 + x) ^ (2 * M) * ((x - y) ^ 2 / x) :=
          hnsq.trans_eq (by ring)
        _ ≤ _ := by
          nlinarith only [mul_nonneg
            (mul_nonneg (sq_nonneg C) (by positivity : 0 ≤ (1 + x) ^ (2 * M))) hr]
    · have hdist : x ^ 2 ≤ 4 * (x - y) ^ 2 := by
        nlinarith only [hx, le_of_not_ge hynear, sq_nonneg (x / 2 - y)]
      have hdist' : x ≤ 4 * ((x - y) ^ 2 / x) := by
        apply (le_div_iff₀ hx).mpr
          (show x * x ≤ 4 * (x - y) ^ 2 by nlinarith only [hdist])
          |>.trans_eq (by ring)
      calc
        _ ≤ (4 * C ^ 2 * (1 + x) ^ (2 * M)) * x :=
          hsizesq.trans_eq (by ring)
        _ ≤ (4 * C ^ 2 * (1 + x) ^ (2 * M)) *
            (4 * ((x - y) ^ 2 / x)) :=
          mul_le_mul_of_nonneg_left hdist' (by positivity)
        _ = _ := by ring

end HasEdgeBounds

end HighDimensionalNeumannPolya
