module

public import HighDimensionalNeumannPolya.EdgeProfile

/-! Algebraic closure of the proved polynomial edge bounds. -/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

theorem sqrt_le_one_add {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt x ≤ 1 + x := by
  nlinarith only [Real.sq_sqrt hx, Real.sqrt_nonneg x,
    sq_nonneg (Real.sqrt x - 1)]

namespace HasEdgeBounds

variable {f g : ℝ → ℝ} {C D : ℝ} {M N : ℕ}

theorem enlarge (h : HasEdgeBounds f C M) (hMN : M ≤ N) :
    HasEdgeBounds f C N where
  constant_nonneg := h.constant_nonneg
  zero := h.zero
  differentiable := h.differentiable
  size x hx := (h.size x hx).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [hx]) hMN)
        h.constant_nonneg) (Real.sqrt_nonneg x))
  derivative x hx := (h.derivative x hx).trans
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [hx]) hMN)
        h.constant_nonneg) (Real.sqrt_nonneg x))

theorem add (h : HasEdgeBounds f C M) (hg : HasEdgeBounds g D M) :
    HasEdgeBounds (fun x => f x + g x) (C + D) M where
  constant_nonneg := add_nonneg h.constant_nonneg hg.constant_nonneg
  zero x hx := by rw [h.zero x hx, hg.zero x hx, add_zero]
  differentiable x hx := (h.differentiable x hx).add (hg.differentiable x hx)
  size x hx := (norm_add_le _ _).trans (by
    have h₁ := h.size x hx
    have h₂ := hg.size x hx
    linarith only [h₁, h₂])
  derivative x hx := by
    change ‖deriv (f + g) x‖ ≤ _
    rw [((h.differentiable x hx).hasDerivAt.add
      (hg.differentiable x hx).hasDerivAt).deriv]
    exact (norm_add_le _ _).trans (by
      have h₁ := h.derivative x hx
      have h₂ := hg.derivative x hx
      have heq : (C + D) * (1 + x) ^ M / Real.sqrt x =
          C * (1 + x) ^ M / Real.sqrt x + D * (1 + x) ^ M / Real.sqrt x := by ring
      linarith only [h₁, h₂, heq])

theorem neg (h : HasEdgeBounds f C M) :
    HasEdgeBounds (fun x => -f x) C M where
  constant_nonneg := h.constant_nonneg
  zero x hx := by rw [h.zero x hx, neg_zero]
  differentiable x hx := (h.differentiable x hx).neg
  size x hx := by simpa only [norm_neg] using h.size x hx
  derivative x hx := by
    change ‖deriv (-f) x‖ ≤ _
    rw [((h.differentiable x hx).hasDerivAt.neg).deriv, norm_neg]
    exact h.derivative x hx

theorem sub (h : HasEdgeBounds f C M) (hg : HasEdgeBounds g D M) :
    HasEdgeBounds (fun x => f x - g x) (C + D) M := by
  simpa only [sub_eq_add_neg] using h.add hg.neg

theorem const_mul (h : HasEdgeBounds f C M) (r : ℝ) :
    HasEdgeBounds (fun x => r * f x) (‖r‖ * C) M where
  constant_nonneg := mul_nonneg (norm_nonneg _) h.constant_nonneg
  zero x hx := by rw [h.zero x hx, mul_zero]
  differentiable x hx := (h.differentiable x hx).const_mul r
  size x hx := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (h.size x hx) (norm_nonneg r)).trans_eq (by ring)
  derivative x hx := by
    rw [deriv_const_mul r (h.differentiable x hx), norm_mul]
    exact (mul_le_mul_of_nonneg_left (h.derivative x hx) (norm_nonneg r)).trans_eq
      (by ring)

theorem mul (h : HasEdgeBounds f C M) (hg : HasEdgeBounds g D N) :
    HasEdgeBounds (fun x => f x * g x) (2 * C * D) (M + N + 1) where
  constant_nonneg := mul_nonneg (mul_nonneg (by norm_num) h.constant_nonneg)
    hg.constant_nonneg
  zero x hx := by rw [h.zero x hx, zero_mul]
  differentiable x hx := (h.differentiable x hx).mul (hg.differentiable x hx)
  size x hx := by
    have hC := h.constant_nonneg
    have hD := hg.constant_nonneg
    have hs : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
    have hA : 0 ≤ C * D * (1 + x) ^ (M + N) := by positivity
    rw [norm_mul]
    calc
      _ ≤ (C * (1 + x) ^ M * Real.sqrt x) *
          (D * (1 + x) ^ N * Real.sqrt x) :=
        mul_le_mul (h.size x hx) (hg.size x hx) (norm_nonneg _) (by positivity)
      _ = (C * D * (1 + x) ^ (M + N)) * Real.sqrt x ^ 2 := by
        rw [pow_add]; ring
      _ = (C * D * (1 + x) ^ (M + N)) * x := by rw [Real.sq_sqrt hx.le]
      _ ≤ (C * D * (1 + x) ^ (M + N)) *
          (2 * (1 + x) * Real.sqrt x) := by
        apply mul_le_mul_of_nonneg_left _ hA
        have hsqrt := sqrt_le_one_add hx.le
        have hsq := Real.sq_sqrt hx.le
        nlinarith only [hsqrt, hsq, hs, hx]
      _ = _ := by rw [pow_succ]; ring
  derivative x hx := by
    have hC := h.constant_nonneg
    have hD := hg.constant_nonneg
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    have hA : 0 ≤ 2 * C * D * (1 + x) ^ (M + N) := by positivity
    rw [deriv_fun_mul (h.differentiable x hx) (hg.differentiable x hx)]
    calc
      _ ≤ ‖deriv f x * g x‖ + ‖f x * deriv g x‖ := norm_add_le _ _
      _ ≤ (C * (1 + x) ^ M / Real.sqrt x) *
            (D * (1 + x) ^ N * Real.sqrt x) +
          (C * (1 + x) ^ M * Real.sqrt x) *
            (D * (1 + x) ^ N / Real.sqrt x) := by
        simp only [norm_mul]
        exact add_le_add
          (mul_le_mul (h.derivative x hx) (hg.size x hx) (norm_nonneg _) (by positivity))
          (mul_le_mul (h.size x hx) (hg.derivative x hx) (norm_nonneg _) (by positivity))
      _ = 2 * C * D * (1 + x) ^ (M + N) := by
        rw [pow_add]
        field_simp
        ; ring
      _ ≤ (2 * C * D * (1 + x) ^ (M + N)) * ((1 + x) / Real.sqrt x) :=
        le_mul_of_one_le_right hA ((one_le_div hs).mpr (sqrt_le_one_add hx.le))
      _ = _ := by rw [pow_succ]; ring

theorem mul_x (h : HasEdgeBounds f C M) :
    HasEdgeBounds (fun x => x * f x) (2 * C) (M + 1) where
  constant_nonneg := mul_nonneg (by norm_num) h.constant_nonneg
  zero x hx := by rw [h.zero x hx, mul_zero]
  differentiable x hx := differentiableAt_id.mul (h.differentiable x hx)
  size x hx := by
    have hC := h.constant_nonneg
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos hx]
    calc
      _ ≤ x * (C * (1 + x) ^ M * Real.sqrt x) :=
        mul_le_mul_of_nonneg_left (h.size x hx) hx.le
      _ ≤ (2 * (1 + x)) * (C * (1 + x) ^ M * Real.sqrt x) :=
        mul_le_mul_of_nonneg_right (by linarith only [hx]) (by positivity)
      _ = _ := by rw [pow_succ]; ring
  derivative x hx := by
    have hC := h.constant_nonneg
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    have hA : 0 ≤ 2 * C * (1 + x) ^ M / Real.sqrt x := by positivity
    change ‖deriv (fun z : ℝ => id z * f z) x‖ ≤ _
    rw [deriv_fun_mul differentiableAt_id (h.differentiable x hx), deriv_id, one_mul]
    simp only [id_eq]
    calc
      _ ≤ ‖f x‖ + ‖x * deriv f x‖ := norm_add_le _ _
      _ ≤ C * (1 + x) ^ M * Real.sqrt x +
          x * (C * (1 + x) ^ M / Real.sqrt x) := by
        rw [norm_mul, show ‖x‖ = x from Real.norm_of_nonneg hx.le]
        exact add_le_add (h.size x hx)
          (mul_le_mul_of_nonneg_left (h.derivative x hx) hx.le)
      _ = (2 * C * (1 + x) ^ M / Real.sqrt x) * x := by
        field_simp
        rw [Real.sq_sqrt hx.le]
        ring
      _ ≤ (2 * C * (1 + x) ^ M / Real.sqrt x) * (1 + x) :=
        mul_le_mul_of_nonneg_left (by linarith) hA
      _ = _ := by rw [pow_succ]; ring

end HasEdgeBounds

end HighDimensionalNeumannPolya
