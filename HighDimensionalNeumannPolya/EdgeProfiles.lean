module

public import HighDimensionalNeumannPolya.EdgeProfileOperations

/-!
All five genuine scalar profiles, at the sharp edge and at every
positive regularization. The constants are independent of the scale.
-/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

inductive EdgeKind
  | root
  | square
  | xroot
  | defect
  | numerator
  deriving DecidableEq

def edgeProfile (k : ℝ → ℝ) : EdgeKind → ℝ → ℝ
  | .root => k
  | .square => fun x => k x * k x
  | .xroot => fun x => x * k x
  | .defect => fun x => x * k x - (k x * k x) * k x
  | .numerator => fun x => 2 * (x * (k x * k x)) - (k x * k x) * (k x * k x)

def edgeProfileConstant (C : ℝ) : EdgeKind → ℝ
  | .root => C
  | .square => 2 * C ^ 2
  | .xroot => 2 * C
  | .defect => 2 * C + 4 * C ^ 3
  | .numerator => 8 * C ^ 2 + 8 * C ^ 4

def edgeProfileDegree : EdgeKind → ℕ
  | .root => 0
  | .square => 1
  | .xroot => 1
  | .defect => 2
  | .numerator => 3

theorem HasEdgeBounds.profiles {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (b : EdgeKind) :
    HasEdgeBounds (edgeProfile k b) (edgeProfileConstant C b) (edgeProfileDegree b) := by
  have hh : HasEdgeBounds (fun x => k x * k x) (2 * C ^ 2) 1 := by
    convert h.mul h using 1; simp only [pow_two]; ring
  cases b with
  | root => exact h
  | square => exact hh
  | xroot => exact h.mul_x
  | defect =>
    have hp := (h.mul_x.enlarge (by norm_num : 1 ≤ 2)).sub (hh.mul h)
    convert hp using 1 <;> simp only [edgeProfile, edgeProfileConstant,
      edgeProfileDegree]; ring
  | numerator =>
    have hp := ((hh.mul_x.const_mul 2).enlarge (by norm_num : 2 ≤ 3)).sub (hh.mul hh)
    convert hp using 1 <;> simp only [edgeProfile, edgeProfileConstant,
      edgeProfileDegree, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ; ring

theorem sharpRoot_edgeBounds : HasEdgeBounds Real.sqrt 1 0 where
  constant_nonneg := by norm_num
  zero x hx := Real.sqrt_eq_zero_of_nonpos hx
  differentiable x hx := (Real.hasDerivAt_sqrt hx.ne').differentiableAt
  size x _ := by
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg x), pow_zero, one_mul]
    exact le_rfl
  derivative x hx := by
    rw [(Real.hasDerivAt_sqrt hx.ne').deriv, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 1 / (2 * Real.sqrt x)), pow_zero, one_mul]
    have hs := Real.sqrt_pos.mpr hx
    apply (div_le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt x) hs).mpr
    linarith only [hs]

theorem regularizedRoot_edgeBounds {a : ℝ} (ha : 0 < a) :
    HasEdgeBounds (FrozenTrial.cutoffRoot a) FrozenTrial.edgeDerivativeConstant 0 where
  constant_nonneg := zero_le_one.trans FrozenTrial.one_le_edgeDerivativeConstant
  zero x hx := by
    rw [FrozenTrial.cutoffRoot, Real.sqrt_eq_zero_of_nonpos hx, zero_mul]
  differentiable x hx := (FrozenTrial.cutoffRoot_hasDerivAt hx).differentiableAt
  size x _ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (FrozenTrial.cutoffRoot_nonneg a x), pow_zero, mul_one]
    exact (FrozenTrial.cutoffRoot_le_sqrt a x).trans
      (le_mul_of_one_le_left (Real.sqrt_nonneg _) FrozenTrial.one_le_edgeDerivativeConstant)
  derivative x hx := by
    simpa only [pow_zero, mul_one] using FrozenTrial.norm_deriv_cutoffRoot_le ha hx

def sharpEdgeProfile (b : EdgeKind) : ℝ → ℝ := edgeProfile Real.sqrt b

def regularizedEdgeProfile (a : ℝ) (b : EdgeKind) : ℝ → ℝ :=
  edgeProfile (FrozenTrial.cutoffRoot a) b

theorem continuous_sharpEdgeProfile (b : EdgeKind) : Continuous (sharpEdgeProfile b) := by
  cases b <;> unfold sharpEdgeProfile edgeProfile <;> fun_prop

theorem continuous_regularizedEdgeProfile (a : ℝ) (b : EdgeKind) :
    Continuous (regularizedEdgeProfile a b) := by
  have hk := FrozenTrial.cutoffRoot_continuous a
  cases b <;> unfold regularizedEdgeProfile edgeProfile <;> fun_prop

theorem sharpEdgeProfile_bounds (b : EdgeKind) :
    HasEdgeBounds (sharpEdgeProfile b) (edgeProfileConstant 1 b) (edgeProfileDegree b) :=
  sharpRoot_edgeBounds.profiles b

theorem regularizedEdgeProfile_bounds {a : ℝ} (ha : 0 < a) (b : EdgeKind) :
    HasEdgeBounds (regularizedEdgeProfile a b)
      (edgeProfileConstant FrozenTrial.edgeDerivativeConstant b) (edgeProfileDegree b) :=
  (regularizedRoot_edgeBounds ha).profiles b

theorem regularizedEdgeProfile_square (a x : ℝ) :
    regularizedEdgeProfile a .square x = FrozenTrial.cutoffH a x := by
  unfold regularizedEdgeProfile edgeProfile FrozenTrial.cutoffH
  ring

theorem regularizedEdgeProfile_defect (a x : ℝ) :
    regularizedEdgeProfile a .defect x =
      (x - FrozenTrial.cutoffH a x) * FrozenTrial.cutoffRoot a x := by
  unfold regularizedEdgeProfile edgeProfile FrozenTrial.cutoffH
  ring

theorem regularizedEdgeProfile_numerator (a x : ℝ) :
    regularizedEdgeProfile a .numerator x = FrozenTrial.cutoffM a x := by
  unfold regularizedEdgeProfile edgeProfile FrozenTrial.cutoffM FrozenTrial.cutoffH
  ring

theorem regularizedEdgeProfile_difference_bounds {a : ℝ} (ha : 0 < a) (b : EdgeKind) :
    HasEdgeBounds (fun x => regularizedEdgeProfile a b x - sharpEdgeProfile b x)
      (edgeProfileConstant FrozenTrial.edgeDerivativeConstant b + edgeProfileConstant 1 b)
      (edgeProfileDegree b) :=
  (regularizedEdgeProfile_bounds ha b).sub (sharpEdgeProfile_bounds b)

theorem HasEdgeBounds.weighted_difference_sq_le {f : ℝ → ℝ} {C : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) {x y : ℝ} (hx : 0 < x) (hy : y ≤ x) (N : ℕ) :
    (1 + max x 0 + max y 0) ^ (2 * N) * (f x - f y) ^ 2 ≤
      (2 : ℝ) ^ (2 * N) * (16 * C ^ 2) *
        (1 + x) ^ (2 * N + 2 * M) * edgeMinimum (x - y) x := by
  have hbase : 1 + max x 0 + max y 0 ≤ 2 * (1 + x) := by
    rw [max_eq_left hx.le]
    have hm : max y 0 ≤ x := max_le hy hx.le
    linarith only [hm]
  have hp := pow_le_pow_left₀
    (by positivity : 0 ≤ 1 + max x 0 + max y 0) hbase (2 * N)
  calc
    _ ≤ (2 * (1 + x)) ^ (2 * N) *
        ((16 * C ^ 2 * (1 + x) ^ (2 * M)) * edgeMinimum (x - y) x) :=
      mul_le_mul hp (h.difference_sq_le_edge hx hy) (sq_nonneg _) (by
        have he := edgeMinimum_nonneg hx.le (x - y)
        positivity)
    _ = _ := by rw [mul_pow, pow_add]; ring

end HighDimensionalNeumannPolya
