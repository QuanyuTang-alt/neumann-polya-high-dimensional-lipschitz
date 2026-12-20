module

public import HighDimensionalNeumannPolya.SmoothCutoffDerivatives

/-!
An actual smooth partition on the half-line, with uniformly bounded
derivatives. Its finite sums telescope, so no convergence assumption is
needed when it is applied to a symbol with bounded support.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace HighDimensionalNeumannPolya

def smoothLayer : ℕ → ℝ → ℝ
  | 0, z => 1 - Real.smoothTransition z
  | n + 1, z => Real.smoothTransition (z - n) -
      Real.smoothTransition (z - (n + 1))

theorem smoothLayer_contDiff (n : ℕ) {k : ℕ∞} : ContDiff ℝ k (smoothLayer n) := by
  cases n with
  | zero => exact contDiff_const.sub Real.smoothTransition.contDiff
  | succ n =>
    exact (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).sub
      (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

theorem smoothLayer_nonneg (n : ℕ) (z : ℝ) : 0 ≤ smoothLayer n z := by
  cases n with
  | zero => exact sub_nonneg.mpr (Real.smoothTransition.le_one z)
  | succ n =>
    apply sub_nonneg.mpr
    exact Real.smoothTransition.monotone (by linarith)

theorem smoothLayer_le_one (n : ℕ) (z : ℝ) : smoothLayer n z ≤ 1 := by
  cases n with
  | zero =>
    change 1 - Real.smoothTransition z ≤ 1
    linarith only [Real.smoothTransition.nonneg z]
  | succ n =>
    change Real.smoothTransition (z - n) -
      Real.smoothTransition (z - (n + 1)) ≤ 1
    linarith only [Real.smoothTransition.le_one (z - n),
      Real.smoothTransition.nonneg (z - (n + 1))]

theorem smoothLayer_abs_le_one (n : ℕ) (z : ℝ) : |smoothLayer n z| ≤ 1 := by
  rw [abs_of_nonneg (smoothLayer_nonneg n z)]
  exact smoothLayer_le_one n z

theorem smoothLayer_zero_above (n : ℕ) {z : ℝ} (hz : (n : ℝ) + 1 ≤ z) :
    smoothLayer n z = 0 := by
  cases n with
  | zero =>
    change 1 - Real.smoothTransition z = 0
    rw [Real.smoothTransition.one_of_one_le (by simpa using hz), sub_self]
  | succ n =>
    change Real.smoothTransition (z - n) -
      Real.smoothTransition (z - (n + 1)) = 0
    rw [Real.smoothTransition.one_of_one_le (by push_cast at hz ⊢; linarith),
      Real.smoothTransition.one_of_one_le (by push_cast at hz ⊢; linarith), sub_self]

theorem smoothLayer_succ_zero_below (n : ℕ) {z : ℝ} (hz : z ≤ n) :
    smoothLayer (n + 1) z = 0 := by
  change Real.smoothTransition (z - n) -
    Real.smoothTransition (z - (n + 1)) = 0
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]

theorem smoothLayer_sum (K : ℕ) (z : ℝ) :
    (∑ n ∈ Finset.range (K + 1), smoothLayer n z) =
      1 - Real.smoothTransition (z - K) := by
  induction K with
  | zero => simp [smoothLayer]
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    change 1 - Real.smoothTransition (z - K) +
      (Real.smoothTransition (z - K) - Real.smoothTransition (z - (K + 1))) = _
    push_cast
    ring

theorem smoothLayer_sum_eq_one (K : ℕ) {z : ℝ} (hz : z ≤ K) :
    (∑ n ∈ Finset.range (K + 1), smoothLayer n z) = 1 := by
  rw [smoothLayer_sum, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hz), sub_zero]

theorem smoothLayer_deriv_le (n : ℕ) (z : ℝ) :
    |deriv (smoothLayer n) z| ≤ 2 * FrozenTrial.transitionDerivativeBound := by
  have hK := FrozenTrial.transitionDerivativeBound_pos.le
  have hbound (w : ℝ) : |deriv Real.smoothTransition w| ≤
      FrozenTrial.transitionDerivativeBound := by
    simpa only [Real.norm_eq_abs] using FrozenTrial.norm_deriv_smoothTransition_le w
  cases n with
  | zero =>
    have h := (hasDerivAt_const z (1 : ℝ)).sub
      ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by norm_num) z).hasDerivAt
    change HasDerivAt (smoothLayer 0) _ z at h
    rw [h.deriv]
    simp only [zero_sub, abs_neg]
    exact (hbound z).trans (by linarith)
  | succ n =>
    have h₁ := ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by norm_num)
      (z - n)).hasDerivAt.comp z ((hasDerivAt_id z).sub_const (n : ℝ))
    have h₂ := ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by norm_num)
      (z - (n + 1))).hasDerivAt.comp z
        ((hasDerivAt_id z).sub_const ((n : ℝ) + 1))
    have h := h₁.sub h₂
    change HasDerivAt (smoothLayer (n + 1)) _ z at h
    rw [h.deriv]
    simp only [mul_one]
    exact (abs_sub _ _).trans (by
      linarith only [hbound (z - n), hbound (z - (n + 1))])

end HighDimensionalNeumannPolya
