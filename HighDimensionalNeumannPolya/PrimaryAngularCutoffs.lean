module

public import HighDimensionalNeumannPolya.SmoothCutoffDerivatives
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
Literal smooth functions for the primary angular splitting. The rotation
changes the diagonal entries only where its angle is a right angle or
zero; throughout the intervening interval the two entries are equal.
-/

@[expose] public noncomputable section

open scoped NNReal

namespace HighDimensionalNeumannPolya

def primaryAngularRise (u : ℝ) : ℝ :=
  Real.smoothTransition (48 * u - 3)

def primaryAngularFall (u : ℝ) : ℝ :=
  1 - Real.smoothTransition (24 * u - 3)

def primaryAngularAngle (u : ℝ) : ℝ :=
  Real.pi / 2 * (1 - Real.smoothTransition (24 * u - 2))

theorem primaryAngularRise_contDiff {n : ℕ∞} :
    ContDiff ℝ n primaryAngularRise := by
  exact Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id |>.sub contDiff_const)

theorem primaryAngularFall_contDiff {n : ℕ∞} :
    ContDiff ℝ n primaryAngularFall := by
  exact contDiff_const.sub
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id |>.sub contDiff_const))

theorem primaryAngularAngle_contDiff {n : ℕ∞} :
    ContDiff ℝ n primaryAngularAngle := by
  exact contDiff_const.mul (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id |>.sub contDiff_const)))

theorem primaryAngularRise_nonneg (u : ℝ) : 0 ≤ primaryAngularRise u :=
  Real.smoothTransition.nonneg _

theorem primaryAngularRise_le_one (u : ℝ) : primaryAngularRise u ≤ 1 :=
  Real.smoothTransition.le_one _

theorem primaryAngularFall_nonneg (u : ℝ) : 0 ≤ primaryAngularFall u :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

theorem primaryAngularFall_le_one (u : ℝ) : primaryAngularFall u ≤ 1 :=
  sub_le_self _ (Real.smoothTransition.nonneg _)

theorem primaryAngularRise_zero {u : ℝ} (hu : u ≤ 1 / 16) :
    primaryAngularRise u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith only [hu])

theorem primaryAngularRise_one {u : ℝ} (hu : 1 / 12 ≤ u) :
    primaryAngularRise u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [hu])

theorem primaryAngularFall_one {u : ℝ} (hu : u ≤ 1 / 8) :
    primaryAngularFall u = 1 := by
  unfold primaryAngularFall
  rw [Real.smoothTransition.zero_of_nonpos (by linarith only [hu]), sub_zero]

theorem primaryAngularFall_zero {u : ℝ} (hu : 1 / 6 ≤ u) :
    primaryAngularFall u = 0 := by
  unfold primaryAngularFall
  rw [Real.smoothTransition.one_of_one_le (by linarith only [hu]), sub_self]

theorem primaryAngularAngle_low {u : ℝ} (hu : u ≤ 1 / 12) :
    primaryAngularAngle u = Real.pi / 2 := by
  unfold primaryAngularAngle
  rw [Real.smoothTransition.zero_of_nonpos (by linarith only [hu]), sub_zero, mul_one]

theorem primaryAngularAngle_high {u : ℝ} (hu : 1 / 8 ≤ u) :
    primaryAngularAngle u = 0 := by
  unfold primaryAngularAngle
  rw [Real.smoothTransition.one_of_one_le (by linarith only [hu]), sub_self, mul_zero]

theorem primaryAngularRise_monotone : Monotone primaryAngularRise := by
  intro u v huv
  exact Real.smoothTransition.monotone (by linarith only [huv])

theorem primaryAngularFall_antitone : Antitone primaryAngularFall := by
  intro u v huv
  exact sub_le_sub_left (Real.smoothTransition.monotone (by linarith only [huv])) 1

theorem smoothTransition_affine_deriv_le (a b u : ℝ) :
    ‖deriv (fun v => Real.smoothTransition (a * v + b)) u‖ ≤
      ‖a‖ * FrozenTrial.transitionDerivativeBound := by
  have h := ((Real.smoothTransition.contDiff (n := ⊤)).differentiable
    (by norm_num) (a * u + b)).hasDerivAt.comp u
      (((hasDerivAt_id u).const_mul a).add_const b)
  change HasDerivAt (fun v => Real.smoothTransition (a * v + b)) _ u at h
  rw [h.deriv]
  simp only [mul_one, norm_mul]
  exact (mul_le_mul_of_nonneg_right
    (FrozenTrial.norm_deriv_smoothTransition_le _) (norm_nonneg a)).trans_eq (by ring)

theorem primaryAngularRise_deriv_le (u : ℝ) :
    ‖deriv primaryAngularRise u‖ ≤ 48 * FrozenTrial.transitionDerivativeBound := by
  change ‖deriv (fun v => Real.smoothTransition (48 * v - 3)) u‖ ≤ _
  simpa [sub_eq_add_neg] using
    smoothTransition_affine_deriv_le 48 (-3) u

theorem primaryAngularFall_deriv_le (u : ℝ) :
    ‖deriv primaryAngularFall u‖ ≤ 24 * FrozenTrial.transitionDerivativeBound := by
  have hf : Differentiable ℝ (fun v => Real.smoothTransition (24 * v - 3)) :=
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul contDiff_id |>.sub contDiff_const) : ContDiff ℝ 1 _).differentiable
        (by norm_num)
  have h := (hasDerivAt_const u (1 : ℝ)).sub (hf u).hasDerivAt
  change HasDerivAt primaryAngularFall _ u at h
  rw [h.deriv]
  simp only [zero_sub, norm_neg]
  simpa [sub_eq_add_neg] using smoothTransition_affine_deriv_le 24 (-3) u

theorem primaryAngularAngle_deriv_le (u : ℝ) :
    ‖deriv primaryAngularAngle u‖ ≤
      12 * Real.pi * FrozenTrial.transitionDerivativeBound := by
  have hf : Differentiable ℝ (fun v => Real.smoothTransition (24 * v - 2)) :=
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul contDiff_id |>.sub contDiff_const) : ContDiff ℝ 1 _).differentiable
        (by norm_num)
  have h := ((hasDerivAt_const u (1 : ℝ)).sub (hf u).hasDerivAt).const_mul (Real.pi / 2)
  change HasDerivAt primaryAngularAngle _ u at h
  rw [h.deriv]
  simp only [zero_sub, norm_mul, norm_neg]
  have hb : ‖deriv (fun v => Real.smoothTransition (24 * v - 2)) u‖ ≤
      24 * FrozenTrial.transitionDerivativeBound := by
    simpa [sub_eq_add_neg] using smoothTransition_affine_deriv_le 24 (-2) u
  exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq (by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < Real.pi / 2)]
    ring)

def primaryAngularDerivativeBound : ℝ≥0 :=
  ⟨48 * FrozenTrial.transitionDerivativeBound, by
    exact mul_nonneg (by norm_num) FrozenTrial.transitionDerivativeBound_pos.le⟩

theorem primaryAngularRise_lipschitz :
    LipschitzWith primaryAngularDerivativeBound primaryAngularRise :=
  lipschitzWith_of_nnNorm_deriv_le
    ((primaryAngularRise_contDiff (n := 1)).differentiable (by norm_num))
    primaryAngularRise_deriv_le

theorem primaryAngularFall_lipschitz :
    LipschitzWith primaryAngularDerivativeBound primaryAngularFall := by
  apply lipschitzWith_of_nnNorm_deriv_le
    ((primaryAngularFall_contDiff (n := 1)).differentiable (by norm_num))
  intro u
  exact (primaryAngularFall_deriv_le u).trans (by
    change 24 * FrozenTrial.transitionDerivativeBound ≤
      48 * FrozenTrial.transitionDerivativeBound
    nlinarith only [FrozenTrial.transitionDerivativeBound_pos.le])

theorem primaryAngular_rotation_diagonal (u : ℝ) :
    let c := Real.cos (primaryAngularAngle u)
    let s := Real.sin (primaryAngularAngle u)
    c ^ 2 + s ^ 2 * (primaryAngularRise u * primaryAngularFall u) = primaryAngularRise u ∧
      s ^ 2 + c ^ 2 * (primaryAngularRise u * primaryAngularFall u) = primaryAngularFall u ∧
      c * s * (1 - primaryAngularRise u * primaryAngularFall u) = 0 := by
  dsimp only
  by_cases hl : u ≤ 1 / 12
  · rw [primaryAngularAngle_low hl, Real.cos_pi_div_two, Real.sin_pi_div_two,
      primaryAngularFall_one (by linarith only [hl])]
    simp only [zero_pow (by decide : 2 ≠ 0), one_pow, one_mul, mul_one, zero_add,
      zero_mul, add_zero, and_self]
  by_cases hh : 1 / 8 ≤ u
  · rw [primaryAngularAngle_high hh, Real.cos_zero, Real.sin_zero,
      primaryAngularRise_one (by linarith only [hh])]
    simp only [zero_pow (by decide : 2 ≠ 0), one_pow, one_mul, zero_add,
      zero_mul, add_zero, and_self]
  rw [primaryAngularRise_one (le_of_not_ge hl),
    primaryAngularFall_one (le_of_not_ge hh)]
  have h := Real.sin_sq_add_cos_sq (primaryAngularAngle u)
  constructor
  · simpa only [mul_one, add_comm] using h
  constructor
  · simpa only [mul_one] using h
  · ring

end HighDimensionalNeumannPolya
