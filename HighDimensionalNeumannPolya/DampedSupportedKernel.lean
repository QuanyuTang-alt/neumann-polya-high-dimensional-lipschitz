module

public import HighDimensionalNeumannPolya.SupportedKernelHeat
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
The literal heat-damped displacement qτ and its quadratic remainder.
Actual supported kernel-square integrals have relative heat bounds;
the squared replacement error gains τ², as required for a τ gain in
the Hilbert–Schmidt norm. The position-multiplier realization and the
relative cyclic trace comparison are separate obligations.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem exp_neg_quadratic_upper {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2 - Real.exp (-x))
      (x - 1 + Real.exp (-x)) x := by
    convert (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
      (((hasDerivAt_id x).pow 2).div_const 2)).sub (hasDerivAt_id x).neg.exp using 1 <;>
      first | (ext y; rfl) | (dsimp; ring)
  have hm := monotone_of_hasDerivAt_nonneg hd (fun x => by
    change 0 ≤ x - 1 + Real.exp (-x)
    have h := Real.add_one_le_exp (-x)
    linarith only [h])
  have h := hm hu
  norm_num only [sub_zero, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero,
    neg_zero, Real.exp_zero, sub_self] at h
  linarith only [h]

def dampedDisplacement (τ q : ℝ) : ℝ :=
  (1 - Real.exp (-τ * q)) / τ

theorem dampedDisplacement_nonneg {τ q : ℝ} (hτ : 0 < τ) (hq : 0 ≤ q) :
    0 ≤ dampedDisplacement τ q :=
  div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ.le) hq))) hτ.le

theorem dampedDisplacement_le {τ : ℝ} (hτ : 0 < τ) (q : ℝ) :
    dampedDisplacement τ q ≤ q := by
  unfold dampedDisplacement
  apply (div_le_iff₀ hτ).mpr
  have h := Real.add_one_le_exp (-τ * q)
  linarith only [h]

theorem dampedDisplacement_error_le {τ q : ℝ} (hτ : 0 < τ) (hq : 0 ≤ q) :
    q - dampedDisplacement τ q ≤ τ * q ^ 2 / 2 := by
  have h := exp_neg_quadratic_upper (mul_nonneg hτ.le hq)
  rw [show -(τ * q) = -τ * q by ring] at h
  have hr : q - τ * q ^ 2 / 2 ≤ dampedDisplacement τ q := by
    change q - τ * q ^ 2 / 2 ≤ (1 - Real.exp (-τ * q)) / τ
    apply (le_div_iff₀ hτ).mpr
    nlinarith only [h]
  linarith only [hr]

theorem dampedDisplacement_sq_le {τ q : ℝ} (hτ : 0 < τ) (hq : 0 ≤ q) :
    dampedDisplacement τ q ^ 2 ≤ q ^ 2 :=
  pow_le_pow_left₀ (dampedDisplacement_nonneg hτ hq) (dampedDisplacement_le hτ q) 2

theorem dampedDisplacement_error_sq_le {τ q : ℝ} (hτ : 0 < τ) (hq : 0 ≤ q) :
    (q - dampedDisplacement τ q) ^ 2 ≤ (τ ^ 2 / 4) * q ^ 4 := by
  exact (pow_le_pow_left₀ (sub_nonneg.mpr (dampedDisplacement_le hτ q))
    (dampedDisplacement_error_le hτ hq) 2).trans_eq (by ring)

def frozenDampedPositionKernelSq (Ω : Opens (Point d)) (ε : ℝ≥0) (N : ℕ)
    (t τ : ℝ) (e : Point d) : ℝ≥0∞ :=
  ∫⁻ ξ : Point d, ∫⁻ η : Point d, ENNReal.ofReal
    (frozenPolynomialOverlap ε N t e (η - ξ) ξ *
      dampedDisplacement τ (momentumLength (η - ξ) ^ 2) ^ 2 *
        ‖positionKernel Ω ξ η‖ ^ 2)

def frozenDampingErrorKernelSq (Ω : Opens (Point d)) (ε : ℝ≥0) (N : ℕ)
    (t τ : ℝ) (e : Point d) : ℝ≥0∞ :=
  ∫⁻ ξ : Point d, ∫⁻ η : Point d, ENNReal.ofReal
    (frozenPolynomialOverlap ε N t e (η - ξ) ξ *
      (momentumLength (η - ξ) ^ 2 -
        dampedDisplacement τ (momentumLength (η - ξ) ^ 2)) ^ 2 *
          ‖positionKernel Ω ξ η‖ ^ 2)

theorem frozenDampedPositionKernelSq_le (Ω : Opens (Point d)) (ε : ℝ≥0)
    (N : ℕ) (t : ℝ) {τ : ℝ} (hτ : 0 < τ) (e : Point d) :
    frozenDampedPositionKernelSq Ω ε N t τ e ≤ frozenPositionKernelSq Ω ε N 2 t e := by
  apply lintegral_mono
  intro ξ
  apply lintegral_mono
  intro η
  apply ENNReal.ofReal_le_ofReal
  have h := dampedDisplacement_sq_le hτ (sq_nonneg (momentumLength (η - ξ)))
  rw [← pow_mul, show 2 * 2 = 4 from rfl] at h
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (frozenPolynomialOverlap_nonneg ε N t e (η - ξ) ξ))
    (sq_nonneg _)

theorem frozenDampingErrorKernelSq_le (Ω : Opens (Point d)) (ε : ℝ≥0)
    (N : ℕ) (t : ℝ) {τ : ℝ} (hτ : 0 < τ) (e : Point d) :
    frozenDampingErrorKernelSq Ω ε N t τ e ≤
      ENNReal.ofReal (τ ^ 2 / 4) * frozenPositionKernelSq Ω ε N 4 t e := by
  have hpoint (ξ η : Point d) :
      ENNReal.ofReal (frozenPolynomialOverlap ε N t e (η - ξ) ξ *
        (momentumLength (η - ξ) ^ 2 -
          dampedDisplacement τ (momentumLength (η - ξ) ^ 2)) ^ 2 *
            ‖positionKernel Ω ξ η‖ ^ 2) ≤
        ENNReal.ofReal (τ ^ 2 / 4) *
          ENNReal.ofReal (frozenPolynomialOverlap ε N t e (η - ξ) ξ *
            momentumLength (η - ξ) ^ (2 * 4) * ‖positionKernel Ω ξ η‖ ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ τ ^ 2 / 4)]
    apply ENNReal.ofReal_le_ofReal
    have h := dampedDisplacement_error_sq_le hτ (sq_nonneg (momentumLength (η - ξ)))
    rw [← pow_mul] at h
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (frozenPolynomialOverlap_nonneg ε N t e (η - ξ) ξ))
        (sq_nonneg _)).trans_eq (by ring)
  have hm := lintegral_mono (μ := volume) fun ξ => lintegral_mono (μ := volume) (hpoint ξ)
  unfold frozenDampingErrorKernelSq frozenPositionKernelSq
  refine hm.trans_eq ?_
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem frozenDampedPositionKernelSq_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) (ε : ℝ≥0) (N : ℕ)
    {t T τ : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) (hτ : 0 < τ)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2) (e : Point d) (he : ‖e‖ = 1) :
    frozenDampedPositionKernelSq Ω ε N t τ e ≤ ENNReal.ofReal
      (frozenOverlapMassBound ε N T * displacementGaussianHeatConstant (fullWeightExponent ε / 32) 2 *
        domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
          normalizedHeatLoss Ω hfinite (1 / 4)) :=
  (frozenDampedPositionKernelSq_le Ω ε N t hτ e).trans
    (frozenPositionKernelSq_heat_le Ω hfinite hpos hd ε N (by norm_num) ht hT hp e he)

theorem frozenDampingErrorKernelSq_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) (ε : ℝ≥0) (N : ℕ)
    {t T τ : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) (hτ : 0 < τ)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2) (e : Point d) (he : ‖e‖ = 1) :
    frozenDampingErrorKernelSq Ω ε N t τ e ≤ ENNReal.ofReal
      ((τ ^ 2 / 4) * (frozenOverlapMassBound ε N T *
        displacementGaussianHeatConstant (fullWeightExponent ε / 32) 4 *
          domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
            normalizedHeatLoss Ω hfinite (1 / 4))) := by
  have hb := frozenPositionKernelSq_heat_le Ω hfinite hpos hd ε N
    (by norm_num : 1 ≤ 4) ht hT hp e he
  have hmul := mul_le_mul' (le_refl (ENNReal.ofReal (τ ^ 2 / 4))) hb
  have h := (frozenDampingErrorKernelSq_le Ω ε N t hτ e).trans hmul
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ τ ^ 2 / 4)] at h
  exact h

end HighDimensionalNeumannPolya
