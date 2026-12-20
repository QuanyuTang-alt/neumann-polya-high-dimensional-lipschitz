module

public import HighDimensionalNeumannPolya.AngularSmoothness
public import HighDimensionalNeumannPolya.RegularizationGeometry
public import HighDimensionalNeumannPolya.SmoothCutoffDerivatives

/-!
Actual derivatives in physical momentum coordinates. In particular,
the shell derivative uses the directional coordinate, rather than a
dimension-dependent full momentum norm.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def physicalRegularization (ε : ℝ≥0) (y : Point d) : ℝ :=
  regularization ε (momentumToFrequency y)

def physicalXSymbol (ε : ℝ≥0) (p t : ℝ) (y : Point d) : ℝ :=
  p + t + physicalRegularization ε y - ‖y‖ ^ 2

theorem physicalXSymbol_eq (ε : ℝ≥0) (p t : ℝ) (y : Point d) :
    physicalXSymbol ε p t y = frozenXSymbol ε p t (momentumToFrequency y) := by
  rw [physicalXSymbol, frozenXSymbol, physicalMomentum_momentumToFrequency]
  rfl

theorem contDiff_physicalRegularization (ε : ℝ≥0) {n : ℕ∞} :
    ContDiff ℝ n (physicalRegularization (d := d) ε) :=
  (contDiff_regularization ε).comp contDiff_momentumToFrequency

theorem physicalRegularization_sub_le (ε : ℝ≥0) (x y : Point d) :
    |physicalRegularization ε x - physicalRegularization ε y| ≤ 40 * ε * ‖x - y‖ := by
  have h := regularization_sub_le ε (momentumToFrequency x) (momentumToFrequency y)
  have he : physicalMomentum (momentumToFrequency x - momentumToFrequency y) = x - y := by
    rw [physicalMomentum, smul_sub, ← physicalMomentum, ← physicalMomentum,
      physicalMomentum_momentumToFrequency, physicalMomentum_momentumToFrequency]
  rwa [he] at h

theorem physicalRegularization_lipschitz (ε : ℝ≥0) :
    LipschitzWith (40 * ε) (physicalRegularization (d := d) ε) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs, NNReal.coe_mul,
    NNReal.coe_ofNat] using
    physicalRegularization_sub_le ε x y

theorem physicalRegularization_fderiv_le (ε : ℝ≥0) (y : Point d) :
    ‖fderiv ℝ (physicalRegularization ε) y‖ ≤ 40 * ε :=
  norm_fderiv_le_of_lipschitz ℝ (physicalRegularization_lipschitz ε)

theorem physicalRegularization_direction_le (ε : ℝ≥0) (y e : Point d) (he : ‖e‖ = 1) :
    |fderiv ℝ (physicalRegularization ε) y e| ≤ 40 * ε := by
  have h := ContinuousLinearMap.le_opNorm (fderiv ℝ (physicalRegularization ε) y) e
  rw [he, mul_one, Real.norm_eq_abs] at h
  exact h.trans (physicalRegularization_fderiv_le ε y)

theorem contDiff_physicalXSymbol (ε : ℝ≥0) (p t : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (physicalXSymbol (d := d) ε p t) :=
  (contDiff_const.add (contDiff_physicalRegularization ε)).sub
    (contDiff_id.norm_sq ℝ)

theorem physicalXSymbol_fderiv_apply (ε : ℝ≥0) (p t : ℝ) (y e : Point d) :
    fderiv ℝ (physicalXSymbol ε p t) y e =
      fderiv ℝ (physicalRegularization ε) y e - 2 * ⟪y, e⟫_ℝ := by
  have hg := ((contDiff_physicalRegularization ε (n := ⊤)).differentiable
    (by norm_num) y).hasFDerivAt.const_add (p + t)
  have h := hg.sub (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  change HasFDerivAt (physicalXSymbol ε p t) _ y at h
  rw [h.fderiv]
  simp only [sub_apply, innerSL_apply_apply, two_smul, two_mul, add_apply]

theorem physicalXSymbol_direction_le (ε : ℝ≥0) (p t : ℝ)
    (y e : Point d) (he : ‖e‖ = 1) :
    |fderiv ℝ (physicalXSymbol ε p t) y e| ≤ 40 * ε + 2 * |⟪y, e⟫_ℝ| := by
  rw [physicalXSymbol_fderiv_apply]
  exact (abs_sub _ _).trans (by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact add_le_add (physicalRegularization_direction_le ε y e he) le_rfl)

theorem physicalCutoffRoot_direction_le (ε : ℝ≥0) (p t : ℝ) {a : ℝ}
    (ha : 0 < a) (y e : Point d) (he : ‖e‖ = 1) :
    |fderiv ℝ (fun y => FrozenTrial.cutoffRoot a (physicalXSymbol ε p t y)) y e| ≤
      FrozenTrial.rootDerivativeBound a ha * (40 * ε + 2 * |⟪y, e⟫_ℝ|) := by
  have hd := ((contDiff_physicalXSymbol ε p t (n := ⊤)).differentiable
    (by norm_num) y).hasFDerivAt
  have hk := ((FrozenTrial.cutoffRoot_contDiff ha).differentiable
    (by norm_num) (physicalXSymbol ε p t y)).hasDerivAt.comp_hasFDerivAt y hd
  change HasFDerivAt (fun y => FrozenTrial.cutoffRoot a (physicalXSymbol ε p t y)) _ y at hk
  rw [hk.fderiv, smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul (by
    simpa only [Real.norm_eq_abs] using FrozenTrial.cutoffRoot_deriv_le ha (physicalXSymbol ε p t y))
    (physicalXSymbol_direction_le ε p t y e he) (abs_nonneg _)
    (FrozenTrial.rootDerivativeBound a ha).coe_nonneg

end HighDimensionalNeumannPolya
