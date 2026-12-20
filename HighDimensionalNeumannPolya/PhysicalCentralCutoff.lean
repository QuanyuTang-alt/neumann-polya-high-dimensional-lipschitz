module

public import HighDimensionalNeumannPolya.PhysicalSymbolDerivatives

/-!
The literal central penalty in physical momentum coordinates has a
global Lipschitz constant independent of dimension and of p ≥ 1.
Its derivative is zero outside the actual central support.
-/

@[expose] public noncomputable section

open Set TopologicalSpace
open scoped InnerProductSpace NNReal Topology

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

def physicalCentralCutoff (p : ℝ) (y : Point d) : ℝ :=
  FrozenTrial.centralCutoff (‖y‖ ^ 2 / p)

theorem contDiff_physicalCentralCutoff (p : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (physicalCentralCutoff (d := d) p) :=
  FrozenTrial.centralCutoff_contDiff.comp ((contDiff_id.norm_sq ℝ).div_const p)

theorem physicalCentralCutoff_fderiv_zero {p : ℝ} (hp : 0 < p)
    (y : Point d) (hy : p / 2 < ‖y‖ ^ 2) :
    fderiv ℝ (physicalCentralCutoff p) y = 0 := by
  have hc : ContinuousAt (fun y : Point d => ‖y‖ ^ 2 / p) y :=
    ((continuous_id.norm.pow 2).div_const p).continuousAt
  have h : physicalCentralCutoff p =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    filter_upwards [hc.eventually_const_lt
      (show (1 / 2 : ℝ) < ‖y‖ ^ 2 / p from
        (lt_div_iff₀ hp).mpr (by linarith only [hy]))] with z hz
    exact FrozenTrial.centralCutoff_eq_zero hz.le
  rw [h.fderiv_eq]
  change fderiv ℝ (Function.const (Point d) (0 : ℝ)) y = 0
  rw [fderiv_const]
  rfl

theorem physicalCentralCutoff_fderiv_le {p : ℝ} (hp : 1 ≤ p) (y : Point d) :
    ‖fderiv ℝ (physicalCentralCutoff p) y‖ ≤
      8 * FrozenTrial.transitionDerivativeBound := by
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
  by_cases hy : p / 2 < ‖y‖ ^ 2
  · rw [physicalCentralCutoff_fderiv_zero hp0 y hy, norm_zero]
    exact mul_nonneg (by norm_num) FrozenTrial.transitionDerivativeBound_pos.le
  have hy0 : ‖y‖ ≤ p := by
    nlinarith only [le_of_not_gt hy, hp, norm_nonneg y, sq_nonneg (p - 1)]
  have hg := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_smul p⁻¹
  change HasFDerivAt (fun z : Point d => p⁻¹ * ‖z‖ ^ 2) _ y at hg
  have heq : (fun z : Point d => p⁻¹ * ‖z‖ ^ 2) = fun z => ‖z‖ ^ 2 / p := by
    ext z
    rw [div_eq_mul_inv, mul_comm]
  rw [heq] at hg
  have hν := (FrozenTrial.centralCutoff_contDiff.differentiable
    (by norm_num) (‖y‖ ^ 2 / p)).hasDerivAt.comp_hasFDerivAt y hg
  change HasFDerivAt (physicalCentralCutoff p) _ y at hν
  rw [hν.fderiv]
  have hbase : ‖(p⁻¹ : ℝ) • (2 • innerSL ℝ y)‖ ≤ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp0),
      two_smul]
    change p⁻¹ * ‖innerSL ℝ y + innerSL ℝ y‖ ≤ 2
    calc
      _ ≤ p⁻¹ * (‖innerSL ℝ y‖ + ‖innerSL ℝ y‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_pos.mpr hp0).le
      _ = 2 * (‖y‖ / p) := by rw [innerSL_apply_norm]; ring
      _ ≤ 2 := by
        have h := (div_le_one hp0).mpr hy0
        linarith only [h]
  rw [norm_smul]
  exact (mul_le_mul (FrozenTrial.centralCutoff_deriv_le _) hbase (norm_nonneg _)
    (mul_nonneg (by norm_num) FrozenTrial.transitionDerivativeBound_pos.le)).trans_eq (by ring)

def centralCutoffLipschitzBound : ℝ≥0 :=
  ⟨8 * FrozenTrial.transitionDerivativeBound,
    mul_nonneg (by norm_num) FrozenTrial.transitionDerivativeBound_pos.le⟩

theorem physicalCentralCutoff_lipschitz {p : ℝ} (hp : 1 ≤ p) :
    LipschitzWith centralCutoffLipschitzBound (physicalCentralCutoff (d := d) p) :=
  lipschitzWith_of_nnNorm_fderiv_le
    ((contDiff_physicalCentralCutoff p).differentiable (by norm_num))
    (fun y => physicalCentralCutoff_fderiv_le hp y)

theorem physicalCentralCutoff_sub_le {p : ℝ} (hp : 1 ≤ p) (x y : Point d) :
    |physicalCentralCutoff p x - physicalCentralCutoff p y| ≤
      centralCutoffLipschitzBound * ‖x - y‖ := by
  simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using
    (physicalCentralCutoff_lipschitz (d := d) hp).dist_le_mul x y

end HighDimensionalNeumannPolya
