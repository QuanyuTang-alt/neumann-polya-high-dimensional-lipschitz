module

public import HighDimensionalNeumannPolya.RadialTranslationLocalization
public import HighDimensionalNeumannPolya.RadialShiftDifferentiation

/-!
Smooth compact functions of momentum, including actual coordinate
weights. Compact support bounds both the function and its directional
derivative in the same momentum ball.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction ContDiff InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

structure CompactMomentumWeight (d : ℕ) where
  function : Point d → ℂ
  smooth : ContDiff ℝ ∞ function
  compact : HasCompactSupport function

namespace CompactMomentumWeight

variable {d : ℕ}

def bounded (u : CompactMomentumWeight d) : Point d →ᵇ ℂ :=
  compactSmoothBounded u.function u.smooth.continuous u.compact

def symbol (u : CompactMomentumWeight d) : BoundedSymbol (Point d) :=
  continuousBoundedSymbol u.bounded

def directionalSymbol (u : CompactMomentumWeight d) (e : Point d) :
    BoundedSymbol (Point d) :=
  continuousBoundedSymbol (compactSmoothDirectional u.function u.smooth u.compact e)

def directional (u : CompactMomentumWeight d) (e : Point d) : CompactMomentumWeight d where
  function ξ := fderiv ℝ u.function ξ e
  smooth := (u.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  compact := u.compact.fderiv_apply ℝ e

theorem directional_operator (u : CompactMomentumWeight d) (e : Point d) :
    (u.directional e).symbol.operator volume = (u.directionalSymbol e).operator volume := by
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  rfl

def radius (u : CompactMomentumWeight d) : ℝ≥0 :=
  ⟨u.compact.exists_pos_le_norm.choose, u.compact.exists_pos_le_norm.choose_spec.1.le⟩

theorem symbol_zero_outside (u : CompactMomentumWeight d) (ξ : Point d)
    (hξ : (u.radius : ℝ) < ‖ξ‖) : u.symbol.symbol ξ = 0 :=
  u.compact.exists_pos_le_norm.choose_spec.2 ξ hξ.le

theorem directionalSymbol_zero_outside (u : CompactMomentumWeight d)
    (e ξ : Point d) (hξ : (u.radius : ℝ) < ‖ξ‖) : (u.directionalSymbol e).symbol ξ = 0 := by
  have hs : tsupport u.function ⊆ Metric.closedBall (0 : Point d) (u.radius : ℝ) := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro y hy
    by_contra hout
    exact hy (u.symbol_zero_outside y
      (by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hout))
  have hn : ξ ∉ tsupport u.function := by
    intro hx
    exact (not_le_of_gt hξ)
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using hs hx)
  change fderiv ℝ u.function ξ e = 0
  rw [fderiv_of_notMem_tsupport ℝ hn, zero_apply]

theorem translated_symbol_zero_outside (u : CompactMomentumWeight d)
    (e : Point d) {T s : ℝ} (hs : |s| ≤ T) (ξ : Point d)
    (hξ : (u.radius : ℝ) + T * ‖e‖ < ‖ξ‖) :
    (translatedBoundedSymbol (s • e) u.symbol).symbol ξ = 0 := by
  apply u.symbol_zero_outside
  have hn : ‖ξ‖ ≤ ‖ξ + s • e‖ + |s| * ‖e‖ := by
    simpa only [add_sub_cancel_right, norm_smul, Real.norm_eq_abs] using
      norm_sub_le (ξ + s • e) (s • e)
  have hm := mul_le_mul_of_nonneg_right hs (norm_nonneg e)
  linarith only [hn, hm, hξ]

theorem translated_directional_zero_outside (u : CompactMomentumWeight d)
    (e : Point d) {T s : ℝ} (hs : |s| ≤ T) (ξ : Point d)
    (hξ : (u.radius : ℝ) + T * ‖e‖ < ‖ξ‖) :
    (translatedBoundedSymbol (s • e) (u.directionalSymbol e)).symbol ξ = 0 := by
  apply u.directionalSymbol_zero_outside
  have hn : ‖ξ‖ ≤ ‖ξ + s • e‖ + |s| * ‖e‖ := by
    simpa only [add_sub_cancel_right, norm_smul, Real.norm_eq_abs] using
      norm_sub_le (ξ + s • e) (s • e)
  have hm := mul_le_mul_of_nonneg_right hs (norm_nonneg e)
  linarith only [hn, hm, hξ]

theorem hasDerivAt_translatedSymbol (u : CompactMomentumWeight d) (t : ℝ) (e : Point d) :
    HasDerivAt (fun s => (translatedBoundedSymbol (s • e) u.symbol).operator volume)
      ((translatedBoundedSymbol (t • e) (u.directionalSymbol e)).operator volume) t := by
  have h := hasDerivAt_translatedContinuousMultiplier volume u.function u.smooth u.compact e t
  have he (s : ℝ) : continuousMultiplier volume (translateContinuous u.bounded e s) =
      (translatedBoundedSymbol (s • e) u.symbol).operator volume := by
    apply BoundedSymbol.operator_eq_of_symbol_eq
    intro ξ
    rfl
  have hd : continuousMultiplier volume
      (translateContinuous (compactSmoothDirectional u.function u.smooth u.compact e) e t) =
      (translatedBoundedSymbol (t • e) (u.directionalSymbol e)).operator volume := by
    apply BoundedSymbol.operator_eq_of_symbol_eq
    intro ξ
    rfl
  change HasDerivAt (fun s => continuousMultiplier volume (translateContinuous u.bounded e s))
    (continuousMultiplier volume
      (translateContinuous (compactSmoothDirectional u.function u.smooth u.compact e) e t)) t at h
  simpa only [he, hd] using h

def ofRadial (u : CompactRadialProfile) (v : ℝ) : CompactMomentumWeight d where
  function := u.momentumFunction v
  smooth := u.momentumFunction_smooth v
  compact := u.momentumFunction_compact v

theorem ofRadial_operator (u : CompactRadialProfile) (v : ℝ) :
    ((ofRadial (d := d) u v).symbol).operator volume = (u.symbol v).operator volume := by
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  rfl

def coordinate (u : CompactMomentumWeight d) (j : Fin d) : CompactMomentumWeight d where
  function ξ := (physicalMomentum ξ j : ℂ) * u.function ξ
  smooth := by
    have hc : ContDiff ℝ ∞ (fun ξ : Point d => physicalMomentum ξ j) := by
      change ContDiff ℝ ∞ (fun ξ : Point d =>
        (2 * Real.pi) * EuclideanSpace.proj (𝕜 := ℝ) j ξ)
      exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j : Point d →L[ℝ] ℝ).contDiff
    exact (Complex.ofRealCLM.contDiff.comp hc).mul u.smooth
  compact := u.compact.mul_left

@[simp] theorem coordinate_symbol (u : CompactMomentumWeight d) (j : Fin d) (ξ : Point d) :
    (u.coordinate j).symbol.symbol ξ = (physicalMomentum ξ j : ℂ) * u.symbol.symbol ξ := rfl

theorem coordinate_directional (u : CompactMomentumWeight d)
    (j : Fin d) (ξ e : Point d) :
    ((u.coordinate j).directionalSymbol e).symbol ξ =
      (physicalMomentum e j : ℂ) * u.symbol.symbol ξ +
        (physicalMomentum ξ j : ℂ) * (u.directionalSymbol e).symbol ξ := by
  let c : Point d →L[ℝ] ℝ :=
    (2 * Real.pi) • EuclideanSpace.proj j
  have hc : HasFDerivAt (fun y : Point d => (physicalMomentum y j : ℂ))
      (Complex.ofRealCLM.comp c) ξ := by
    simpa only [c, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      EuclideanSpace.coe_proj, Function.comp_def, Complex.ofRealCLM_apply] using!
        Complex.ofRealCLM.hasFDerivAt.comp ξ c.hasFDerivAt
  have h := hc.mul (u.smooth.differentiable (by simp) ξ).hasFDerivAt
  change HasFDerivAt (fun y => (physicalMomentum y j : ℂ) * u.function y) _ ξ at h
  change fderiv ℝ (fun y => (physicalMomentum y j : ℂ) * u.function y) ξ e = _
  rw [h.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, c,
    EuclideanSpace.coe_proj, smul_eq_mul]
  change (physicalMomentum ξ j : ℂ) * fderiv ℝ u.function ξ e +
    u.function ξ * (↑(2 * Real.pi * e j) : ℂ) =
      (↑(2 * Real.pi * e j) : ℂ) * u.function ξ +
        (physicalMomentum ξ j : ℂ) * fderiv ℝ u.function ξ e
  ring

theorem coordinate_directional_operator (u : CompactMomentumWeight d)
    (j : Fin d) (e : Point d) :
    ((u.coordinate j).directionalSymbol e).operator volume =
      (physicalMomentum e j : ℂ) • u.symbol.operator volume +
        ((u.directional e).coordinate j).symbol.operator volume := by
  rw [← boundedSymbolRealScale_operator, ← boundedSymbolAdd_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  exact u.coordinate_directional j ξ e

end CompactMomentumWeight

end HighDimensionalNeumannPolya
