module

public import HighDimensionalNeumannPolya.BoundedSymbolScaling
public import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
Translations of smooth compact functions are differentiable in the
supremum norm. The proof uses a uniform quadratic Taylor remainder;
pointwise differentiation alone is not used to differentiate operators.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Topology BoundedContinuousFunction ContDiff

namespace HighDimensionalNeumannPolya

section Multiplication

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]

def continuousBoundedSymbol (f : α →ᵇ ℂ) : BoundedSymbol α where
  symbol := f
  measurable := f.continuous.measurable
  bound := ‖f‖₊
  norm_le := f.norm_coe_le_norm

def continuousMultiplier (μ : Measure α) :
    (α →ᵇ ℂ) →L[ℂ] (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := by
  refine LinearMap.mkContinuous
    { toFun f := (continuousBoundedSymbol f).operator μ
      map_add' f g := ?_
      map_smul' z f := ?_ } 1 ?_
  · rw [← boundedSymbolAdd_operator]
    apply BoundedSymbol.operator_eq_of_symbol_eq
    intro x
    rfl
  · apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    filter_upwards [(continuousBoundedSymbol (z • f)).operator_coeFn μ u,
      (continuousBoundedSymbol f).operator_coeFn μ u,
      Lp.coeFn_smul z ((continuousBoundedSymbol f).operator μ u)] with x hz hf hs
    change (continuousBoundedSymbol (z • f)).operator μ u x =
      (z • (continuousBoundedSymbol f).operator μ u) x
    rw [hz, hs]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hf]
    change (z * f x) * u x = z * (f x * u x)
    exact mul_assoc _ _ _
  · intro f
    change ‖(continuousBoundedSymbol f).operator μ‖ ≤ 1 * ‖f‖
    simpa only [one_mul, continuousBoundedSymbol, coe_nnNorm] using
      (continuousBoundedSymbol f).norm_operator_le μ

@[simp] theorem continuousMultiplier_apply (μ : Measure α) (f : α →ᵇ ℂ) :
    continuousMultiplier μ f = (continuousBoundedSymbol f).operator μ := rfl

end Multiplication

section Translation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def compactSmoothBounded (f : E → ℂ) (hc : Continuous f) (hs : HasCompactSupport f) :
    E →ᵇ ℂ := ofCompactSupport f hc hs

def translateContinuous (f : E →ᵇ ℂ) (e : E) (t : ℝ) : E →ᵇ ℂ :=
  f.compContinuous ⟨fun x => x + t • e, by fun_prop⟩

@[simp] theorem translateContinuous_apply (f : E →ᵇ ℂ) (e x : E) (t : ℝ) :
    translateContinuous f e t x = f (x + t • e) := rfl

def compactSmoothDirectional (f : E → ℂ) (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) (e : E) : E →ᵇ ℂ :=
  compactSmoothBounded (fun x => fderiv ℝ f x e)
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hs.fderiv_apply ℝ e)

theorem compactSmooth_uniform_remainder (f : E → ℂ) (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x h : E,
      ‖f (x + h) - f x - fderiv ℝ f x h‖ ≤ C * ‖h‖ ^ 2 := by
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  obtain ⟨C, hC⟩ := hdf.continuous_fderiv (by simp)
    |>.bounded_above_of_compact_support ((hs.fderiv ℝ).fderiv ℝ)
  let L := max C 0
  have hL : 0 ≤ L := le_max_right _ _
  have hbound : ∀ y : E, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ L :=
    fun y => (hC y).trans (le_max_left _ _)
  have hLip : ∀ x y : E,
      ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ L * ‖y - x‖ := by
    intro x y
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hdf.differentiable (by simp) z) (fun z _ => hbound z)
      (mem_univ x) (mem_univ y)
  refine ⟨L, hL, ?_⟩
  intro x h
  let g : E → ℂ := fun y => f y - fderiv ℝ f x y
  have hg : ∀ y, HasFDerivAt g (fderiv ℝ f y - fderiv ℝ f x) y :=
    fun y => (hf.differentiable (by simp) y).hasFDerivAt.sub
      (fderiv ℝ f x).hasFDerivAt
  have hb : ∀ y ∈ Metric.closedBall x ‖h‖,
      ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ L * ‖h‖ := by
    intro y hy
    exact (hLip x y).trans
      (mul_le_mul_of_nonneg_left (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hy) hL)
  have hbnd := (convex_closedBall x ‖h‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (x := x) (y := x + h)
    (fun y _ => (hg y).hasFDerivWithinAt) hb
    (Metric.mem_closedBall_self (norm_nonneg h))
    (by simp only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, le_refl])
  have he : g (x + h) - g x = f (x + h) - f x - fderiv ℝ f x h := by
    dsimp only [g]
    rw [map_add]
    abel
  rw [he, add_sub_cancel_left] at hbnd
  simpa only [pow_two, mul_assoc] using hbnd

theorem hasDerivAt_translateCompactSmooth (f : E → ℂ) (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) (e : E) (t : ℝ) :
    HasDerivAt
      (fun s => translateContinuous (compactSmoothBounded f hf.continuous hs) e s)
      (translateContinuous (compactSmoothDirectional f hf hs e) e t) t := by
  obtain ⟨C, hC, hrem⟩ := compactSmooth_uniform_remainder f hf hs
  apply HasDerivAt.of_isLittleO
  have hO : (fun s : ℝ =>
      translateContinuous (compactSmoothBounded f hf.continuous hs) e s -
        translateContinuous (compactSmoothBounded f hf.continuous hs) e t -
          (s - t) • translateContinuous (compactSmoothDirectional f hf hs e) e t)
      =O[𝓝 t] (fun s => ‖s - t‖ ^ 2) := by
    apply Asymptotics.IsBigO.of_bound (C * ‖e‖ ^ 2)
    exact Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      apply (BoundedContinuousFunction.norm_le
        (by positivity : 0 ≤ C * ‖e‖ ^ 2 * ‖s - t‖ ^ 2)).mpr
      intro x
      change ‖f (x + s • e) - f (x + t • e) -
        (s - t) • fderiv ℝ f (x + t • e) e‖ ≤ _
      have he : x + t • e + (s - t) • e = x + s • e := by
        rw [sub_smul]
        abel
      have hr := hrem (x + t • e) ((s - t) • e)
      rw [he, map_smul, norm_smul, mul_pow] at hr
      exact hr.trans_eq (by ring)
  exact hO.trans_isLittleO (Asymptotics.isLittleO_pow_sub_sub t (by decide : 1 < 2))

end Translation

section TranslatedMultipliers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem hasDerivAt_translatedContinuousMultiplier (μ : Measure E) (f : E → ℂ)
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (e : E) (t : ℝ) :
    HasDerivAt
      (fun s => continuousMultiplier μ
        (translateContinuous (compactSmoothBounded f hf.continuous hs) e s))
      (continuousMultiplier μ (translateContinuous (compactSmoothDirectional f hf hs e) e t)) t :=
  ((continuousMultiplier μ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_translateCompactSmooth f hf hs e t)

end TranslatedMultipliers

end HighDimensionalNeumannPolya
