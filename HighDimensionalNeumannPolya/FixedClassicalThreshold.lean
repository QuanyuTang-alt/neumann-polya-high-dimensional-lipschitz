module

public import HighDimensionalNeumannPolya.FrozenRadialBound
public import HighDimensionalNeumannPolya.SourceNormalizedClassical
public import HighDimensionalNeumannPolya.LocalizedTraceDistribution
public import HighDimensionalNeumannPolya.StrictTraceIndex

/-! Exact free threshold and localization on one fixed frame. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open ComplexNeumann FrozenTrial
open NeumannProduct (Point)

variable {d : ℕ} (ε : ℝ≥0) {a t l : ℝ}

theorem fixedClassical_continuous (a : ℝ) (ht : 0 < t) (hl : 0 ≤ l)
    (r : Point d) (hr : ∀ i, |r i| ≤ ε * decayWeight i.val) :
    Continuous (fixedClassicalValue ε a t l r) := by
  have hx := frozenXSymbol_continuous (d := d) ε ((d : ℝ)/2) t
  have hk := (cutoffRoot_continuous a).comp hx
  exact (((continuous_const.mul hx).mul (hk.pow 2)).sub ((hk.pow 2).pow 2)).mul
    ((frozenInverseSymbol_continuous ε _ _ _ ht hl r hr).pow 2)

theorem fixedClassical_support (ha : 0 < a) (t l : ℝ) (r : Point d) :
    HasCompactSupport (fixedClassicalValue ε a t l r) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Point d)
    (frozenFrequencyRadius ε ((d : ℝ)/2) t)) ?_
  intro ξ hξ
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! h
  have hx := frozenXSymbol_neg_outside ε ((d : ℝ)/2) t ξ h
  exact hξ (by simp [fixedClassicalValue, cutoffM, cutoffH,
    cutoffRoot_zero ha (hx.le.trans (by positivity))])

theorem fixedClassical_eq_source (a t : ℝ) (hl : 0 ≤ l) (r : Point d) :
    fixedClassicalValue ε a t l r =
      sourceNormalizedClassicalSymbol ε ((d : ℝ)/2) t a l r := by
  ext ξ
  rw [fixedClassicalValue, sourceNormalizedClassicalSymbol, frozenInverseSymbol, physicalCentralCutoff, inv_pow,
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg hl (centralCutoff_nonneg _))),
    div_eq_mul_inv (cutoffM _ _) _]

theorem fixedClassical_freeCount (hd : 0 < d) (V : ℝ) (hp : 8 ≤ (d : ℝ)/2)
    (hpε : 256 * (ε : ℝ) ^ 2 ≤ (d : ℝ)/2)
    (ha : 0 < a) (hat : a ≤ t) (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (r : Point d) (hr : ∀ i, |r i| ≤ ε * decayWeight i.val) :
    V * volume.real {ξ | 1 < fixedClassicalValue ε a t l r ξ} = weyl d V ((d : ℝ)/2) := by
  rw [fixedClassical_eq_source ε a t hl]
  exact sourceNormalizedClassical_volume_eq_weyl hd ε r V hp hpε ha hat hl hl2 hr

theorem localized_strict_free_count {A : FreeL2 d →L[ℂ] FreeL2 d}
    (e : TraceEigenbasis A) (hc : IsTraceClass A) {δ V s : ℝ} (hδ : 0 < δ)
    (hV : 0 ≤ V) {b : Point d → ℝ} (hb : HasCompactSupport b) (hm : Measurable b)
    (hs : 0 ≤ s) :
    (localizedTraceDistribution e hc hδ V hb).classical.real (Ioi s) =
      V * volume.real {ξ | s < b ξ} := by
  rw [← setIntegral_one_eq_measureReal, ← integral_indicator measurableSet_Ioi,
    localizedTraceDistribution_free e hc hδ hV hb hm
      (measurable_const.indicator measurableSet_Ioi) (by simp [hs.not_gt]),
    ← setIntegral_one_eq_measureReal, ← integral_indicator (measurableSet_lt measurable_const hm)]
  rfl

theorem localized_strict_count {A : FreeL2 d →L[ℂ] FreeL2 d}
    (e : TraceEigenbasis A) (hc : IsTraceClass A) (hA : IsSelfAdjoint A)
    {δ V s : ℝ} (hδ : 0 < δ) (hV : 0 ≤ V)
    {b : Point d → ℝ} (hb : HasCompactSupport b) (hm : Measurable b)
    (hs : δ ≤ s) :
    ∃ n : ℕ, operatorPositiveIndex (A - (s : ℂ) • 1) = (n : ℕ∞) ∧
      (localizedTraceDistribution e hc hδ V hb).count s =
        n - V * volume.real {ξ | s < b ξ} := by
  obtain ⟨n, hn, h⟩ := e.strict_highMeasure hc hA hδ hs
  refine ⟨n, hn, ?_⟩
  rw [TraceDistribution.count, localized_strict_free_count e hc hδ hV hb hm (hδ.le.trans hs)]
  exact congrArg (· - V * volume.real {ξ | s < b ξ}) h

end HighDimensionalNeumannPolya
