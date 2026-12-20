module

public import HighDimensionalNeumannPolya.LowXDampedProfiles
public import HighDimensionalNeumannPolya.WeightedSinglePositionProfileTrace

/-!
The single-position cyclic trace for the literal retained endpoints,
with an arbitrary bounded exterior multiplier. The coefficient does
not depend on the retained cutoff or damping time.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def fixedLowXDampedSingleTraceConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (z w : FixedProductPowers) : ℝ :=
  (2 * fixedProductEnvelopeConstant ε a ha δ T z.m z.n z.j * highXMarkConstant ε T) *
    (2 * fixedProductEnvelopeConstant ε a ha δ T w.m w.n w.j * highXMarkConstant ε T) *
      frozenOverlapMassBound ε ((z.m + (z.n + 1) + 1) + (w.m + (w.n + 1) + 1)) T *
        displacementGaussianHeatConstant (fullWeightExponent ε / 32) 1

theorem fixedLowXDampedSingleTraceConstant_nonneg (ε : ℝ≥0) {a δ T : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (z w : FixedProductPowers) :
    0 ≤ fixedLowXDampedSingleTraceConstant ε a ha δ T z w := by
  unfold fixedLowXDampedSingleTraceConstant
  exact mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num)
      (fixedProductEnvelopeConstant_nonneg ε ha hδ hT z.m z.n z.j))
        (highXMarkConstant_nonneg ε hT))
    (mul_nonneg (mul_nonneg (by norm_num)
      (fixedProductEnvelopeConstant_nonneg ε ha hδ hT w.m w.n w.j))
        (highXMarkConstant_nonneg ε hT)))
      (frozenOverlapMassBound_nonneg ε _ T))
        (displacementGaussianHeatConstant_pos _ 1).le

variable {d : ℕ}

theorem fixedProductLowXDamped_weighted_single_trace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (z w : FixedProductPowers) (τ : ℝ≥0) (hτ : 0 < τ) (m : BoundedSymbol (Point d)) :
    IsTraceClass (positionProjection Ω * m.operator volume *
      fixedProductLowXDampedOperator Ω ε a ha δ t l R hδ hδt hl hR r hr z w τ hτ) ∧
      ‖operatorTrace (positionProjection Ω * m.operator volume *
        fixedProductLowXDampedOperator Ω ε a ha δ t l R hδ hδt hl hR r hr z w τ hτ)‖ ≤
          (m.bound : ℝ) * fixedLowXDampedSingleTraceConstant ε a ha δ T z w *
            relativeHeatMass Ω hfinite := by
  have ht : 0 < t := hδ.trans_le hδt
  have hT : 0 ≤ T := ht.le.trans htT
  have hf (v : FixedProductPowers) :=
    contDiff_physicalFixedProduct ε ha ht hl r hr v.m v.n v.j
  have hs (v : FixedProductPowers) :=
    physicalFixedProduct_supported ε ha t l r v.m v.n v.j
  have hC (v : FixedProductPowers) :=
    fixedProductEnvelopeConstant_nonneg ε ha hδ hT v.m v.n v.j
  have hc (v : FixedProductPowers) :=
    (physicalFixedProduct_control hd ε ha hδ hδt htT hl hl2 r hr v.m v.n v.j).lowXCutoff
      (hf v) (hC v) hT htT R
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  have h := supportedProfile_weighted_projection_trace_heat_le Ω hfinite hpos hd m hτ
    (contDiff_physicalLowXCutoff t R (hf z)) (contDiff_physicalLowXCutoff t R (hf w))
    ((hs z).lowXCutoff R) ((hs w).lowXCutoff R)
    (mul_nonneg (mul_nonneg (by norm_num) (hC z)) (highXMarkConstant_nonneg ε hT))
    (mul_nonneg (mul_nonneg (by norm_num) (hC w)) (highXMarkConstant_nonneg ε hT))
    (hc z) (hc w) ht.le htT hp e he .damped
  rw [fixedProductLowXDamped_eq_supported Ω ε ha hδ hδt hl hR r hr z w τ hτ]
  refine ⟨h.1, h.2.trans_eq ?_⟩
  dsimp only [fixedLowXDampedSingleTraceConstant, PositionKernelKind.amplitude,
    PositionKernelKind.degree]
  ring

end HighDimensionalNeumannPolya
