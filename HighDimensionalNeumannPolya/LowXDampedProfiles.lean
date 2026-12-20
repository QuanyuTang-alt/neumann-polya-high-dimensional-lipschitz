module

public import HighDimensionalNeumannPolya.FixedProductLowXWords
public import HighDimensionalNeumannPolya.FixedProductProfileTrace

/-!
Actual damped position sandwiches with a retained cutoff at each
endpoint. Their Hilbert--Schmidt constants are independent of the
retained cutoff and damping parameters. Their whole-space trace is zero.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def fixedProductLowXDampedOperator (Ω : Opens (Point d)) (ε : ℝ≥0)
    (a : ℝ) (ha : 0 < a) (δ t l R : ℝ)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (z w : FixedProductPowers) (τ : ℝ≥0) (hτ : 0 < τ) : FreeL2 d →L[ℂ] FreeL2 d :=
  (fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr z).operator volume *
    dampedPositionOperator Ω τ hτ *
      (fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr w).operator volume

def fixedLowXDampedPositionConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (z w : FixedProductPowers) : ℝ :=
  ((2 * fixedProductEnvelopeConstant ε a ha δ T z.m z.n z.j * highXMarkConstant ε T) *
    (2 * fixedProductEnvelopeConstant ε a ha δ T w.m w.n w.j * highXMarkConstant ε T)) ^ 2 *
      frozenOverlapMassBound ε (2 * ((z.m + (z.n + 1) + 1) + (w.m + (w.n + 1) + 1))) T *
        displacementGaussianHeatConstant (fullWeightExponent ε / 32) 2

theorem fixedLowXDampedPositionConstant_nonneg (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (z w : FixedProductPowers) :
    0 ≤ fixedLowXDampedPositionConstant ε a ha δ T z w :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (frozenOverlapMassBound_nonneg ε _ T))
    (displacementGaussianHeatConstant_pos _ 2).le

theorem fixedProductLowXDamped_eq_supported (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (z w : FixedProductPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    fixedProductLowXDampedOperator Ω ε a ha δ t l R hδ hδt hl hR r hr z w τ hτ =
      supportedDampedOperator Ω hτ
        (contDiff_physicalLowXCutoff t R
          (contDiff_physicalFixedProduct ε ha (hδ.trans_le hδt) hl r hr z.m z.n z.j))
        (contDiff_physicalLowXCutoff t R
          (contDiff_physicalFixedProduct ε ha (hδ.trans_le hδt) hl r hr w.m w.n w.j))
        ((physicalFixedProduct_supported ε ha t l r z.m z.n z.j).lowXCutoff R)
        ((physicalFixedProduct_supported ε ha t l r w.m w.n w.j).lowXCutoff R) := by
  have he (v : FixedProductPowers) :
      (fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr v).operator volume =
        (supportedPolynomialBoundedSymbol
          (contDiff_physicalLowXCutoff t R
            (contDiff_physicalFixedProduct ε ha (hδ.trans_le hδt) hl r hr v.m v.n v.j))
          ((physicalFixedProduct_supported ε ha t l r v.m v.n v.j).lowXCutoff R)).operator
            volume :=
    BoundedSymbol.operator_eq_of_symbol_eq _ _ _ (fun _ => rfl)
  rw [fixedProductLowXDampedOperator, he z, he w]
  rfl

theorem fixedProductLowXDamped_trace_zero (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (z w : FixedProductPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    IsTraceClass (fixedProductLowXDampedOperator Ω ε a ha δ t l R hδ hδt hl hR r hr z w τ hτ) ∧
      operatorTrace (fixedProductLowXDampedOperator Ω ε a ha δ t l R
        hδ hδt hl hR r hr z w τ hτ) = 0 := by
  rw [fixedProductLowXDamped_eq_supported Ω ε ha hδ hδt hl hR r hr z w τ hτ]
  exact supportedDampedOperator_trace_zero Ω hfinite hτ _ _ _ _

theorem fixedProductLowXDamped_hilbertSchmidt_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (z w : FixedProductPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    IsHilbertSchmidt (fixedProductLowXDampedOperator Ω ε a ha δ t l R
      hδ hδt hl hR r hr z w τ hτ) ∧
      hilbertSchmidtNorm (fixedProductLowXDampedOperator Ω ε a ha δ t l R
        hδ hδt hl hR r hr z w τ hτ) ≤
          Real.sqrt (fixedLowXDampedPositionConstant ε a ha δ T z w) *
            Real.sqrt (relativeHeatMass Ω hfinite) := by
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
  have hheat := supportedDampedOperator_heat_le Ω hfinite hpos hd hτ
    (contDiff_physicalLowXCutoff t R (hf z)) (contDiff_physicalLowXCutoff t R (hf w))
    ((hs z).lowXCutoff R) ((hs w).lowXCutoff R)
    (mul_nonneg (mul_nonneg (by norm_num) (hC z)) (highXMarkConstant_nonneg ε hT))
    (mul_nonneg (mul_nonneg (by norm_num) (hC w)) (highXMarkConstant_nonneg ε hT))
    (hc z) (hc w) ht.le htT hp e he
  have hbound : hilbertSchmidtSq (fixedProductLowXDampedOperator Ω ε a ha δ t l R
      hδ hδt hl hR r hr z w τ hτ) ≤
        ENNReal.ofReal (fixedLowXDampedPositionConstant ε a ha δ T z w *
          relativeHeatMass Ω hfinite) := by
    rw [fixedProductLowXDamped_eq_supported Ω ε ha hδ hδt hl hR r hr z w τ hτ]
    simpa only [fixedLowXDampedPositionConstant, relativeHeatMass, mul_assoc] using hheat
  refine ⟨hbound.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  have hD := fixedLowXDampedPositionConstant_nonneg ε a ha δ T z w
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd
  apply hilbertSchmidtNorm_le_scale_sqrt (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt hD]
  exact hilbertSchmidtNorm_sq_le_of_bound (mul_nonneg hD hB) hbound

end HighDimensionalNeumannPolya
