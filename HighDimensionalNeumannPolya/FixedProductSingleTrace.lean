module

public import HighDimensionalNeumannPolya.DampedPositionTrace

/-!
Uniform relative trace bounds for a single damped factor with literal
fixed supported weights. All constants and thresholds are constructed
from the fixed parameters, before quantifying over domains and damping.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def fixedProductSingleTraceConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ T : ℝ)
    (m₁ n₁ j₁ m₂ n₂ j₂ : ℕ) : ℝ :=
  fixedProductEnvelopeConstant ε a ha δ T m₁ n₁ j₁ *
    fixedProductEnvelopeConstant ε a ha δ T m₂ n₂ j₂ *
      frozenOverlapMassBound ε ((m₁ + (n₁ + 1)) + (m₂ + (n₂ + 1))) T *
        displacementGaussianHeatConstant (fullWeightExponent ε / 32) 1

theorem fixedProductSingleTraceConstant_nonneg (ε : ℝ≥0) {a δ T : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T)
    (m₁ n₁ j₁ m₂ n₂ j₂ : ℕ) :
    0 ≤ fixedProductSingleTraceConstant ε a ha δ T m₁ n₁ j₁ m₂ n₂ j₂ := by
  unfold fixedProductSingleTraceConstant
  exact mul_nonneg (mul_nonneg (mul_nonneg
    (fixedProductEnvelopeConstant_nonneg ε ha hδ hT m₁ n₁ j₁)
    (fixedProductEnvelopeConstant_nonneg ε ha hδ hT m₂ n₂ j₂))
      (frozenOverlapMassBound_nonneg ε _ T))
        (displacementGaussianHeatConstant_pos _ 1).le

theorem uniform_frozenFixedProductSingleTrace (ε : ℝ≥0) {a δ T : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδT : δ ≤ T)
    (m₁ n₁ j₁ m₂ n₂ j₂ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
      0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
        ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 → ∀ r : Point d,
          ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
          ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
          let S := frozenFixedProductDampedOperator Ω ε a ha t l (hδ.trans_le hδt) hl r hr
            m₁ n₁ j₁ m₂ n₂ j₂ τ hτ
          IsTraceClass S ∧ operatorTrace S = 0 ∧
            IsTraceClass (positionProjection Ω * S) ∧
              ‖operatorTrace (positionProjection Ω * S)‖ ≤ C * relativeHeatMass Ω hfinite := by
  obtain ⟨D₀, hD₀⟩ := exists_nat_ge (4 * (T + 40 * ε + 2400 * (ε : ℝ) ^ 2))
  have hT : 0 ≤ T := hδ.le.trans hδT
  refine ⟨fixedProductSingleTraceConstant ε a ha δ T m₁ n₁ j₁ m₂ n₂ j₂,
    fixedProductSingleTraceConstant_nonneg ε ha hδ hT m₁ n₁ j₁ m₂ n₂ j₂, max D₀ 4, ?_⟩
  intro d hd Ω hfinite hpos t hδt htT l hl hl2 r hr τ hτ
  dsimp only
  have hd4 : 4 ≤ d := (le_max_right D₀ 4).trans hd
  have hDd : (D₀ : ℝ) ≤ d := by exact_mod_cast (le_max_left D₀ 4).trans hd
  have ht : 0 < t := hδ.trans_le hδt
  have hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)]
    linarith only [hD₀, hDd, htT]
  have hf := contDiff_physicalFixedProduct ε ha ht hl r hr m₁ n₁ j₁
  have hg := contDiff_physicalFixedProduct ε ha ht hl r hr m₂ n₂ j₂
  have hsf := physicalFixedProduct_supported ε ha t l r m₁ n₁ j₁
  have hsg := physicalFixedProduct_supported ε ha t l r m₂ n₂ j₂
  have hC := fixedProductEnvelopeConstant_nonneg ε ha hδ hT m₁ n₁ j₁
  have hD := fixedProductEnvelopeConstant_nonneg ε ha hδ hT m₂ n₂ j₂
  have hfc := physicalFixedProduct_control hd4 ε ha hδ hδt htT hl hl2 r hr m₁ n₁ j₁
  have hgc := physicalFixedProduct_control hd4 ε ha hδ hδt htT hl hl2 r hr m₂ n₂ j₂
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  have hz := supportedDampedOperator_trace_zero Ω hfinite hτ hf hg hsf hsg
  have hpS := singleSupportedDamped_projection_trace Ω hfinite hpos hd4 hτ hf hg hsf hsg
    hC hD hfc hgc ht.le htT hp e he
  exact ⟨hz.1, hz.2, hpS.1, hpS.2.2⟩

end HighDimensionalNeumannPolya
