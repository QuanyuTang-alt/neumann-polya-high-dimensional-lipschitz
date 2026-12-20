module

public import HighDimensionalNeumannPolya.MarkedPositionProfileTrace
public import HighDimensionalNeumannPolya.FixedProductSingleTrace

/-!
Uniform single Q and Q-S traces for literal fixed supported weights.
The two constants and dimension threshold precede every domain and
every positive damping time.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def fixedProductProfileTraceConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ T : ℝ)
    (m₁ n₁ j₁ m₂ n₂ j₂ p : ℕ) : ℝ :=
  fixedProductEnvelopeConstant ε a ha δ T m₁ n₁ j₁ *
    fixedProductEnvelopeConstant ε a ha δ T m₂ n₂ j₂ *
      frozenOverlapMassBound ε ((m₁ + (n₁ + 1)) + (m₂ + (n₂ + 1))) T *
        displacementGaussianHeatConstant (fullWeightExponent ε / 32) p

theorem fixedProductProfileTraceConstant_nonneg (ε : ℝ≥0) {a δ T : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T)
    (m₁ n₁ j₁ m₂ n₂ j₂ p : ℕ) :
    0 ≤ fixedProductProfileTraceConstant ε a ha δ T m₁ n₁ j₁ m₂ n₂ j₂ p := by
  unfold fixedProductProfileTraceConstant
  exact mul_nonneg (mul_nonneg (mul_nonneg
    (fixedProductEnvelopeConstant_nonneg ε ha hδ hT m₁ n₁ j₁)
    (fixedProductEnvelopeConstant_nonneg ε ha hδ hT m₂ n₂ j₂))
      (frozenOverlapMassBound_nonneg ε _ T))
        (displacementGaussianHeatConstant_pos _ p).le

theorem uniform_frozenFixedProductSingleProfileTrace (ε : ℝ≥0) {a δ T : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδT : δ ≤ T)
    (m₁ n₁ j₁ m₂ n₂ j₂ : ℕ) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
      0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
        ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 → ∀ r : Point d,
          ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
          ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
          let Q := frozenFixedProductSquareOperator Ω ε a ha t l (hδ.trans_le hδt) hl r hr
            m₁ n₁ j₁ m₂ n₂ j₂
          let S := frozenFixedProductDampedOperator Ω ε a ha t l (hδ.trans_le hδt) hl r hr
            m₁ n₁ j₁ m₂ n₂ j₂ τ hτ
          IsTraceClass (positionProjection Ω * Q) ∧
            IsTraceClass (positionProjection Ω * S) ∧
              IsTraceClass (positionProjection Ω * (Q - S)) ∧
                ‖operatorTrace (positionProjection Ω * Q)‖ ≤ C₁ * relativeHeatMass Ω hfinite ∧
                  ‖operatorTrace (positionProjection Ω * S)‖ ≤ C₁ * relativeHeatMass Ω hfinite ∧
                    ‖operatorTrace (positionProjection Ω * (Q - S))‖ ≤
                      (τ : ℝ) / 2 * C₂ * relativeHeatMass Ω hfinite := by
  obtain ⟨D₀, hD₀⟩ := exists_nat_ge (4 * (T + 40 * ε + 2400 * (ε : ℝ) ^ 2))
  have hT : 0 ≤ T := hδ.le.trans hδT
  refine ⟨fixedProductProfileTraceConstant ε a ha δ T m₁ n₁ j₁ m₂ n₂ j₂ 1,
    fixedProductProfileTraceConstant ε a ha δ T m₁ n₁ j₁ m₂ n₂ j₂ 2,
    fixedProductProfileTraceConstant_nonneg ε ha hδ hT m₁ n₁ j₁ m₂ n₂ j₂ 1,
    fixedProductProfileTraceConstant_nonneg ε ha hδ hT m₁ n₁ j₁ m₂ n₂ j₂ 2,
    max D₀ 4, ?_⟩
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
  have hQ := supportedProfile_projection_trace_heat_le Ω hfinite hpos hd4 hτ hf hg hsf hsg
    hC hD hfc hgc ht.le htT hp e he .square
  have hS := supportedProfile_projection_trace_heat_le Ω hfinite hpos hd4 hτ hf hg hsf hsg
    hC hD hfc hgc ht.le htT hp e he .damped
  have hQS := supportedProfile_projection_trace_heat_le Ω hfinite hpos hd4 hτ hf hg hsf hsg
    hC hD hfc hgc ht.le htT hp e he .error
  refine ⟨hQ.1, hS.1, hQS.1, ?_, ?_, ?_⟩
  · simpa only [supportedProfileOperator, PositionKernelKind.amplitude, PositionKernelKind.degree,
      fixedProductProfileTraceConstant, frozenFixedProductSquareOperator, mul_one] using hQ.2
  · simpa only [supportedProfileOperator, PositionKernelKind.amplitude, PositionKernelKind.degree,
      fixedProductProfileTraceConstant, frozenFixedProductDampedOperator, mul_one] using hS.2
  · convert hQS.2 using 1 <;>
      first | rfl | (dsimp only [fixedProductProfileTraceConstant,
        PositionKernelKind.amplitude, PositionKernelKind.degree]; ring)

end HighDimensionalNeumannPolya
