module

public import HighDimensionalNeumannPolya.SupportedDampingError

/-!
Uniform actual-operator bounds for all fixed pairs of the literal
X^m k^(n+1) D^(-j) weights. The two constants and dimension threshold
depend only on the fixed profiles, time interval and exponents.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def frozenFixedProductSquareOperator (Ω : Opens (Point d)) (ε : ℝ≥0)
    (a : ℝ) (ha : 0 < a) (t l : ℝ) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (m₁ n₁ j₁ m₂ n₂ j₂ : ℕ) : FreeL2 d →L[ℂ] FreeL2 d :=
  supportedSquarePositionOperator Ω
    (contDiff_physicalFixedProduct ε ha ht hl r hr m₁ n₁ j₁)
    (contDiff_physicalFixedProduct ε ha ht hl r hr m₂ n₂ j₂)
    (physicalFixedProduct_supported ε ha t l r m₁ n₁ j₁)
    (physicalFixedProduct_supported ε ha t l r m₂ n₂ j₂)

def frozenFixedProductDampedOperator (Ω : Opens (Point d)) (ε : ℝ≥0)
    (a : ℝ) (ha : 0 < a) (t l : ℝ) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (m₁ n₁ j₁ m₂ n₂ j₂ : ℕ) (τ : ℝ≥0) (hτ : 0 < τ) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  supportedDampedOperator Ω hτ
    (contDiff_physicalFixedProduct ε ha ht hl r hr m₁ n₁ j₁)
    (contDiff_physicalFixedProduct ε ha ht hl r hr m₂ n₂ j₂)
    (physicalFixedProduct_supported ε ha t l r m₁ n₁ j₁)
    (physicalFixedProduct_supported ε ha t l r m₂ n₂ j₂)

def fixedProductPositionConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ T : ℝ)
    (m₁ n₁ j₁ m₂ n₂ j₂ n : ℕ) : ℝ :=
  (fixedProductEnvelopeConstant ε a ha δ T m₁ n₁ j₁ *
    fixedProductEnvelopeConstant ε a ha δ T m₂ n₂ j₂) ^ 2 *
      frozenOverlapMassBound ε (2 * ((m₁ + (n₁ + 1)) + (m₂ + (n₂ + 1)))) T *
        displacementGaussianHeatConstant (fullWeightExponent ε / 32) n

theorem fixedProductPositionConstant_nonneg (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ T : ℝ)
    (m₁ n₁ j₁ m₂ n₂ j₂ n : ℕ) :
    0 ≤ fixedProductPositionConstant ε a ha δ T m₁ n₁ j₁ m₂ n₂ j₂ n := by
  unfold fixedProductPositionConstant
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (frozenOverlapMassBound_nonneg ε _ T))
    (displacementGaussianHeatConstant_pos _ n).le

theorem uniform_frozenFixedProductPositionSandwiches (ε : ℝ≥0) {a δ T : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδT : δ ≤ T)
    (m₁ n₁ j₁ m₂ n₂ j₂ : ℕ) :
    ∃ C₂ C₄ : ℝ, 0 ≤ C₂ ∧ 0 ≤ C₄ ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
      0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
        ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 → ∀ r : Point d,
          ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
          ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
          let Q := frozenFixedProductSquareOperator Ω ε a ha t l (hδ.trans_le hδt) hl r hr
            m₁ n₁ j₁ m₂ n₂ j₂
          let S := frozenFixedProductDampedOperator Ω ε a ha t l (hδ.trans_le hδt) hl r hr
            m₁ n₁ j₁ m₂ n₂ j₂ τ hτ
          let B := domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
            normalizedHeatLoss Ω hfinite (1 / 4)
          hilbertSchmidtSq Q ≤ ENNReal.ofReal (C₂ * B) ∧
            hilbertSchmidtSq S ≤ ENNReal.ofReal (C₂ * B) ∧
              hilbertSchmidtSq (Q - S) ≤ ENNReal.ofReal ((τ : ℝ) ^ 2 / 4 * (C₄ * B)) := by
  obtain ⟨D₀, hD₀⟩ := exists_nat_ge (4 * (T + 40 * ε + 2400 * (ε : ℝ) ^ 2))
  refine ⟨fixedProductPositionConstant ε a ha δ T m₁ n₁ j₁ m₂ n₂ j₂ 2,
    fixedProductPositionConstant ε a ha δ T m₁ n₁ j₁ m₂ n₂ j₂ 4,
    fixedProductPositionConstant_nonneg ε a ha δ T m₁ n₁ j₁ m₂ n₂ j₂ 2,
    fixedProductPositionConstant_nonneg ε a ha δ T m₁ n₁ j₁ m₂ n₂ j₂ 4, max D₀ 4, ?_⟩
  intro d hd Ω hfinite hpos t hδt htT l hl hl2 r hr τ hτ
  dsimp only
  have hd4 : 4 ≤ d := (le_max_right D₀ 4).trans hd
  have hDd : (D₀ : ℝ) ≤ d := by exact_mod_cast (le_max_left D₀ 4).trans hd
  have ht : 0 < t := hδ.trans_le hδt
  have hT : 0 ≤ T := hδ.le.trans hδT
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
  constructor
  · simpa only [frozenFixedProductSquareOperator, fixedProductPositionConstant, mul_assoc] using
      supportedSquarePositionOperator_heat_le Ω hfinite hpos hd4 hf hg hsf hsg
        hC hD hfc hgc ht.le htT hp e he
  constructor
  · simpa only [frozenFixedProductDampedOperator, fixedProductPositionConstant, mul_assoc] using
      supportedDampedOperator_heat_le Ω hfinite hpos hd4 hτ hf hg hsf hsg
        hC hD hfc hgc ht.le htT hp e he
  · simpa only [frozenFixedProductSquareOperator, frozenFixedProductDampedOperator,
      fixedProductPositionConstant, mul_assoc] using
      supportedDampingError_heat_le Ω hfinite hpos hd4 hτ hf hg hsf hsg
        hC hD hfc hgc ht.le htT hp e he

end HighDimensionalNeumannPolya
