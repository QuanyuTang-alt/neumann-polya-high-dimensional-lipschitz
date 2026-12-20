module

public import HighDimensionalNeumannPolya.PhysicalTailCutoffs

/-!
Uniform high-endpoint commutator estimates for the literal
X^m k^(n+1) D^(-j) products, with actual smooth cutoffs.
The constants and dimension threshold do not depend on either endpoint.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def frozenFixedProductHighXSymbol (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (t l : ℝ) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (m n j : ℕ) (R : ℝ) :
    BoundedSymbol (Point d) :=
  supportedPolynomialBoundedSymbol
    (contDiff_physicalHighXCutoff t R (contDiff_physicalFixedProduct ε ha ht hl r hr m n j))
    ((physicalFixedProduct_supported ε ha t l r m n j).highXCutoff R)

def frozenFixedProductHighGSymbol (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (t l : ℝ) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (m n j : ℕ) (G : ℝ) :
    BoundedSymbol (Point d) :=
  supportedPolynomialBoundedSymbol
    (contDiff_physicalHighGCutoff G (contDiff_physicalFixedProduct ε ha ht hl r hr m n j))
    ((physicalFixedProduct_supported ε ha t l r m n j).highGCutoff G)

theorem frozenFixedProductHighXSymbol_symbol (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (t l : ℝ) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (m n j : ℕ)
    (R : ℝ) (ξ : Point d) :
    (frozenFixedProductHighXSymbol ε a ha t l ht hl r hr m n j R).symbol ξ =
      (frozenXSymbol ε ((d : ℝ) / 2) t ξ ^ m *
        frozenRootSymbol ε a t ξ ^ (n + 1) *
          frozenInverseSymbol ε ((d : ℝ) / 2) t l r ξ ^ j *
            Real.smoothTransition (frozenXSymbol ε ((d : ℝ) / 2) t ξ - R / 2) : ℝ) := by
  change (physicalHighXCutoff ε t R (physicalFixedProduct ε a t l r m n j)
    (physicalMomentum ξ) : ℂ) = _
  rw [physicalHighXCutoff, physicalFixedProduct, physicalHighMark,
    physicalXSymbol_physicalMomentum, physicalRootSymbol_physicalMomentum,
    physicalInverseSymbol_physicalMomentum]

theorem frozenFixedProductHighGSymbol_symbol (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (t l : ℝ) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (m n j : ℕ)
    (G : ℝ) (ξ : Point d) :
    (frozenFixedProductHighGSymbol ε a ha t l ht hl r hr m n j G).symbol ξ =
      (frozenXSymbol ε ((d : ℝ) / 2) t ξ ^ m *
        frozenRootSymbol ε a t ξ ^ (n + 1) *
          frozenInverseSymbol ε ((d : ℝ) / 2) t l r ξ ^ j *
            Real.smoothTransition (regularization ε ξ - G / 2) : ℝ) := by
  change (physicalHighGCutoff ε G (physicalFixedProduct ε a t l r m n j)
    (physicalMomentum ξ) : ℂ) = _
  rw [physicalHighGCutoff, physicalFixedProduct, physicalHighMark,
    physicalXSymbol_physicalMomentum, physicalRootSymbol_physicalMomentum,
    physicalInverseSymbol_physicalMomentum, physicalRegularization_physicalMomentum]

def fixedProductTailHeatConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (m n j : ℕ) (K : ℝ) : ℝ :=
  (6 + 4 / tailHeatDeficit 1) * supportedPolynomialMassBound ε (m + (n + 1) + 1)
    (2 * fixedProductEnvelopeConstant ε a ha δ T m n j * K) T

theorem fixedProductTailHeatConstant_nonneg (ε : ℝ≥0) {a : ℝ} (ha : 0 < a)
    (δ T : ℝ) (m n j : ℕ) (K : ℝ) :
    0 ≤ fixedProductTailHeatConstant ε a ha δ T m n j K :=
  mul_nonneg (add_nonneg (by norm_num)
    (div_nonneg (by norm_num) (tailHeatDeficit_pos (by norm_num : (0 : ℝ) < 1)).le))
    (supportedPolynomialMassBound_nonneg ε _ _ _)

theorem uniform_frozenFixedProductTailCommutators (ε : ℝ≥0) {a δ T : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (_hδT : δ ≤ T) (m n j : ℕ) :
    ∃ Cₓ Cg : ℝ, 0 ≤ Cₓ ∧ 0 ≤ Cg ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
      0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
        ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 → ∀ r : Point d,
          ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
          (∀ R : ℝ, hilbertSchmidtSq (positionCommutator Ω
            (frozenFixedProductHighXSymbol ε a ha t l (hδ.trans_le hδt) hl r hr m n j R)) ≤
              ENNReal.ofReal (Real.exp (-fullWeightExponent ε * R / 4) * Cₓ *
                domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
                  normalizedHeatLoss Ω hfinite (1 / 4))) ∧
          (∀ G : ℝ, 0 ≤ G → hilbertSchmidtSq (positionCommutator Ω
            (frozenFixedProductHighGSymbol ε a ha t l (hδ.trans_le hδt) hl r hr m n j G)) ≤
              ENNReal.ofReal (Real.exp (-fullWeightExponent ε * G ^ 2 / 8) * Cg *
                domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
                  normalizedHeatLoss Ω hfinite (1 / 4))) := by
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * (T + 40 * ε + 1600 * (ε : ℝ) ^ 2))
  refine ⟨fixedProductTailHeatConstant ε a ha δ T m n j (highXMarkConstant ε T),
    fixedProductTailHeatConstant ε a ha δ T m n j (highGMarkConstant ε),
    fixedProductTailHeatConstant_nonneg ε ha δ T m n j _,
    fixedProductTailHeatConstant_nonneg ε ha δ T m n j _, max D 4, ?_⟩
  intro d hd Ω hfinite hpos t hδt htT l hl hl2 r hr
  have hd4 : 4 ≤ d := (le_max_right D 4).trans hd
  have hDd : (D : ℝ) ≤ d := by exact_mod_cast (le_max_left D 4).trans hd
  have ht : 0 ≤ t := hδ.le.trans hδt
  have hT : 0 ≤ T := ht.trans htT
  have hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht]
    linarith only [hD, hDd, htT]
  have hf := contDiff_physicalFixedProduct ε ha (hδ.trans_le hδt) hl r hr m n j
  have hs := physicalFixedProduct_supported ε ha t l r m n j
  have hC := fixedProductEnvelopeConstant_nonneg ε ha hδ hT m n j
  have hc := physicalFixedProduct_control hd4 ε ha hδ hδt htT hl hl2 r hr m n j
  exact ⟨fun R => physicalHighXCutoffCommutator_heat_le Ω hfinite hpos hd4 hf hs hC hc ht htT hp R,
    fun G hG => physicalHighGCutoffCommutator_heat_le Ω hfinite hpos hd4 hf hs hC hc ht htT hp hG⟩

end HighDimensionalNeumannPolya
