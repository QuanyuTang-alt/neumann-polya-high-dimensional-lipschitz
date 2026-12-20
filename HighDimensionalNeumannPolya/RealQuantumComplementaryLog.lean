module

public import HighDimensionalNeumannPolya.LocalComplementaryLog
public import HighDimensionalNeumannPolya.OriginalRealSelfAdjoint

/-!
For both literal quantum families, the actual local finite spectral
projection has a complementary logarithm converging in nuclear norm
across every admissible regular real parameter. All original analytic
and self-adjointness conditions are discharged here.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped Topology NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem ordinarySignedAnalyticFamily_localComplementaryLog
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a δ t l s σ Λ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hΛ : 0 < Λ)
    (hreg : (Λ : ℂ) ∉ spectrum ℂ (ordinarySignedAnalyticFamily Ω hfinite ε ha
      (hδ.trans_le hδt) l r j σ b (s : ℂ)).operator) :
    HasLocalFiniteProjectionComplementaryLog
      (ordinarySignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt) l r j σ b) s Λ := by
  apply exists_localFiniteProjection_complementaryLog
    (ordinarySignedAnalyticFamily_real_nuclear_analyticAt Ω hfinite ε ha hδ hδt hl
      hε hεδ r hr j hσ hs b) _ hΛ hreg
  exact Eventually.of_forall fun u =>
    ordinarySignedAnalyticFamily_real_selfAdjoint Ω hfinite ε ha
      (hδ.trans_le hδt) l r j σ u b hb

theorem centralSignedAnalyticFamily_localComplementaryLog
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a δ t s Λ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hs : 0 ≤ s)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hΛ : 0 < Λ)
    (hreg : (Λ : ℂ) ∉ spectrum ℂ (centralSignedAnalyticFamily Ω hfinite ε ha
      (hδ.trans_le hδt) r b (s : ℂ)).operator) :
    HasLocalFiniteProjectionComplementaryLog
      (centralSignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt) r b) s Λ := by
  apply exists_localFiniteProjection_complementaryLog
    (centralSignedAnalyticFamily_real_nuclear_analyticAt Ω hfinite ε ha hδ hδt hs r hr b)
    _ hΛ hreg
  exact Eventually.of_forall fun u =>
    centralSignedAnalyticFamily_real_selfAdjoint Ω hfinite ε ha
      (hδ.trans_le hδt) r u b hb

end HighDimensionalNeumannPolya
