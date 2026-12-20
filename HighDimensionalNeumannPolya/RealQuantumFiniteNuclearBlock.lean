module

public import HighDimensionalNeumannPolya.LocalFiniteNuclearBlock
public import HighDimensionalNeumannPolya.RealQuantumComplementaryLog

/-!
Both original quantum families have an analytic finite nuclear block
on a fixed base range at each admissible regular real parameter.
The same actual projection carries the complementary logarithm;
all original analyticity and real self-adjointness premises are
discharged.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped Topology NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem ordinarySignedAnalyticFamily_localFiniteNuclearResolution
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
    HasLocalFiniteNuclearResolution
      (ordinarySignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt) l r j σ b) s Λ := by
  apply exists_localFiniteNuclearResolution
    (ordinarySignedAnalyticFamily_real_nuclear_analyticAt Ω hfinite ε ha hδ hδt hl
      hε hεδ r hr j hσ hs b) _ hΛ hreg
  exact Eventually.of_forall fun u =>
    ordinarySignedAnalyticFamily_real_selfAdjoint Ω hfinite ε ha
      (hδ.trans_le hδt) l r j σ u b hb

theorem centralSignedAnalyticFamily_localFiniteNuclearResolution
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) {a δ t s Λ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hs : 0 ≤ s)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hΛ : 0 < Λ)
    (hreg : (Λ : ℂ) ∉ spectrum ℂ (centralSignedAnalyticFamily Ω hfinite ε ha
      (hδ.trans_le hδt) r b (s : ℂ)).operator) :
    HasLocalFiniteNuclearResolution
      (centralSignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt) r b) s Λ := by
  apply exists_localFiniteNuclearResolution
    (centralSignedAnalyticFamily_real_nuclear_analyticAt Ω hfinite ε ha hδ hδt hs r hr b)
    _ hΛ hreg
  exact Eventually.of_forall fun u =>
    centralSignedAnalyticFamily_real_selfAdjoint Ω hfinite ε ha
      (hδ.trans_le hδt) r u b hb

end HighDimensionalNeumannPolya
