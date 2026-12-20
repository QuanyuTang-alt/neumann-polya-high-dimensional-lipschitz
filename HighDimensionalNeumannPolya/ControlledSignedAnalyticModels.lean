module

public import HighDimensionalNeumannPolya.ControlledSignedSourceModels
public import HighDimensionalNeumannPolya.OriginalSignedAnalyticFamily

/-!
Both controlled source numerators are the actual original analytic
families, including their supported squared-displacement term.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem controlledOrdinarySignedNumerator_eq_analytic (hdim : 2 ≤ d)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0)
    {a δ t T l u σ M : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hε : (ε : ℝ) ≤ 1 / 1000)
    (hεδ : (ε : ℝ) ≤ δ / 1000) (hM : 0 ≤ M)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0) :
    let J := ordinaryInverseRootSourceFactor hdim ε hδ hδt htT hl hl2 hε hεδ r hr j hσ hu huε
    sourceThreeWeightNumerator Ω hτ
      (controlledSignedEndpoint ε ha t b hM hb hv hd J)
      (controlledSignedXEndpoint ε ha t b hM hb hv hd J) (controlledSignedH ε ha t) =
      (ordinarySignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt)
        l r j σ (angularBoundedSymbol b hb hv) (Complex.I * u)).operator := by
  have hbq : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 →
      (angularBoundedSymbol b hb hv).symbol ξ = 0 := by
    intro ξ hξ
    change (b (physicalMomentum ξ) : ℂ) = 0
    rw [hsource _ (by rwa [physicalXSymbol_physicalMomentum])]
    rfl
  dsimp only
  rw [ordinarySignedAnalyticFamily_eq Ω hfinite ε ha hδ hδt hl hε hεδ
    r hr j hσ hu huε _ hbq]
  exact controlledSignedNumerator_operator Ω hfinite hτ ε ha (hδ.trans_le hδt)
    b hM hb hv hd _ (ordinaryUpperInverseRootSymbol ε hδ hδt hl hε hεδ r hr j hσ hu huε)
    (ordinaryInverseRootSourceFactor_symbol hdim ε hδ hδt htT hl hl2 hε hεδ r hr j hσ hu huε)

theorem controlledCentralSignedNumerator_eq_analytic (hdim : 2 ≤ d)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0)
    {a δ t T s u M : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hε : (ε : ℝ) ≤ 1) (hu : |u| ≤ 1 / 2) (hM : 0 ≤ M)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0) :
    let J := centralInverseRootSourceFactor hdim ε hδ hδt htT hs hs2 hε r hr hu
    sourceThreeWeightNumerator Ω hτ
      (controlledSignedEndpoint ε ha t b hM hb hv hd J)
      (controlledSignedXEndpoint ε ha t b hM hb hv hd J) (controlledSignedH ε ha t) =
      (centralSignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt)
        r (angularBoundedSymbol b hb hv) ((s : ℂ) + Complex.I * u)).operator := by
  have hbq : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 →
      (angularBoundedSymbol b hb hv).symbol ξ = 0 := by
    intro ξ hξ
    change (b (physicalMomentum ξ) : ℂ) = 0
    rw [hsource _ (by rwa [physicalXSymbol_physicalMomentum])]
    rfl
  dsimp only
  rw [centralSignedAnalyticFamily_eq Ω hfinite ε ha hδ hδt hs r hr _ u hbq]
  exact controlledSignedNumerator_operator Ω hfinite hτ ε ha (hδ.trans_le hδt)
    b hM hb hv hd _ (centralUpperInverseRootSymbol ε hδ hδt hs r hr u)
    (centralInverseRootSourceFactor_symbol hdim ε hδ hδt htT hs hs2 hε r hr hu)

end HighDimensionalNeumannPolya
