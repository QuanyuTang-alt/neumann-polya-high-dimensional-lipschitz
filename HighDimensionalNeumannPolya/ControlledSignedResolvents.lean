module

public import HighDimensionalNeumannPolya.ControlledSignedAnalyticModels
public import HighDimensionalNeumannPolya.SourceScalarResolventIdentity

/-!
Both actual source numerators have the original weighted resolvents.
The weight is a genuine unit, and each scalar reference has its
literal relative-resolvent multiplier.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem originalAnalyticWeightSymbol_isUnit (ε : ℝ≥0) (p t : ℝ) :
    IsUnit ((originalAnalyticWeightSymbol (d := d) ε p t).operator volume) := by
  apply boundedSymbolComplexInverse_operator_isUnit volume _ (by norm_num : (0 : ℝ) < 1)
  intro ξ
  exact (originalAnalyticWeightSymbol_ge_one ε p t ξ).trans (Complex.re_le_norm _)

theorem controlledSignedWeight_isUnit (ε : ℝ≥0) (t : ℝ) :
    IsUnit (1 + (controlledSignedWeightPart (d := d) ε t).symbol.operator volume) := by
  rw [controlledSignedWeightPart_operator]
  exact originalAnalyticWeightSymbol_isUnit ε _ t

set_option maxHeartbeats 800000 in
theorem controlledOrdinarySignedNumerator_resolvent (hdim : 2 ≤ d)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0)
    {a δ t T l u σ Λ M : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000) (hM : 0 ≤ M)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0)
    (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j) :
    let J := ordinaryInverseRootSourceFactor hdim ε hδ hδt htT hl hl2 hε hεδ
      r hr j hσ hu huε
    let T₀ := sourceThreeWeightNumerator Ω hτ
      (controlledSignedEndpoint ε ha t b hM hb hv hd J)
      (controlledSignedXEndpoint ε ha t b hM hb hv hd J) (controlledSignedH ε ha t)
    let F := 1 + (controlledSignedWeightPart ε t).symbol.operator volume
    IsUnit (1 - (Λ⁻¹ : ℂ) • T₀) ∧
      ‖Ring.inverse F * relativeResolvent ((Λ⁻¹ : ℂ) • T₀) * Ring.inverse F‖ ≤
        (t + 3) ^ 2 / (3 / 50 * δ * u) := by
  have hbsource : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 →
      (angularBoundedSymbol b hb hv).symbol ξ = 0 := by
    intro ξ hξ
    change (b (physicalMomentum ξ) : ℂ) = 0
    rw [hsource _ (by rwa [physicalXSymbol_physicalMomentum])]
    rfl
  have hbreal : ∀ ξ, (starRingEnd ℂ) ((angularBoundedSymbol b hb hv).symbol ξ) =
      (angularBoundedSymbol b hb hv).symbol ξ := fun ξ => Complex.conj_ofReal _
  have hbangular : ∀ ξ, (angularBoundedSymbol b hb hv).symbol ξ ≠ 0 →
      1 / 25 ≤ σ * physicalMomentum ξ j := by
    intro ξ hξ
    exact hang _ (by intro he; apply hξ; change (b (physicalMomentum ξ) : ℂ) = 0; rw [he]; rfl)
  dsimp only
  rw [controlledOrdinarySignedNumerator_eq_analytic hdim Ω hfinite hτ ε ha hδ hδt
    htT hl hl2 hε hεδ hM r hr j hσ hu huε b hb hv hd hsource,
    controlledSignedWeightPart_operator]
  exact ordinarySignedAnalyticFamily_resolvent Ω hfinite ε ha hδ hδt hl hl2 hΛ hε hεδ
    r hr j hσ hu huε (angularBoundedSymbol b hb hv) hbsource hbreal hbangular

set_option maxHeartbeats 800000 in
theorem controlledCentralSignedNumerator_resolvent (hdim : 2 ≤ d)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0)
    {a δ t T s u Λ M : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hu : 0 < u) (hu2 : u ≤ 1 / 2) (hM : 0 ≤ M)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0)
    (hang : ∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5) :
    let huabs : |u| ≤ 1 / 2 := by rwa [abs_of_pos hu]
    let J := centralInverseRootSourceFactor hdim ε hδ hδt htT hs hs2
      (hε.trans (by norm_num)) r hr huabs
    let T₀ := sourceThreeWeightNumerator Ω hτ
      (controlledSignedEndpoint ε ha t b hM hb hv hd J)
      (controlledSignedXEndpoint ε ha t b hM hb hv hd J) (controlledSignedH ε ha t)
    let F := 1 + (controlledSignedWeightPart ε t).symbol.operator volume
    IsUnit (1 - (Λ⁻¹ : ℂ) • T₀) ∧
      ‖Ring.inverse F * relativeResolvent ((Λ⁻¹ : ℂ) • T₀) * Ring.inverse F‖ ≤
        (t + 3) ^ 2 / u := by
  have hbsource : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 →
      (angularBoundedSymbol b hb hv).symbol ξ = 0 := by
    intro ξ hξ
    change (b (physicalMomentum ξ) : ℂ) = 0
    rw [hsource _ (by rwa [physicalXSymbol_physicalMomentum])]
    rfl
  have hbreal : ∀ ξ, (starRingEnd ℂ) ((angularBoundedSymbol b hb hv).symbol ξ) =
      (angularBoundedSymbol b hb hv).symbol ξ := fun ξ => Complex.conj_ofReal _
  have hbangular : ∀ ξ, (angularBoundedSymbol b hb hv).symbol ξ ≠ 0 →
      ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5 := by
    intro ξ hξ
    exact hang _ (by intro he; apply hξ; change (b (physicalMomentum ξ) : ℂ) = 0; rw [he]; rfl)
  dsimp only
  rw [controlledCentralSignedNumerator_eq_analytic hdim Ω hfinite hτ ε ha hδ hδt
    htT hs hs2 (hε.trans (by norm_num)) (by rwa [abs_of_pos hu]) hM r hr b hb hv hd hsource,
    controlledSignedWeightPart_operator]
  exact centralSignedAnalyticFamily_resolvent Ω hfinite ε (by omega) ha hδ hδt hs hs2 hΛ
    hε hu hu2 r hr (angularBoundedSymbol b hb hv) hbsource hbreal hbangular

end HighDimensionalNeumannPolya
