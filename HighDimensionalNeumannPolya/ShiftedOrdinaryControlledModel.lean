module

public import HighDimensionalNeumannPolya.ShiftedOrdinarySourceFactors
public import HighDimensionalNeumannPolya.ControlledSignedResolvents

/-!
Exact matching of the controlled shifted source and the original analytic
family, including the weighted resolvent and the classical scalar symbol.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

set_option maxHeartbeats 800000

theorem controlledOrdinaryShiftedSignedNumerator_eq_analytic (hdim : 2 ≤ d)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0)
    {a δ t T l s u σ M : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl₂ : l ≤ 2) (hε : (ε : ℝ) ≤ 1 / 1000)
    (hεδ : (ε : ℝ) ≤ δ / 1000) (hM : 0 ≤ M)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0) :
    let J := ordinaryShiftedInverseRootSourceFactor hdim ε hδ hδt htT hl hl₂ hε hεδ
      r hr j hσ hs hu huε
    sourceThreeWeightNumerator Ω hτ
      (controlledSignedEndpoint ε ha t b hM hb hv hd J)
      (controlledSignedXEndpoint ε ha t b hM hb hv hd J) (controlledSignedH ε ha t) =
      (ordinarySignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt)
        l r j σ (angularBoundedSymbol b hb hv) ((s : ℂ) + Complex.I * u)).operator := by
  dsimp only
  rw [ordinarySignedAnalyticFamily_shifted_eq Ω hfinite ε ha hδ hδt hl hε hεδ
    r hr j hσ hs hu.le huε _ (angularBoundedSymbol_frozen_source ε t b hb hv hsource)]
  exact controlledSignedNumerator_operator Ω hfinite hτ ε ha (hδ.trans_le hδt)
    b hM hb hv hd _ (ordinaryShiftedUpperInverseRootSymbol ε hδ hδt hl hε hεδ
      r hr j hσ hs hu.le huε)
    (ordinaryShiftedInverseRootSourceFactor_symbol hdim ε hδ hδt htT hl hl₂ hε hεδ
      r hr j hσ hs hu huε)

theorem controlledOrdinaryShiftedSignedNumerator_resolvent (hdim : 2 ≤ d)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0)
    {a δ t T l s u σ Λ M : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl₂ : l ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000) (hM : 0 ≤ M)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0)
    (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j) :
    let J := ordinaryShiftedInverseRootSourceFactor hdim ε hδ hδt htT hl hl₂ hε hεδ
      r hr j hσ hs hu huε
    let T₀ := sourceThreeWeightNumerator Ω hτ
      (controlledSignedEndpoint ε ha t b hM hb hv hd J)
      (controlledSignedXEndpoint ε ha t b hM hb hv hd J) (controlledSignedH ε ha t)
    let F := 1 + (controlledSignedWeightPart ε t).symbol.operator volume
    IsUnit (1 - (Λ⁻¹ : ℂ) • T₀) ∧
      ‖Ring.inverse F * relativeResolvent ((Λ⁻¹ : ℂ) • T₀) * Ring.inverse F‖ ≤
        (t + 3) ^ 2 / (3 / 50 * δ * u) := by
  dsimp only
  rw [controlledOrdinaryShiftedSignedNumerator_eq_analytic hdim Ω hfinite hτ ε ha hδ hδt
    htT hl hl₂ hε hεδ hM r hr j hσ hs hu huε b hb hv hd hsource,
    controlledSignedWeightPart_operator]
  exact ordinarySignedAnalyticFamily_shifted_resolvent Ω hfinite ε ha hδ hδt hl hl₂ hΛ
    hε hεδ r hr j hσ hs hu huε (angularBoundedSymbol b hb hv)
    (angularBoundedSymbol_frozen_source ε t b hb hv hsource)
    (angularBoundedSymbol_real b hb hv) (angularBoundedSymbol_ordinary_support b hb hv j σ hang)

theorem ordinarySignedScalarAnalyticFamily_shifted_eq (ε : ℝ≥0) (a t l s u σ : ℝ)
    (r : Point d) (j : Fin d) (b : Point d → ℝ) (ξ : Point d) :
    ordinarySignedScalarAnalyticFamily ε a t l r j σ b ((s : ℂ) + Complex.I * u) ξ =
      physicalSignedNu b (physicalOrdinaryShiftedInverseRoot ε t l s u σ r j) ε a t
        (physicalMomentum ξ) := by
  unfold physicalOrdinaryShiftedInverseRoot
  rw [physicalSignedNu_inverseRoot_eq, physicalOrdinaryShiftedDenominator_literal]
  rfl

theorem ordinarySignedLogAnalyticDifference_shifted_eq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (l s u σ : ℝ) (r : Point d) (j : Fin d)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1) (Λ : ℝ) :
    ordinarySignedLogAnalyticDifference Ω hfinite ε ha ht l r j σ b hb hv Λ
      ((s : ℂ) + Complex.I * u) =
      spectralTraceLogDifference
        (ordinarySignedAnalyticFamily Ω hfinite ε ha ht l r j σ
          (angularBoundedSymbol b hb hv) ((s : ℂ) + Complex.I * u))
        (fun ξ => physicalSignedNu b (physicalOrdinaryShiftedInverseRoot ε t l s u σ r j)
          ε a t (physicalMomentum ξ))
        (domainVolume (Ω : Set (Point d))) Λ := by
  unfold ordinarySignedLogAnalyticDifference spectralTraceLogDifference
  simp only [ordinarySignedScalarAnalyticFamily_shifted_eq]

theorem physicalOrdinaryShiftedSignedNu_noPositiveRealValue (ε : ℝ≥0)
    {δ t l s u σ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (a : ℝ) (b : Point d → ℝ)
    (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j) (y : Point d) :
    NoPositiveRealValue
      (physicalSignedNu b (physicalOrdinaryShiftedInverseRoot ε t l s u σ r j) ε a t y) := by
  by_cases hb : b y = 0
  · simp only [physicalSignedNu, hb, Complex.ofReal_zero, zero_mul,
      zero_pow (by decide : 2 ≠ 0)]
    intro v hv he
    have hz : v = 0 := by exact_mod_cast he.symm
    linarith only [hv, hz]
  · unfold physicalOrdinaryShiftedInverseRoot
    rw [physicalSignedNu_inverseRoot_eq]
    exact real_quotient_noPositiveRealValue _
      ((by positivity : 0 < 3 / 50 * δ * u).trans_le
        (physicalOrdinaryShiftedDenominator_im_lower ε hδ hδt hl hε hεδ
          r hr j hσ hs hu huε y (hang y hb)))

end HighDimensionalNeumannPolya
