module

public import HighDimensionalNeumannPolya.RawAngularDiagonalSignedBoundary
public import HighDimensionalNeumannPolya.OriginalLambdaDifferentiability

/-!
Real spectral-parameter differentiability of the actual whole signed
logarithmic errors, with original angular derivatives and source
support discharged on the original numerator.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {ι : Type*}

set_option maxHeartbeats 1200000

theorem ordinaryDiagonalSignedLogAnalyticDifference_rawAngular_lambda_differentiable
    (hdim : 2 ≤ d) (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t T l x u σ M : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hvreal : ∀ m ∈ s, ∀ ξ, (starRingEnd ℂ) ((v m).symbol ξ) = (v m).symbol ξ)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hε : (ε : ℝ) ≤ 1 / 1000)
    (hεδ : (ε : ℝ) ≤ δ / 1000) (hM : 0 ≤ M)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hx : |x| ≤ ε * decayWeight j.val)
    (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hvb : ∀ y, |b y| ≤ 1)
    (hdb : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j)
    {Λ : ℝ} (hΛ : 0 < Λ) :
    DifferentiableAt ℝ (fun L : ℝ => ordinaryDiagonalSignedLogAnalyticDifference Ω
      hfinite ε ha (hδ.trans_le hδt) s v l r j σ b hb hvb L
        ((x : ℂ) + Complex.I * u)) Λ := by
  let J := ordinaryShiftedInverseRootSourceFactor hdim ε hδ hδt htT hl hl2 hε hεδ
    r hr j hσ hx hu huε
  let ν := controlledSignedNu ε ha t b hM hb hvb hdb J
  let Z := originalSignedTraceNumerator Ω hfinite ε ha (hδ.trans_le hδt)
  let A := ordinaryDiagonalAnalyticFamily Z s v ε t l r j σ
    (angularBoundedSymbol b hb hvb) ((x : ℂ) + Complex.I * u)
  have heq : (fun L : ℝ => ordinaryDiagonalSignedLogAnalyticDifference Ω hfinite ε ha
      (hδ.trans_le hδt) s v l r j σ b hb hvb L ((x : ℂ) + Complex.I * u)) =
      spectralTraceLogDifference A ν.symbol.symbol (domainVolume (Ω : Set (Point d))) := by
    funext L
    exact ordinaryDiagonalSignedLogAnalyticDifference_shifted_eq Ω hfinite ε ha
      (hδ.trans_le hδt) s v l x u σ r j b hb hvb L
  obtain ⟨hc, K, hK, hsupp⟩ := supportedComplexSourceFactor_symbol_compact ν
  rw [heq]
  apply (hasDerivAt_spectralTraceLogDifference A hc hK hsupp _
    (domainVolume (Ω : Set (Point d))) hΛ _).differentiableAt
  · exact fun ξ => physicalOrdinaryShiftedSignedNu_noPositiveRealValue ε hδ hδt hl hε hεδ
      r hr j hσ hx hu huε a b hang (physicalMomentum ξ)
  · intro L _hL
    exact (ordinaryDiagonalAnalyticFamily_sourceSupported_resolvent Z
      (originalSignedNumerator_selfAdjoint Ω ε ha (hδ.trans_le hδt)) s v hvreal ε
      (Λ := L) ha (radialSourceMaskSymbol_mul_originalNumerator Ω ε ha (hδ.trans_le hδt))
      hδ hδt hl hl2 hε hεδ r hr j hσ hx hu huε (angularBoundedSymbol b hb hvb)
      (angularBoundedSymbol_real b hb hvb)
      (angularBoundedSymbol_ordinary_support b hb hvb j σ hang)).1

theorem centralDiagonalSignedLogAnalyticDifference_rawAngular_lambda_differentiable
    (hdim : 2 ≤ d) (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t T x u M : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hvreal : ∀ m ∈ s, ∀ ξ, (starRingEnd ℂ) ((v m).symbol ξ) = (v m).symbol ξ)
    (hx : 0 ≤ x) (hx2 : x ≤ 2) (hε : (ε : ℝ) ≤ 1 / 1000)
    (hu : 0 < u) (hu2 : u ≤ 1 / 2) (hM : 0 ≤ M)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hvb : ∀ y, |b y| ≤ 1)
    (hdb : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (hang : ∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5)
    {Λ : ℝ} (hΛ : 0 < Λ) :
    DifferentiableAt ℝ (fun L : ℝ => centralDiagonalSignedLogAnalyticDifference Ω hfinite ε
      ha (hδ.trans_le hδt) s v r b hb hvb L ((x : ℂ) + Complex.I * u)) Λ := by
  have huabs : |u| ≤ 1 / 2 := by rwa [abs_of_pos hu]
  let J := centralInverseRootSourceFactor hdim ε hδ hδt htT hx hx2
    (hε.trans (by norm_num)) r hr huabs
  let ν := controlledSignedNu ε ha t b hM hb hvb hdb J
  let Z := originalSignedTraceNumerator Ω hfinite ε ha (hδ.trans_le hδt)
  let A := centralDiagonalAnalyticFamily Z s v ε t r
    (angularBoundedSymbol b hb hvb) ((x : ℂ) + Complex.I * u)
  have heq : (fun L : ℝ => centralDiagonalSignedLogAnalyticDifference Ω hfinite ε ha
      (hδ.trans_le hδt) s v r b hb hvb L ((x : ℂ) + Complex.I * u)) =
      spectralTraceLogDifference A ν.symbol.symbol (domainVolume (Ω : Set (Point d))) := by
    funext L
    exact centralDiagonalSignedLogAnalyticDifference_upper_eq Ω hfinite ε ha
      (hδ.trans_le hδt) s v x u r b hb hvb L
  obtain ⟨hc, K, hK, hsupp⟩ := supportedComplexSourceFactor_symbol_compact ν
  rw [heq]
  apply (hasDerivAt_spectralTraceLogDifference A hc hK hsupp _
    (domainVolume (Ω : Set (Point d))) hΛ _).differentiableAt
  · exact fun ξ => physicalCentralSignedNu_noPositiveRealValue ε (by omega) a t x hu
      r b hang (physicalMomentum ξ)
  · intro L _hL
    exact (centralDiagonalAnalyticFamily_sourceSupported_resolvent Z
      (originalSignedNumerator_selfAdjoint Ω ε ha (hδ.trans_le hδt)) s v hvreal ε
      (by omega) (Λ := L) ha
      (radialSourceMaskSymbol_mul_originalNumerator Ω ε ha (hδ.trans_le hδt))
      hδ hδt hx hx2 hε hu hu2 r hr (angularBoundedSymbol b hb hvb)
      (angularBoundedSymbol_real b hb hvb) (angularBoundedSymbol_central_support b hb hvb hang)).1

end HighDimensionalNeumannPolya
