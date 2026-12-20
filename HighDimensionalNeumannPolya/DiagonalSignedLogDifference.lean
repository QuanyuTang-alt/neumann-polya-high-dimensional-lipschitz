module

public import HighDimensionalNeumannPolya.DiagonalAnalyticLogHolomorphy
public import HighDimensionalNeumannPolya.ShiftedOrdinaryControlledModel

/-!
The quantum-minus-classical logarithm for the whole finite diagonal
sum. The classical symbol is the original symbol built from `b`.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {ι : Type*}

def ordinaryDiagonalSignedLogAnalyticDifference (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (l : ℝ) (r : Point d) (j : Fin d) (σ : ℝ)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (Λ : ℝ) (z : ℂ) : ℂ :=
  operatorTrace (TraceOperator.spectralLog
    (ordinaryDiagonalAnalyticFamily (originalSignedTraceNumerator Ω hfinite ε ha ht)
      s v ε t l r j σ (angularBoundedSymbol b hb hv) z) Λ).operator -
    (domainVolume (Ω : Set (Point d)) : ℂ) * ∫ ξ,
      Complex.log (1 - (Λ⁻¹ : ℂ) *
        ordinarySignedScalarAnalyticFamily ε a t l r j σ b z ξ)

def centralDiagonalSignedLogAnalyticDifference (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (r : Point d) (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (Λ : ℝ) (z : ℂ) : ℂ :=
  operatorTrace (TraceOperator.spectralLog
    (centralDiagonalAnalyticFamily (originalSignedTraceNumerator Ω hfinite ε ha ht)
      s v ε t r (angularBoundedSymbol b hb hv) z) Λ).operator -
    (domainVolume (Ω : Set (Point d)) : ℂ) * ∫ ξ,
      Complex.log (1 - (Λ⁻¹ : ℂ) *
        centralSignedScalarAnalyticFamily ε a t r b z ξ)

theorem ordinaryDiagonalSignedLogAnalyticDifference_shifted_eq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (l x u σ : ℝ) (r : Point d) (j : Fin d)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1) (Λ : ℝ) :
    ordinaryDiagonalSignedLogAnalyticDifference Ω hfinite ε ha ht s v l r j σ b hb hv Λ
      ((x : ℂ) + Complex.I * u) =
      spectralTraceLogDifference
        (ordinaryDiagonalAnalyticFamily (originalSignedTraceNumerator Ω hfinite ε ha ht)
          s v ε t l r j σ (angularBoundedSymbol b hb hv) ((x : ℂ) + Complex.I * u))
        (fun ξ => physicalSignedNu b (physicalOrdinaryShiftedInverseRoot ε t l x u σ r j)
          ε a t (physicalMomentum ξ))
        (domainVolume (Ω : Set (Point d))) Λ := by
  unfold ordinaryDiagonalSignedLogAnalyticDifference spectralTraceLogDifference
  simp only [ordinarySignedScalarAnalyticFamily_shifted_eq]

theorem centralDiagonalSignedLogAnalyticDifference_upper_eq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (x u : ℝ) (r : Point d) (b : Point d → ℝ) (hb : ContDiff ℝ 1 b)
    (hv : ∀ y, |b y| ≤ 1) (Λ : ℝ) :
    centralDiagonalSignedLogAnalyticDifference Ω hfinite ε ha ht s v r b hb hv Λ
      ((x : ℂ) + Complex.I * u) =
      spectralTraceLogDifference
        (centralDiagonalAnalyticFamily (originalSignedTraceNumerator Ω hfinite ε ha ht)
          s v ε t r (angularBoundedSymbol b hb hv) ((x : ℂ) + Complex.I * u))
        (fun ξ => physicalSignedNu b
          (physicalCentralInverseRoot ε t r ((x : ℂ) + Complex.I * u))
          ε a t (physicalMomentum ξ))
        (domainVolume (Ω : Set (Point d))) Λ := by
  unfold centralDiagonalSignedLogAnalyticDifference spectralTraceLogDifference
  simp only [centralSignedScalarAnalyticFamily_upper_eq]

theorem ordinaryDiagonalSignedLogAnalyticDifference_shifted_differentiable
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l x u σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hvreal : ∀ m ∈ s, ∀ ξ, (starRingEnd ℂ) ((v m).symbol ξ) = (v m).symbol ξ)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hx : |x| ≤ ε * decayWeight j.val)
    (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0)
    (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j) :
    DifferentiableAt ℂ (ordinaryDiagonalSignedLogAnalyticDifference Ω hfinite ε ha
      (hδ.trans_le hδt) s v l r j σ b hb hv Λ) ((x : ℂ) + Complex.I * u) := by
  exact (ordinaryDiagonalAnalyticFamily_shifted_traceLog_differentiable
    (originalSignedTraceNumerator Ω hfinite ε ha (hδ.trans_le hδt))
    (originalSignedNumerator_selfAdjoint Ω ε ha (hδ.trans_le hδt))
    s v hvreal ε hδ hδt hl hl2 hΛ hε hεδ r hr j hσ hx hu huε
    (angularBoundedSymbol b hb hv) (angularBoundedSymbol_frozen_source ε t b hb hv hsource)
    (angularBoundedSymbol_real b hb hv)
    (angularBoundedSymbol_ordinary_support b hb hv j σ hang)).sub
      ((ordinarySignedScalarAnalyticFamily_shifted_traceLog_differentiable ε ha hδ hδt
        hl hΛ hε hεδ r hr j hσ hx hu huε hb.continuous hsource hang).const_mul
          (domainVolume (Ω : Set (Point d)) : ℂ))

theorem centralDiagonalSignedLogAnalyticDifference_differentiable
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) (hd : 0 < d) {a δ t x u Λ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hvreal : ∀ m ∈ s, ∀ ξ, (starRingEnd ℂ) ((v m).symbol ξ) = (v m).symbol ξ)
    (hx : 0 ≤ x) (hx2 : x ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hu : 0 < u) (hu2 : u ≤ 1 / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0)
    (hang : ∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5) :
    DifferentiableAt ℂ (centralDiagonalSignedLogAnalyticDifference Ω hfinite ε ha
      (hδ.trans_le hδt) s v r b hb hv Λ) ((x : ℂ) + Complex.I * u) := by
  exact (centralDiagonalAnalyticFamily_traceLog_differentiable
    (originalSignedTraceNumerator Ω hfinite ε ha (hδ.trans_le hδt))
    (originalSignedNumerator_selfAdjoint Ω ε ha (hδ.trans_le hδt))
    s v hvreal ε hd hδ hδt hx hx2 hΛ hε hu hu2 r hr
    (angularBoundedSymbol b hb hv) (angularBoundedSymbol_frozen_source ε t b hb hv hsource)
    (angularBoundedSymbol_real b hb hv) (angularBoundedSymbol_central_support b hb hv hang)).sub
      ((centralSignedScalarAnalyticFamily_traceLog_differentiable ε hd ha hδ hδt
        hx hΛ hu r hr hb.continuous hsource hang).const_mul
          (domainVolume (Ω : Set (Point d)) : ℂ))

end HighDimensionalNeumannPolya
