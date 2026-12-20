module

public import HighDimensionalNeumannPolya.OriginalScalarAnalyticFamily
public import HighDimensionalNeumannPolya.OrdinaryCentralTraceLogDerivative

/-!
Both complete quantum-minus-classical logarithm functions are complex
differentiable in the active parameter of the manuscript. Their values in
the upper strip are the already estimated literal spectral trace errors.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def ordinarySignedLogAnalyticDifference (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (l : ℝ) (r : Point d) (j : Fin d) (σ : ℝ)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (Λ : ℝ) (z : ℂ) : ℂ :=
  operatorTrace (TraceOperator.spectralLog
    (ordinarySignedAnalyticFamily Ω hfinite ε ha ht l r j σ
      (angularBoundedSymbol b hb hv) z) Λ).operator -
    (domainVolume (Ω : Set (Point d)) : ℂ) * ∫ ξ,
      Complex.log (1 - (Λ⁻¹ : ℂ) *
        ordinarySignedScalarAnalyticFamily ε a t l r j σ b z ξ)

def centralSignedLogAnalyticDifference (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (r : Point d)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (Λ : ℝ) (z : ℂ) : ℂ :=
  operatorTrace (TraceOperator.spectralLog
    (centralSignedAnalyticFamily Ω hfinite ε ha ht r
      (angularBoundedSymbol b hb hv) z) Λ).operator -
    (domainVolume (Ω : Set (Point d)) : ℂ) * ∫ ξ,
      Complex.log (1 - (Λ⁻¹ : ℂ) *
        centralSignedScalarAnalyticFamily ε a t r b z ξ)

theorem ordinarySignedLogAnalyticDifference_differentiable (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l u σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0)
    (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j) :
    DifferentiableAt ℂ
      (ordinarySignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt)
        l r j σ b hb hv Λ) (Complex.I * u) := by
  have hbs : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 →
      (angularBoundedSymbol b hb hv).symbol ξ = 0 := by
    intro ξ hξ
    have hh := hsource (physicalMomentum ξ) (by rwa [physicalXSymbol_physicalMomentum])
    change (b (physicalMomentum ξ) : ℂ) = 0
    rw [hh, Complex.ofReal_zero]
  have hbr : ∀ ξ, (starRingEnd ℂ) ((angularBoundedSymbol b hb hv).symbol ξ) =
      (angularBoundedSymbol b hb hv).symbol ξ := by
    intro ξ
    change (starRingEnd ℂ) (b (physicalMomentum ξ) : ℂ) = (b (physicalMomentum ξ) : ℂ)
    simp
  have hba : ∀ ξ, (angularBoundedSymbol b hb hv).symbol ξ ≠ 0 →
      1 / 25 ≤ σ * physicalMomentum ξ j := by
    intro ξ hξ
    apply hang
    change (b (physicalMomentum ξ) : ℂ) ≠ 0 at hξ
    exact_mod_cast hξ
  exact (ordinarySignedAnalyticFamily_traceLog_differentiable Ω hfinite ε ha hδ hδt
    hl hl2 hΛ hε hεδ r hr j hσ hu huε (angularBoundedSymbol b hb hv) hbs hbr hba).sub
      ((ordinarySignedScalarAnalyticFamily_traceLog_differentiable ε ha hδ hδt hl hΛ
        hε hεδ r hr j hσ hu huε hb.continuous hsource hang).const_mul
          (domainVolume (Ω : Set (Point d)) : ℂ))

theorem centralSignedLogAnalyticDifference_differentiable (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) (hd : 0 < d)
    {a δ t s u Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hu : 0 < u) (hu2 : u ≤ 1 / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0)
    (hang : ∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5) :
    DifferentiableAt ℂ
      (centralSignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt)
        r b hb hv Λ) ((s : ℂ) + Complex.I * u) := by
  have hbs : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 →
      (angularBoundedSymbol b hb hv).symbol ξ = 0 := by
    intro ξ hξ
    have hh := hsource (physicalMomentum ξ) (by rwa [physicalXSymbol_physicalMomentum])
    change (b (physicalMomentum ξ) : ℂ) = 0
    rw [hh, Complex.ofReal_zero]
  have hbr : ∀ ξ, (starRingEnd ℂ) ((angularBoundedSymbol b hb hv).symbol ξ) =
      (angularBoundedSymbol b hb hv).symbol ξ := by
    intro ξ
    change (starRingEnd ℂ) (b (physicalMomentum ξ) : ℂ) = (b (physicalMomentum ξ) : ℂ)
    simp
  have hba : ∀ ξ, (angularBoundedSymbol b hb hv).symbol ξ ≠ 0 →
      ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5 := by
    intro ξ hξ
    apply hang
    change (b (physicalMomentum ξ) : ℂ) ≠ 0 at hξ
    exact_mod_cast hξ
  exact (centralSignedAnalyticFamily_traceLog_differentiable Ω hfinite ε hd ha hδ hδt
    hs hs2 hΛ hε hu hu2 r hr (angularBoundedSymbol b hb hv) hbs hbr hba).sub
      ((centralSignedScalarAnalyticFamily_traceLog_differentiable ε hd ha hδ hδt
        hs hΛ hu r hr hb.continuous hsource hang).const_mul
          (domainVolume (Ω : Set (Point d)) : ℂ))

theorem ordinarySignedLogAnalyticDifference_upper_eq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (l u σ : ℝ) (r : Point d) (j : Fin d)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1) (Λ : ℝ) :
    ordinarySignedLogAnalyticDifference Ω hfinite ε ha ht l r j σ b hb hv Λ
      (Complex.I * u) =
      spectralTraceLogDifference
        (ordinarySignedAnalyticFamily Ω hfinite ε ha ht l r j σ
          (angularBoundedSymbol b hb hv) (Complex.I * u))
        (fun ξ => physicalSignedNu b (physicalOrdinaryInverseRoot ε t l u σ r j)
          ε a t (physicalMomentum ξ))
        (domainVolume (Ω : Set (Point d))) Λ := by
  unfold ordinarySignedLogAnalyticDifference spectralTraceLogDifference
  simp only [ordinarySignedScalarAnalyticFamily_upper_eq]

theorem centralSignedLogAnalyticDifference_upper_eq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (s u : ℝ) (r : Point d)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1) (Λ : ℝ) :
    centralSignedLogAnalyticDifference Ω hfinite ε ha ht r b hb hv Λ
      ((s : ℂ) + Complex.I * u) =
      spectralTraceLogDifference
        (centralSignedAnalyticFamily Ω hfinite ε ha ht r
          (angularBoundedSymbol b hb hv) ((s : ℂ) + Complex.I * u))
        (fun ξ => physicalSignedNu b
          (physicalCentralInverseRoot ε t r ((s : ℂ) + Complex.I * u))
          ε a t (physicalMomentum ξ))
        (domainVolume (Ω : Set (Point d))) Λ := by
  unfold centralSignedLogAnalyticDifference spectralTraceLogDifference
  simp only [centralSignedScalarAnalyticFamily_upper_eq]

end HighDimensionalNeumannPolya
