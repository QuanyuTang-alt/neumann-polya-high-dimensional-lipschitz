module

public import HighDimensionalNeumannPolya.DiagonalSignedDensityBoundary
public import HighDimensionalNeumannPolya.OriginalInclusiveCountEquality

/-! Normalization and independent inclusion conventions for whole counts. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem boundaryCountSubspace_false {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) :
    boundaryCountSubspace false A = positiveSpectralSubspace A := rfl

theorem boundaryCountSubspace_false_finrank {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) :
    Module.finrank ℂ (boundaryCountSubspace false A) =
      Module.finrank ℂ (positiveSpectralSubspace A) :=
  (LinearEquiv.ofEq _ _ (boundaryCountSubspace_false A)).finrank_eq

theorem densityCountDifference_pi_factor (ρ p c : ℝ → ℝ) (V : ℝ) (K : Set ℝ) :
    (∫ x in K, ρ x * p x * Real.pi) - V * (∫ x in K, ρ x * (Real.pi * c x)) =
      Real.pi * ((∫ x in K, ρ x * p x) - V * ∫ x in K, ρ x * c x) := by
  have hp : (∫ x in K, ρ x * p x * Real.pi) = Real.pi * ∫ x in K, ρ x * p x := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by ring
  have hc : (∫ x in K, ρ x * (Real.pi * c x)) = Real.pi * ∫ x in K, ρ x * c x := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by ring
  rw [hp, hc]
  ring

variable {d : ℕ} {ι : Type*}

def ordinaryDiagonalSignedDensityCountErrorWithInclusion (qi ci : Bool)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (s : Finset ι)
    (v : ι → BoundedSymbol (Point d)) (l : ℝ) (r : Point d) (j : Fin d) (σ : ℝ)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (Λ : ℝ) (ρ : ℝ → ℝ) (K : Set ℝ) : ℝ :=
  (∫ x in K, ρ x * (Module.finrank ℂ (boundaryCountSubspace qi
    ((ordinaryDiagonalAnalyticFamily (originalSignedTraceNumerator Ω hfinite ε ha ht)
      s v ε t l r j σ (angularBoundedSymbol b hb hv) (x : ℂ)).operator -
        (Λ : ℂ) • 1)) : ℝ)) -
    domainVolume (Ω : Set (Point d)) * ∫ x in K, ρ x * ∫ ξ,
      scalarBoundaryCountWithInclusion ci (ordinaryScalarBoundaryValue ε a t l r j σ b x ξ) Λ

def centralDiagonalSignedDensityCountErrorWithInclusion (qi ci : Bool)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (s : Finset ι)
    (v : ι → BoundedSymbol (Point d)) (r : Point d)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (Λ : ℝ) (ρ : ℝ → ℝ) (K : Set ℝ) : ℝ :=
  (∫ x in K, ρ x * (Module.finrank ℂ (boundaryCountSubspace qi
    ((centralDiagonalAnalyticFamily (originalSignedTraceNumerator Ω hfinite ε ha ht)
      s v ε t r (angularBoundedSymbol b hb hv) (x : ℂ)).operator -
        (Λ : ℂ) • 1)) : ℝ)) -
    domainVolume (Ω : Set (Point d)) * ∫ x in K, ρ x * ∫ ξ,
      scalarBoundaryCountWithInclusion ci (centralScalarBoundaryValue ε a t r b x ξ) Λ

theorem ordinaryDiagonalSignedDensityCountDifference_eq_pi_mul_error
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (s : Finset ι)
    (v : ι → BoundedSymbol (Point d)) (l : ℝ) (r : Point d) (j : Fin d) (σ : ℝ)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (Λ : ℝ) (ρ : ℝ → ℝ) (K : Set ℝ) :
    ordinaryDiagonalSignedDensityCountDifference Ω hfinite ε ha ht s v l r j σ b hb hv Λ ρ K =
      Real.pi * ordinaryDiagonalSignedDensityCountErrorWithInclusion false false
        Ω hfinite ε ha ht s v l r j σ b hb hv Λ ρ K := by
  unfold ordinaryDiagonalSignedDensityCountDifference
    ordinaryDiagonalSignedDensityCountErrorWithInclusion
  have hq : (∫ x in K, ρ x * ((Module.finrank ℂ (positiveSpectralSubspace
      ((ordinaryDiagonalAnalyticFamily (originalSignedTraceNumerator Ω hfinite ε ha ht)
        s v ε t l r j σ (angularBoundedSymbol b hb hv) (x : ℂ)).operator -
          (Λ : ℂ) • 1)) : ℝ) * Real.pi)) =
      Real.pi * ∫ x in K, ρ x * (Module.finrank ℂ (boundaryCountSubspace false
        ((ordinaryDiagonalAnalyticFamily (originalSignedTraceNumerator Ω hfinite ε ha ht)
          s v ε t l r j σ (angularBoundedSymbol b hb hv) (x : ℂ)).operator -
            (Λ : ℂ) • 1)) : ℝ) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      dsimp only
      rw [boundaryCountSubspace_false_finrank
        ((ordinaryDiagonalAnalyticFamily (originalSignedTraceNumerator Ω hfinite ε ha ht)
          s v ε t l r j σ (angularBoundedSymbol b hb hv) (x : ℂ)).operator - (Λ : ℂ) • 1)]
      ring
  have hc : (∫ x in K, ρ x * (Real.pi * ∫ ξ,
      scalarBoundaryCount (ordinaryScalarBoundaryValue ε a t l r j σ b x ξ) Λ)) =
      Real.pi * ∫ x in K, ρ x * ∫ ξ, scalarBoundaryCountWithInclusion false
        (ordinaryScalarBoundaryValue ε a t l r j σ b x ξ) Λ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [scalarBoundaryCountWithInclusion, Bool.false_eq_true, ↓reduceIte]
      ring
  rw [hq, hc]
  ring

theorem centralDiagonalSignedDensityCountDifference_eq_pi_mul_error
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (s : Finset ι)
    (v : ι → BoundedSymbol (Point d)) (r : Point d)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (Λ : ℝ) (ρ : ℝ → ℝ) (K : Set ℝ) :
    centralDiagonalSignedDensityCountDifference Ω hfinite ε ha ht s v r b hb hv Λ ρ K =
      Real.pi * centralDiagonalSignedDensityCountErrorWithInclusion false false
        Ω hfinite ε ha ht s v r b hb hv Λ ρ K := by
  unfold centralDiagonalSignedDensityCountDifference
    centralDiagonalSignedDensityCountErrorWithInclusion
  have hq : (∫ x in K, ρ x * ((Module.finrank ℂ (positiveSpectralSubspace
      ((centralDiagonalAnalyticFamily (originalSignedTraceNumerator Ω hfinite ε ha ht)
        s v ε t r (angularBoundedSymbol b hb hv) (x : ℂ)).operator -
          (Λ : ℂ) • 1)) : ℝ) * Real.pi)) =
      Real.pi * ∫ x in K, ρ x * (Module.finrank ℂ (boundaryCountSubspace false
        ((centralDiagonalAnalyticFamily (originalSignedTraceNumerator Ω hfinite ε ha ht)
          s v ε t r (angularBoundedSymbol b hb hv) (x : ℂ)).operator -
            (Λ : ℂ) • 1)) : ℝ) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      dsimp only
      rw [boundaryCountSubspace_false_finrank
        ((centralDiagonalAnalyticFamily (originalSignedTraceNumerator Ω hfinite ε ha ht)
          s v ε t r (angularBoundedSymbol b hb hv) (x : ℂ)).operator - (Λ : ℂ) • 1)]
      ring
  have hc : (∫ x in K, ρ x * (Real.pi * ∫ ξ,
      scalarBoundaryCount (centralScalarBoundaryValue ε a t r b x ξ) Λ)) =
      Real.pi * ∫ x in K, ρ x * ∫ ξ, scalarBoundaryCountWithInclusion false
        (centralScalarBoundaryValue ε a t r b x ξ) Λ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [scalarBoundaryCountWithInclusion, Bool.false_eq_true, ↓reduceIte]
      ring
  rw [hq, hc]
  ring

theorem ordinaryDiagonalSignedDensityCountErrorWithInclusion_eq (qi ci : Bool)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hvreal : ∀ m ∈ s, ∀ ξ, (starRingEnd ℂ) ((v m).symbol ξ) = (v m).symbol ξ)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hε : (ε : ℝ) ≤ 1 / 1000)
    (hεδ : (ε : ℝ) ≤ δ / 1000) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (j : Fin d)
    (hσ : |σ| = 1) (hΛ : 0 < Λ) (b : Point d → ℝ)
    (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0)
    (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j)
    (ρ : ℝ → ℝ) {K : Set ℝ} (hK : MeasurableSet K)
    (hKsub : ∀ x ∈ K, |x| ≤ ε * decayWeight j.val) :
    ordinaryDiagonalSignedDensityCountErrorWithInclusion qi ci Ω hfinite ε ha
      (hδ.trans_le hδt) s v l r j σ b hb hv Λ ρ K =
      ordinaryDiagonalSignedDensityCountErrorWithInclusion false false Ω hfinite ε ha
        (hδ.trans_le hδt) s v l r j σ b hb hv Λ ρ K := by
  have hreg := ordinaryDiagonalAnalyticFamily_ae_real_not_mem_spectrum
    (originalSignedTraceNumerator Ω hfinite ε ha (hδ.trans_le hδt))
    (originalSignedNumerator_selfAdjoint Ω ε ha (hδ.trans_le hδt)) s v hvreal ε
    hδ hδt hl hl2 hΛ hε hεδ r hr j hσ (angularBoundedSymbol b hb hv)
    (angularBoundedSymbol_frozen_source ε t b hb hv hsource) (angularBoundedSymbol_real b hb hv)
    (angularBoundedSymbol_ordinary_support b hb hv j σ hang)
  unfold ordinaryDiagonalSignedDensityCountErrorWithInclusion
  congr 1
  · apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hreg, self_mem_ae_restrict hK] with x hx hmem
    rw [boundaryCountSubspace_eq_of_not_mem_spectrum qi _ (hx (abs_le.mp (hKsub x hmem)))]
    rfl
  · congr 1
    cases ci
    · rfl
    · exact ordinarySignedScalarBoundary_inclusive_integral_eq ε ha t l r j σ
        hb.continuous hΛ.ne' ρ K

theorem centralDiagonalSignedDensityCountErrorWithInclusion_eq (qi ci : Bool)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) (hd : 0 < d) {a δ t Λ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hvreal : ∀ m ∈ s, ∀ ξ, (starRingEnd ℂ) ((v m).symbol ξ) = (v m).symbol ξ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (hΛ : 0 < Λ)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0)
    (hang : ∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5)
    (ρ : ℝ → ℝ) {K : Set ℝ} (hK : MeasurableSet K) (hKsub : K ⊆ Icc 0 2) :
    centralDiagonalSignedDensityCountErrorWithInclusion qi ci Ω hfinite ε ha
      (hδ.trans_le hδt) s v r b hb hv Λ ρ K =
      centralDiagonalSignedDensityCountErrorWithInclusion false false Ω hfinite ε ha
        (hδ.trans_le hδt) s v r b hb hv Λ ρ K := by
  have hreg := centralDiagonalAnalyticFamily_ae_real_not_mem_spectrum
    (originalSignedTraceNumerator Ω hfinite ε ha (hδ.trans_le hδt))
    (originalSignedNumerator_selfAdjoint Ω ε ha (hδ.trans_le hδt)) s v hvreal ε hd
    hδ hδt hΛ hε r hr (angularBoundedSymbol b hb hv)
    (angularBoundedSymbol_frozen_source ε t b hb hv hsource) (angularBoundedSymbol_real b hb hv)
    (angularBoundedSymbol_central_support b hb hv hang)
  unfold centralDiagonalSignedDensityCountErrorWithInclusion
  congr 1
  · apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hreg, self_mem_ae_restrict hK] with x hx hmem
    rw [boundaryCountSubspace_eq_of_not_mem_spectrum qi _ (hx (hKsub hmem))]
    rfl
  · congr 1
    cases ci
    · rfl
    · exact centralSignedScalarBoundary_inclusive_integral_eq ε hd ha t r
        hb.continuous hang hΛ.ne' ρ K

end HighDimensionalNeumannPolya
