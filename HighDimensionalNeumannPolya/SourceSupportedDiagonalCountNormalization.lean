module

public import HighDimensionalNeumannPolya.SourceSupportedDiagonalSpectrum
public import HighDimensionalNeumannPolya.DiagonalCutoffClassicalCountDifference

/-!
Literal whole quantum-minus-classical counts for any supported fixed
numerator. Quantum and classical equality conventions are independent.
The original spatial-cutoff counts have exactly the paper's
normalization, with no radial support assumption on the angular weight.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {ι : Type*}

set_option maxHeartbeats 1000000

def ordinaryDiagonalDensityCountErrorWithInclusion (qi ci : Bool)
    (Z : TraceOperator (FreeL2 d) (FreeL2 d))
    (V : ℝ) (ε : ℝ≥0) (a t : ℝ) (s : Finset ι)
    (v : ι → BoundedSymbol (Point d)) (l : ℝ) (r : Point d) (j : Fin d) (σ : ℝ)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (Λ : ℝ) (ρ : ℝ → ℝ) (K : Set ℝ) : ℝ :=
  (∫ x in K, ρ x * (Module.finrank ℂ (boundaryCountSubspace qi
    ((ordinaryDiagonalAnalyticFamily Z s v ε t l r j σ
      (angularBoundedSymbol b hb hv) (x : ℂ)).operator - (Λ : ℂ) • 1)) : ℝ)) -
    V * ∫ x in K, ρ x * ∫ ξ, scalarBoundaryCountWithInclusion ci
      (ordinaryScalarBoundaryValue ε a t l r j σ b x ξ) Λ

def centralDiagonalDensityCountErrorWithInclusion (qi ci : Bool)
    (Z : TraceOperator (FreeL2 d) (FreeL2 d))
    (V : ℝ) (ε : ℝ≥0) (a t : ℝ) (s : Finset ι)
    (v : ι → BoundedSymbol (Point d)) (r : Point d)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (Λ : ℝ) (ρ : ℝ → ℝ) (K : Set ℝ) : ℝ :=
  (∫ x in K, ρ x * (Module.finrank ℂ (boundaryCountSubspace qi
    ((centralDiagonalAnalyticFamily Z s v ε t r
      (angularBoundedSymbol b hb hv) (x : ℂ)).operator - (Λ : ℂ) • 1)) : ℝ)) -
    V * ∫ x in K, ρ x * ∫ ξ, scalarBoundaryCountWithInclusion ci
      (centralScalarBoundaryValue ε a t r b x ξ) Λ

theorem ordinaryDiagonalDensityCountErrorWithInclusion_sourceSupported_eq (qi ci : Bool)
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator)
    (V : ℝ) (ε : ℝ≥0) {a δ t l σ Λ : ℝ} (ha : 0 < a)
    (hsource : (radialSourceMaskSymbol ε a t).operator volume * Z.operator = Z.operator)
    (hδ : 0 < δ) (hδt : δ ≤ t)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hvreal : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j)
    (ρ : ℝ → ℝ) {K : Set ℝ} (hK : MeasurableSet K)
    (hsub : ∀ x ∈ K, |x| ≤ ε * decayWeight j.val) :
    ordinaryDiagonalDensityCountErrorWithInclusion qi ci Z V ε a t s v l r j σ b hb hv Λ ρ K =
      ordinaryDiagonalDensityCountErrorWithInclusion false false
        Z V ε a t s v l r j σ b hb hv Λ ρ K := by
  have hc := ordinaryDiagonalAnalyticFamily_sourceSupported_exception_countable Z hZ s v hvreal
    ε ha hsource hδ hδt hl hl2 hΛ hε hεδ r hr j hσ (angularBoundedSymbol b hb hv)
    (angularBoundedSymbol_real b hb hv) (angularBoundedSymbol_ordinary_support b hb hv j σ hang)
  have hreg : ∀ᵐ x : ℝ ∂volume, x ∈ Icc (-(ε * decayWeight j.val)) (ε * decayWeight j.val) →
      (Λ : ℂ) ∉ spectrum ℂ (ordinaryDiagonalAnalyticFamily Z s v ε t l r j σ
        (angularBoundedSymbol b hb hv) (x : ℂ)).operator := by
    simpa only [ae_iff, not_imp, not_not] using hc.measure_zero volume
  unfold ordinaryDiagonalDensityCountErrorWithInclusion
  congr 1
  · apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hreg, self_mem_ae_restrict hK] with x hx hmem
    rw [boundaryCountSubspace_eq_of_not_mem_spectrum qi _ (hx (abs_le.mp (hsub x hmem)))]
    rfl
  · congr 1
    cases ci
    · rfl
    · exact ordinarySignedScalarBoundary_inclusive_integral_eq ε ha t l r j σ
        hb.continuous hΛ.ne' ρ K

theorem centralDiagonalDensityCountErrorWithInclusion_sourceSupported_eq (qi ci : Bool)
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator)
    (V : ℝ) (ε : ℝ≥0) (hd : 0 < d) {a δ t Λ : ℝ} (ha : 0 < a)
    (hsource : (radialSourceMaskSymbol ε a t).operator volume * Z.operator = Z.operator)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hΛ : 0 < Λ)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hvreal : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hang : ∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5)
    (ρ : ℝ → ℝ) {K : Set ℝ} (hK : MeasurableSet K) (hsub : K ⊆ Icc 0 2) :
    centralDiagonalDensityCountErrorWithInclusion qi ci Z V ε a t s v r b hb hv Λ ρ K =
      centralDiagonalDensityCountErrorWithInclusion false false Z V ε a t s v r b hb hv Λ ρ K := by
  have hc := centralDiagonalAnalyticFamily_sourceSupported_exception_countable Z hZ s v hvreal
    ε hd ha hsource hδ hδt hΛ hε r hr (angularBoundedSymbol b hb hv)
    (angularBoundedSymbol_real b hb hv) (angularBoundedSymbol_central_support b hb hv hang)
  have hreg : ∀ᵐ x : ℝ ∂volume, x ∈ Icc (0 : ℝ) 2 →
      (Λ : ℂ) ∉ spectrum ℂ (centralDiagonalAnalyticFamily Z s v ε t r
        (angularBoundedSymbol b hb hv) (x : ℂ)).operator := by
    simpa only [ae_iff, not_imp, not_not] using hc.measure_zero volume
  unfold centralDiagonalDensityCountErrorWithInclusion
  congr 1
  · apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hreg, self_mem_ae_restrict hK] with x hx hmem
    rw [boundaryCountSubspace_eq_of_not_mem_spectrum qi _ (hx (hsub hmem))]
    rfl
  · congr 1
    cases ci
    · rfl
    · exact centralSignedScalarBoundary_inclusive_integral_eq ε hd ha t r
        hb.continuous hang hΛ.ne' ρ K

theorem ordinaryDiagonalSignedDensityCountErrorWithInclusion_rawAngular_eq (qi ci : Bool)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hvreal : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j)
    (ρ : ℝ → ℝ) {K : Set ℝ} (hK : MeasurableSet K)
    (hsub : ∀ x ∈ K, |x| ≤ ε * decayWeight j.val) :
    ordinaryDiagonalSignedDensityCountErrorWithInclusion qi ci Ω hfinite ε ha
      (hδ.trans_le hδt) s v l r j σ b hb hv Λ ρ K =
    ordinaryDiagonalSignedDensityCountErrorWithInclusion false false Ω hfinite ε ha
      (hδ.trans_le hδt) s v l r j σ b hb hv Λ ρ K :=
  ordinaryDiagonalDensityCountErrorWithInclusion_sourceSupported_eq qi ci
    (originalSignedTraceNumerator Ω hfinite ε ha (hδ.trans_le hδt))
    (originalSignedNumerator_selfAdjoint Ω ε ha (hδ.trans_le hδt)) _ ε ha
    (radialSourceMaskSymbol_mul_originalNumerator Ω ε ha (hδ.trans_le hδt))
    hδ hδt s v hvreal hl hl2 hΛ hε hεδ r hr j hσ b hb hv hang ρ hK hsub

theorem centralDiagonalSignedDensityCountErrorWithInclusion_rawAngular_eq (qi ci : Bool)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) (hd : 0 < d) {a δ t Λ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hΛ : 0 < Λ)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hvreal : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hang : ∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5)
    (ρ : ℝ → ℝ) {K : Set ℝ} (hK : MeasurableSet K) (hsub : K ⊆ Icc 0 2) :
    centralDiagonalSignedDensityCountErrorWithInclusion qi ci Ω hfinite ε ha
      (hδ.trans_le hδt) s v r b hb hv Λ ρ K =
    centralDiagonalSignedDensityCountErrorWithInclusion false false Ω hfinite ε ha
      (hδ.trans_le hδt) s v r b hb hv Λ ρ K :=
  centralDiagonalDensityCountErrorWithInclusion_sourceSupported_eq qi ci
    (originalSignedTraceNumerator Ω hfinite ε ha (hδ.trans_le hδt))
    (originalSignedNumerator_selfAdjoint Ω ε ha (hδ.trans_le hδt)) _ ε hd ha
    (radialSourceMaskSymbol_mul_originalNumerator Ω ε ha (hδ.trans_le hδt))
    hδ hδt hΛ s v hvreal hε r hr b hb hv hang ρ hK hsub

theorem ordinaryDiagonalCutoffClassicalDensityCountDifference_pi_error
    {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (s : Finset ι)
    (v : ι → BoundedSymbol (Point d)) (l : ℝ) (r : Point d) (j : Fin d) (σ : ℝ)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (Λ : ℝ) (ρ : ℝ → ℝ) (K : Set ℝ) :
    ordinaryDiagonalCutoffClassicalDensityCountDifference hf hL hfinite ε ha ht s v
      l r j σ b hb hv Λ ρ K =
    Real.pi * ordinaryDiagonalDensityCountErrorWithInclusion false false
      (originalCutoffTraceNumerator hf hL hfinite ε ha ht) (domainVolume (Ω : Set (Point d)))
        ε a t s v l r j σ b hb hv Λ ρ K := by
  simpa only [ordinaryDiagonalCutoffClassicalDensityCountDifference,
    ordinaryDiagonalDensityCountErrorWithInclusion, boundaryCountSubspace_false_finrank,
    scalarBoundaryCountWithInclusion, Bool.false_eq_true, ↓reduceIte, mul_assoc] using
      densityCountDifference_pi_factor ρ
        (fun x => (Module.finrank ℂ (positiveSpectralSubspace
          ((ordinaryDiagonalAnalyticFamily (originalCutoffTraceNumerator hf hL hfinite ε ha ht)
            s v ε t l r j σ (angularBoundedSymbol b hb hv) (x : ℂ)).operator -
              (Λ : ℂ) • 1)) : ℝ))
        (fun x => ∫ ξ, scalarBoundaryCount (ordinaryScalarBoundaryValue ε a t l r j σ b x ξ) Λ)
        (domainVolume (Ω : Set (Point d))) K

theorem centralDiagonalCutoffClassicalDensityCountDifference_pi_error
    {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (s : Finset ι)
    (v : ι → BoundedSymbol (Point d)) (r : Point d)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (Λ : ℝ) (ρ : ℝ → ℝ) (K : Set ℝ) :
    centralDiagonalCutoffClassicalDensityCountDifference hf hL hfinite ε ha ht s v
      r b hb hv Λ ρ K =
    Real.pi * centralDiagonalDensityCountErrorWithInclusion false false
      (originalCutoffTraceNumerator hf hL hfinite ε ha ht) (domainVolume (Ω : Set (Point d)))
        ε a t s v r b hb hv Λ ρ K := by
  simpa only [centralDiagonalCutoffClassicalDensityCountDifference,
    centralDiagonalDensityCountErrorWithInclusion, boundaryCountSubspace_false_finrank,
    scalarBoundaryCountWithInclusion, Bool.false_eq_true, ↓reduceIte, mul_assoc] using
      densityCountDifference_pi_factor ρ
        (fun x => (Module.finrank ℂ (positiveSpectralSubspace
          ((centralDiagonalAnalyticFamily (originalCutoffTraceNumerator hf hL hfinite ε ha ht)
            s v ε t r (angularBoundedSymbol b hb hv) (x : ℂ)).operator -
              (Λ : ℂ) • 1)) : ℝ))
        (fun x => ∫ ξ, scalarBoundaryCount (centralScalarBoundaryValue ε a t r b x ξ) Λ)
        (domainVolume (Ω : Set (Point d))) K

theorem ordinaryDiagonalCutoffClassicalDensityCountDifference_pi_inclusive_error
    (qi ci : Bool) {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hvreal : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j)
    (ρ : ℝ → ℝ) {K : Set ℝ} (hK : MeasurableSet K)
    (hsub : ∀ x ∈ K, |x| ≤ ε * decayWeight j.val) :
    ordinaryDiagonalCutoffClassicalDensityCountDifference hf hL hfinite ε ha (hδ.trans_le hδt)
      s v l r j σ b hb hv Λ ρ K =
    Real.pi * ordinaryDiagonalDensityCountErrorWithInclusion qi ci
      (originalCutoffTraceNumerator hf hL hfinite ε ha (hδ.trans_le hδt))
        (domainVolume (Ω : Set (Point d))) ε a t s v l r j σ b hb hv Λ ρ K := by
  rw [ordinaryDiagonalDensityCountErrorWithInclusion_sourceSupported_eq qi ci
    (originalCutoffTraceNumerator hf hL hfinite ε ha (hδ.trans_le hδt))
    (originalCutoffNumerator_selfAdjoint hf hL ε ha (hδ.trans_le hδt)) _ ε ha
    (radialSourceMaskSymbol_mul_cutoffNumerator hf hL ε ha (hδ.trans_le hδt)) hδ hδt
    s v hvreal hl hl2 hΛ hε hεδ r hr j hσ b hb hv hang ρ hK hsub]
  exact ordinaryDiagonalCutoffClassicalDensityCountDifference_pi_error
    hf hL hfinite ε ha (hδ.trans_le hδt) s v l r j σ b hb hv Λ ρ K

theorem centralDiagonalCutoffClassicalDensityCountDifference_pi_inclusive_error
    (qi ci : Bool) {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) (hd : 0 < d) {a δ t Λ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hΛ : 0 < Λ)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hvreal : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hang : ∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5)
    (ρ : ℝ → ℝ) {K : Set ℝ} (hK : MeasurableSet K) (hsub : K ⊆ Icc 0 2) :
    centralDiagonalCutoffClassicalDensityCountDifference hf hL hfinite ε ha (hδ.trans_le hδt)
      s v r b hb hv Λ ρ K =
    Real.pi * centralDiagonalDensityCountErrorWithInclusion qi ci
      (originalCutoffTraceNumerator hf hL hfinite ε ha (hδ.trans_le hδt))
        (domainVolume (Ω : Set (Point d))) ε a t s v r b hb hv Λ ρ K := by
  rw [centralDiagonalDensityCountErrorWithInclusion_sourceSupported_eq qi ci
    (originalCutoffTraceNumerator hf hL hfinite ε ha (hδ.trans_le hδt))
    (originalCutoffNumerator_selfAdjoint hf hL ε ha (hδ.trans_le hδt)) _ ε hd ha
    (radialSourceMaskSymbol_mul_cutoffNumerator hf hL ε ha (hδ.trans_le hδt)) hδ hδt hΛ
    s v hvreal hε r hr b hb hv hang ρ hK hsub]
  exact centralDiagonalCutoffClassicalDensityCountDifference_pi_error
    hf hL hfinite ε ha (hδ.trans_le hδt) s v r b hb hv Λ ρ K

end HighDimensionalNeumannPolya
