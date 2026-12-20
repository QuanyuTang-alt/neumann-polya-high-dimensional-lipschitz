module

public import HighDimensionalNeumannPolya.DiagonalSignedLogGrowth
public import HighDimensionalNeumannPolya.DiagonalQuantumDensityBoundary
public import HighDimensionalNeumannPolya.OriginalLogDifferenceDensityBoundary

/-!
The actual whole diagonal quantum counts minus the original classical
counts, with their integrated logarithmic boundary limits.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {ι : Type*}

def ordinaryDiagonalSignedDensityCountDifference
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (s : Finset ι)
    (v : ι → BoundedSymbol (Point d)) (l : ℝ) (r : Point d) (j : Fin d) (σ : ℝ)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (Λ : ℝ) (ρ : ℝ → ℝ) (K : Set ℝ) : ℝ :=
  (∫ x in K, ρ x * ((Module.finrank ℂ (positiveSpectralSubspace
    ((ordinaryDiagonalAnalyticFamily (originalSignedTraceNumerator Ω hfinite ε ha ht)
      s v ε t l r j σ (angularBoundedSymbol b hb hv) (x : ℂ)).operator -
        (Λ : ℂ) • 1)) : ℝ) * Real.pi)) -
    domainVolume (Ω : Set (Point d)) * ∫ x in K, ρ x * (Real.pi * ∫ ξ,
      scalarBoundaryCount (ordinaryScalarBoundaryValue ε a t l r j σ b x ξ) Λ)

def centralDiagonalSignedDensityCountDifference
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (s : Finset ι)
    (v : ι → BoundedSymbol (Point d)) (r : Point d)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (Λ : ℝ) (ρ : ℝ → ℝ) (K : Set ℝ) : ℝ :=
  (∫ x in K, ρ x * ((Module.finrank ℂ (positiveSpectralSubspace
    ((centralDiagonalAnalyticFamily (originalSignedTraceNumerator Ω hfinite ε ha ht)
      s v ε t r (angularBoundedSymbol b hb hv) (x : ℂ)).operator -
        (Λ : ℂ) • 1)) : ℝ) * Real.pi)) -
    domainVolume (Ω : Set (Point d)) * ∫ x in K, ρ x * (Real.pi * ∫ ξ,
      scalarBoundaryCount (centralScalarBoundaryValue ε a t r b x ξ) Λ)

theorem ordinaryDiagonalSignedLogAnalyticDifference_density_boundary
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hvreal : ∀ m ∈ s, ∀ ξ, (starRingEnd ℂ) ((v m).symbol ξ) = (v m).symbol ξ)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hεpos : 0 < (ε : ℝ))
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hΛ : 0 < Λ)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0)
    (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j)
    {K : Set ℝ} (hK : IsCompact K)
    (hKsub : ∀ x ∈ K, |x| ≤ ε * decayWeight j.val)
    {ρ : ℝ → ℝ} (hρ : IntegrableOn ρ K) :
    Tendsto (fun u : ℝ => ∫ x in K, ρ x *
      (ordinaryDiagonalSignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt)
        s v l r j σ b hb hv Λ ((x : ℂ) + Complex.I * u)).im) (𝓝[>] 0)
      (𝓝 (ordinaryDiagonalSignedDensityCountDifference Ω hfinite ε ha (hδ.trans_le hδt)
        s v l r j σ b hb hv Λ ρ K)) := by
  let Z := originalSignedTraceNumerator Ω hfinite ε ha (hδ.trans_le hδt)
  have hZ : IsSelfAdjoint Z.operator :=
    originalSignedNumerator_selfAdjoint Ω ε ha (hδ.trans_le hδt)
  have hbs := angularBoundedSymbol_frozen_source ε t b hb hv hsource
  have hbr := angularBoundedSymbol_real b hb hv
  have hba := angularBoundedSymbol_ordinary_support b hb hv j σ hang
  unfold ordinaryDiagonalSignedLogAnalyticDifference ordinaryDiagonalSignedDensityCountDifference
  apply tendsto_density_im_log_difference
    (Q := fun z => operatorTrace (TraceOperator.spectralLog
      (ordinaryDiagonalAnalyticFamily Z s v ε t l r j σ (angularBoundedSymbol b hb hv) z)
        Λ).operator)
    (P := fun z => ∫ ξ, Complex.log (1 - (Λ⁻¹ : ℂ) *
      ordinarySignedScalarAnalyticFamily ε a t l r j σ b z ξ)) hK hρ
  · have hheight : ∀ᶠ u : ℝ in 𝓝[>] 0, u ≤ ε * decayWeight j.val :=
      ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds (mul_pos hεpos (decayWeight_pos _)))).mono fun _ h => h.le
    filter_upwards [hheight, self_mem_nhdsWithin] with u hu hpos
    exact ordinaryDiagonalAnalyticFamily_continuousOn_real_traceLog_im Z hZ s v hvreal ε
      hδ hδt hl hl2 hε hεδ r hr j hσ hpos hu (angularBoundedSymbol b hb hv) hbs hbr hba hΛ hKsub
  · have hheight : ∀ᶠ u : ℝ in 𝓝[>] 0, u ≤ ε * decayWeight j.val :=
      ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds (mul_pos hεpos (decayWeight_pos _)))).mono fun _ h => h.le
    filter_upwards [hheight, self_mem_nhdsWithin] with u hu hpos
    exact continuousOn_im_upper_slice fun x hx =>
      ordinarySignedScalarAnalyticFamily_shifted_traceLog_differentiable ε ha hδ hδt
        hl hΛ hε hεδ r hr j hσ (hKsub x hx) hpos hu hb.continuous hsource hang
  · exact ordinaryDiagonalAnalyticFamily_density_traceLog_boundary Z hZ s v hvreal ε
      hδ hδt hl hl2 hεpos hε hεδ r hr j hσ (angularBoundedSymbol b hb hv) hbs hbr hba hΛ hK hKsub hρ
  · exact ordinarySignedScalarAnalyticFamily_density_traceLog_boundary ε ha hδ hδt hl
      hΛ hε hεδ r hr j hσ hb.continuous hsource hang hK hKsub hρ

theorem centralDiagonalSignedLogAnalyticDifference_density_boundary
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
    {K : Set ℝ} (hK : IsCompact K) (hKsub : K ⊆ Icc 0 2)
    {ρ : ℝ → ℝ} (hρ : IntegrableOn ρ K) :
    Tendsto (fun u : ℝ => ∫ x in K, ρ x *
      (centralDiagonalSignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt)
        s v r b hb hv Λ ((x : ℂ) + Complex.I * u)).im) (𝓝[>] 0)
      (𝓝 (centralDiagonalSignedDensityCountDifference Ω hfinite ε ha (hδ.trans_le hδt)
        s v r b hb hv Λ ρ K)) := by
  let Z := originalSignedTraceNumerator Ω hfinite ε ha (hδ.trans_le hδt)
  have hZ : IsSelfAdjoint Z.operator :=
    originalSignedNumerator_selfAdjoint Ω ε ha (hδ.trans_le hδt)
  have hbs := angularBoundedSymbol_frozen_source ε t b hb hv hsource
  have hbr := angularBoundedSymbol_real b hb hv
  have hba := angularBoundedSymbol_central_support b hb hv hang
  unfold centralDiagonalSignedLogAnalyticDifference centralDiagonalSignedDensityCountDifference
  apply tendsto_density_im_log_difference
    (Q := fun z => operatorTrace (TraceOperator.spectralLog
      (centralDiagonalAnalyticFamily Z s v ε t r (angularBoundedSymbol b hb hv) z) Λ).operator)
    (P := fun z => ∫ ξ, Complex.log (1 - (Λ⁻¹ : ℂ) *
      centralSignedScalarAnalyticFamily ε a t r b z ξ)) hK hρ
  · have hheight : ∀ᶠ u : ℝ in 𝓝[>] 0, u ≤ 1 / 2 :=
      ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h => h.le
    filter_upwards [hheight, self_mem_nhdsWithin] with u hu hpos
    exact centralDiagonalAnalyticFamily_continuousOn_real_traceLog_im Z hZ s v hvreal ε hd
      hδ hδt hε hpos hu r hr (angularBoundedSymbol b hb hv) hbs hbr hba hΛ hKsub
  · filter_upwards [self_mem_nhdsWithin] with u hpos
    exact continuousOn_im_upper_slice fun x hx =>
      centralSignedScalarAnalyticFamily_traceLog_differentiable ε hd ha hδ hδt
        (hKsub hx).1 hΛ hpos r hr hb.continuous hsource hang
  · exact centralDiagonalAnalyticFamily_density_traceLog_boundary Z hZ s v hvreal ε hd
      hδ hδt hε r hr (angularBoundedSymbol b hb hv) hbs hbr hba hΛ hK hKsub hρ
  · exact centralSignedScalarAnalyticFamily_density_traceLog_boundary ε hd ha
      (hδ.trans_le hδt) hΛ r hr hb.continuous hsource hang hK (fun x hx => (hKsub hx).1) hρ

end HighDimensionalNeumannPolya
