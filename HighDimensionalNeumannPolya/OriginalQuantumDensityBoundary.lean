module

public import HighDimensionalNeumannPolya.NuclearTraceLogMeasurability

/-!
For both original quantum families, the imaginary trace logarithm
converges under every integrable density on a compact admissible real
support to pi times the actual upper spectral count. Strong measurability,
domination, and the almost-everywhere absence of threshold equalities
are all discharged from the original operator families.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped Topology NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem ordinarySignedAnalyticFamily_density_traceLog_boundary
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hl₂ : l ≤ 2) (hεpos : 0 < (ε : ℝ))
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hangular : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j)
    (hΛ : 0 < Λ) {K : Set ℝ} (hK : IsCompact K)
    (hKsub : ∀ s ∈ K, |s| ≤ ε * decayWeight j.val)
    {ρ : ℝ → ℝ} (hρ : IntegrableOn ρ K) :
    Tendsto (fun u : ℝ => ∫ s in K, ρ s * (operatorTrace (TraceOperator.spectralLog
      (ordinarySignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt)
        l r j σ b ((s : ℂ) + Complex.I * u)) Λ).operator).im) (𝓝[>] 0)
      (𝓝 (∫ s in K, ρ s * ((Module.finrank ℂ (positiveSpectralSubspace
        ((ordinarySignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt)
          l r j σ b (s : ℂ)).operator - (Λ : ℂ) • 1)) : ℝ) * Real.pi))) := by
  apply tendsto_nuclearTraceLog_density_integral hK hΛ hρ
  · obtain ⟨C, M, _hC, _hM, hbound⟩ :=
      ordinarySignedAnalyticFamily_compact_traceLog_bounds Ω hfinite ε ha hδ hδt
        hl hl₂ hεpos hε hεδ r hr j hσ b hb hbreal hangular hΛ hK hKsub
    exact ⟨M, hbound.mono fun u hu s hs => (hu s hs).2⟩
  · have he : 0 < (ε : ℝ) * decayWeight j.val :=
      mul_pos hεpos (decayWeight_pos _)
    have hheight : ∀ᶠ u : ℝ in 𝓝[>] 0, u ≤ ε * decayWeight j.val :=
      ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds he)).mono
        fun _ h => h.le
    filter_upwards [hheight, self_mem_nhdsWithin] with u hle hpos
    intro s hs
    exact (ordinarySignedAnalyticFamily_shifted_nuclear_analyticAt Ω hfinite ε ha hδ hδt
      hl hε hεδ r hr j hσ (hKsub s hs) hpos.le hle b).continuousAt
  · have he : 0 < (ε : ℝ) * decayWeight j.val :=
      mul_pos hεpos (decayWeight_pos _)
    have hheight : ∀ᶠ u : ℝ in 𝓝[>] 0, u ≤ ε * decayWeight j.val :=
      ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds he)).mono
        fun _ h => h.le
    filter_upwards [hheight, self_mem_nhdsWithin] with u hle hpos
    intro s hs R hR
    exact (ordinarySignedAnalyticFamily_shifted_resolvent Ω hfinite ε ha hδ hδt hl hl₂
      hR hε hεδ r hr j hσ (hKsub s hs) hpos hle b hb hbreal hangular).1
  · have hreg := ordinarySignedAnalyticFamily_ae_real_not_mem_spectrum Ω hfinite ε
      ha hδ hδt hl hl₂ hΛ hε hεδ r hr j hσ b hb hbreal hangular
    have hmem : ∀ᵐ s : ℝ ∂volume.restrict K, s ∈ K :=
      self_mem_ae_restrict hK.isClosed.measurableSet
    filter_upwards [ae_restrict_of_ae hreg, hmem] with s hreg hs
    exact ordinarySignedAnalyticFamily_traceLog_boundary Ω hfinite ε ha hδ hδt hl hl₂
      hεpos hε hεδ r hr j hσ (hKsub s hs) b hb hbreal hangular hΛ
      (hreg (abs_le.mp (hKsub s hs))) (tendsto_id.mono_left nhdsWithin_le_nhds)
      self_mem_nhdsWithin

theorem centralSignedAnalyticFamily_density_traceLog_boundary
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) (hd : 0 < d) {a δ t Λ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hε : (ε : ℝ) ≤ 1 / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hangular : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5)
    (hΛ : 0 < Λ) {K : Set ℝ} (hK : IsCompact K) (hKsub : K ⊆ Icc 0 2)
    {ρ : ℝ → ℝ} (hρ : IntegrableOn ρ K) :
    Tendsto (fun u : ℝ => ∫ s in K, ρ s * (operatorTrace (TraceOperator.spectralLog
      (centralSignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt)
        r b ((s : ℂ) + Complex.I * u)) Λ).operator).im) (𝓝[>] 0)
      (𝓝 (∫ s in K, ρ s * ((Module.finrank ℂ (positiveSpectralSubspace
        ((centralSignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt)
          r b (s : ℂ)).operator - (Λ : ℂ) • 1)) : ℝ) * Real.pi))) := by
  apply tendsto_nuclearTraceLog_density_integral hK hΛ hρ
  · obtain ⟨C, M, _hC, _hM, hbound⟩ :=
      centralSignedAnalyticFamily_compact_traceLog_bounds Ω hfinite ε hd ha hδ hδt
        hε r hr b hb hbreal hangular hΛ hK hKsub
    exact ⟨M, hbound.mono fun u hu s hs => (hu s hs).2⟩
  · exact Eventually.of_forall fun u s hs =>
      (centralSignedAnalyticFamily_upper_nuclear_analyticAt Ω hfinite ε ha hδ hδt
        (hKsub hs).1 r hr b u).continuousAt
  · have hheight : ∀ᶠ u : ℝ in 𝓝[>] 0, u ≤ 1 / 2 :=
      ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h => h.le
    filter_upwards [hheight, self_mem_nhdsWithin] with u hle hpos
    intro s hs R hR
    exact (centralSignedAnalyticFamily_resolvent Ω hfinite ε hd ha hδ hδt (hKsub hs).1
      (hKsub hs).2 hR hε hpos hle r hr b hb hbreal hangular).1
  · have hreg := centralSignedAnalyticFamily_ae_real_not_mem_spectrum Ω hfinite ε
      hd ha hδ hδt hΛ hε r hr b hb hbreal hangular
    have hmem : ∀ᵐ s : ℝ ∂volume.restrict K, s ∈ K :=
      self_mem_ae_restrict hK.isClosed.measurableSet
    filter_upwards [ae_restrict_of_ae hreg, hmem] with s hreg hs
    exact centralSignedAnalyticFamily_traceLog_boundary Ω hfinite ε hd ha hδ hδt
      (hKsub hs).1 (hKsub hs).2 hε r hr b hb hbreal hangular hΛ (hreg (hKsub hs))
      (tendsto_id.mono_left nhdsWithin_le_nhds) self_mem_nhdsWithin

end HighDimensionalNeumannPolya
