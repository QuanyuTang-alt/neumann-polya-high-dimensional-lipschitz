module

public import HighDimensionalNeumannPolya.DiagonalQuantumTraceGrowth
public import HighDimensionalNeumannPolya.DiagonalQuantumExceptionalSet
public import HighDimensionalNeumannPolya.NuclearTraceLogMeasurability

/-!
The imaginary trace logarithm of the whole diagonal family converges
under any integrable density on a compact admissible real support to
pi times the integrated genuine spectral count.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {ι : Type*}

theorem ordinaryDiagonalAnalyticFamily_continuousOn_real_traceLog_im
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (ε : ℝ≥0) {δ t l u σ Λ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hl₂ : l ≤ 2) (hε : (ε : ℝ) ≤ 1 / 1000)
    (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j)
    (hΛ : 0 < Λ) {K : Set ℝ} (hKsub : ∀ x ∈ K, |x| ≤ ε * decayWeight j.val) :
    ContinuousOn (fun x : ℝ => (operatorTrace (TraceOperator.spectralLog
      (ordinaryDiagonalAnalyticFamily Z s v ε t l r j σ b
        ((x : ℂ) + Complex.I * u)) Λ).operator).im) K := by
  apply continuousOn_real_nuclearTraceLog_im hΛ
  · exact fun x hx => (ordinaryDiagonalAnalyticFamily_shifted_analyticAt Z s v ε
      hδ hδt hl hε hεδ r hr j hσ (hKsub x hx) hu.le huε b).continuousAt
  · exact fun x hx R _hR => (ordinaryDiagonalAnalyticFamily_shifted_resolvent Z hZ
      s v hv ε (Λ := R) hδ hδt hl hl₂ hε hεδ r hr j hσ (hKsub x hx)
      hu huε b hb hbreal hang).1

theorem centralDiagonalAnalyticFamily_continuousOn_real_traceLog_im
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (ε : ℝ≥0) (hd : 0 < d) {δ t u Λ : ℝ}
    (hδ : 0 < δ) (hδt : δ ≤ t) (hε : (ε : ℝ) ≤ 1 / 1000)
    (hu : 0 < u) (hu₂ : u ≤ 1 / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5)
    (hΛ : 0 < Λ) {K : Set ℝ} (hKsub : K ⊆ Icc 0 2) :
    ContinuousOn (fun x : ℝ => (operatorTrace (TraceOperator.spectralLog
      (centralDiagonalAnalyticFamily Z s v ε t r b
        ((x : ℂ) + Complex.I * u)) Λ).operator).im) K := by
  apply continuousOn_real_nuclearTraceLog_im hΛ
  · exact fun x hx => (centralDiagonalAnalyticFamily_analyticAt Z s v ε
      hδ hδt (hKsub hx).1 r hr b u).continuousAt
  · exact fun x hx R _hR => (centralDiagonalAnalyticFamily_resolvent Z hZ s v hv ε
      hd (Λ := R) hδ hδt (hKsub hx).1 (hKsub hx).2 hε hu hu₂ r hr b hb hbreal hang).1

theorem ordinaryDiagonalAnalyticFamily_density_traceLog_boundary
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (ε : ℝ≥0) {δ t l σ Λ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hl₂ : l ≤ 2) (hεpos : 0 < (ε : ℝ))
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j)
    (hΛ : 0 < Λ) {K : Set ℝ} (hK : IsCompact K)
    (hKsub : ∀ x ∈ K, |x| ≤ ε * decayWeight j.val)
    {ρ : ℝ → ℝ} (hρ : IntegrableOn ρ K) :
    Tendsto (fun u : ℝ => ∫ x in K, ρ x * (operatorTrace (TraceOperator.spectralLog
      (ordinaryDiagonalAnalyticFamily Z s v ε t l r j σ b
        ((x : ℂ) + Complex.I * u)) Λ).operator).im) (𝓝[>] 0)
      (𝓝 (∫ x in K, ρ x * ((Module.finrank ℂ (positiveSpectralSubspace
        ((ordinaryDiagonalAnalyticFamily Z s v ε t l r j σ b (x : ℂ)).operator -
          (Λ : ℂ) • 1)) : ℝ) * Real.pi))) := by
  have hheight : ∀ᶠ u : ℝ in 𝓝[>] 0, u ≤ ε * decayWeight j.val :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (mul_pos hεpos (decayWeight_pos _)))).mono fun _ h => h.le
  apply tendsto_nuclearTraceLog_density_integral hK hΛ hρ
  · obtain ⟨C, M, _hC, _hM, hbnd⟩ :=
      ordinaryDiagonalAnalyticFamily_compact_traceLog_bounds Z hZ s v hv ε
        hδ hδt hl hl₂ hεpos hε hεδ r hr j hσ b hb hbreal hang hΛ hK hKsub
    exact ⟨M, hbnd.mono fun u hu x hx => (hu x hx).2⟩
  · filter_upwards [hheight, self_mem_nhdsWithin] with u hle hpos
    intro x hx
    exact (ordinaryDiagonalAnalyticFamily_shifted_analyticAt Z s v ε
      hδ hδt hl hε hεδ r hr j hσ (hKsub x hx) hpos.le hle b).continuousAt
  · filter_upwards [hheight, self_mem_nhdsWithin] with u hle hpos
    intro x hx R _hR
    exact (ordinaryDiagonalAnalyticFamily_shifted_resolvent Z hZ s v hv ε (Λ := R)
      hδ hδt hl hl₂ hε hεδ r hr j hσ (hKsub x hx) hpos hle b hb hbreal hang).1
  · have hreg := ordinaryDiagonalAnalyticFamily_ae_real_not_mem_spectrum Z hZ s v hv
      ε hδ hδt hl hl₂ hΛ hε hεδ r hr j hσ b hb hbreal hang
    have hmem : ∀ᵐ x : ℝ ∂volume.restrict K, x ∈ K :=
      self_mem_ae_restrict hK.isClosed.measurableSet
    filter_upwards [ae_restrict_of_ae hreg, hmem] with x hreg hx
    exact ordinaryDiagonalAnalyticFamily_traceLog_boundary Z hZ s v hv ε
      hδ hδt hl hl₂ hεpos hε hεδ r hr j hσ (hKsub x hx) b hb hbreal hang hΛ
      (hreg (abs_le.mp (hKsub x hx))) (tendsto_id.mono_left nhdsWithin_le_nhds)
      self_mem_nhdsWithin

theorem centralDiagonalAnalyticFamily_density_traceLog_boundary
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (ε : ℝ≥0) (hd : 0 < d) {δ t Λ : ℝ}
    (hδ : 0 < δ) (hδt : δ ≤ t) (hε : (ε : ℝ) ≤ 1 / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5)
    (hΛ : 0 < Λ) {K : Set ℝ} (hK : IsCompact K) (hKsub : K ⊆ Icc 0 2)
    {ρ : ℝ → ℝ} (hρ : IntegrableOn ρ K) :
    Tendsto (fun u : ℝ => ∫ x in K, ρ x * (operatorTrace (TraceOperator.spectralLog
      (centralDiagonalAnalyticFamily Z s v ε t r b
        ((x : ℂ) + Complex.I * u)) Λ).operator).im) (𝓝[>] 0)
      (𝓝 (∫ x in K, ρ x * ((Module.finrank ℂ (positiveSpectralSubspace
        ((centralDiagonalAnalyticFamily Z s v ε t r b (x : ℂ)).operator -
          (Λ : ℂ) • 1)) : ℝ) * Real.pi))) := by
  apply tendsto_nuclearTraceLog_density_integral hK hΛ hρ
  · obtain ⟨C, M, _hC, _hM, hbnd⟩ :=
      centralDiagonalAnalyticFamily_compact_traceLog_bounds Z hZ s v hv ε hd
        hδ hδt hε r hr b hb hbreal hang hΛ hK hKsub
    exact ⟨M, hbnd.mono fun u hu x hx => (hu x hx).2⟩
  · exact Eventually.of_forall fun u x hx =>
      (centralDiagonalAnalyticFamily_analyticAt Z s v ε hδ hδt
        (hKsub hx).1 r hr b u).continuousAt
  · have hheight : ∀ᶠ u : ℝ in 𝓝[>] 0, u ≤ 1 / 2 :=
      ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h => h.le
    filter_upwards [hheight, self_mem_nhdsWithin] with u hle hpos
    intro x hx R _hR
    exact (centralDiagonalAnalyticFamily_resolvent Z hZ s v hv ε hd (Λ := R)
      hδ hδt (hKsub hx).1 (hKsub hx).2 hε hpos hle r hr b hb hbreal hang).1
  · have hreg := centralDiagonalAnalyticFamily_ae_real_not_mem_spectrum Z hZ s v hv ε
      hd hδ hδt hΛ hε r hr b hb hbreal hang
    have hmem : ∀ᵐ x : ℝ ∂volume.restrict K, x ∈ K :=
      self_mem_ae_restrict hK.isClosed.measurableSet
    filter_upwards [ae_restrict_of_ae hreg, hmem] with x hreg hx
    exact centralDiagonalAnalyticFamily_traceLog_boundary Z hZ s v hv ε hd
      hδ hδt (hKsub hx).1 (hKsub hx).2 hε r hr b hb hbreal hang hΛ (hreg (hKsub hx))
      (tendsto_id.mono_left nhdsWithin_le_nhds) self_mem_nhdsWithin

end HighDimensionalNeumannPolya
