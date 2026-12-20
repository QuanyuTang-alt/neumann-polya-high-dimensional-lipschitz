module

public import HighDimensionalNeumannPolya.DiagonalCutoffAnalyticDifference
public import HighDimensionalNeumannPolya.DiagonalQuantumDensityBoundary
public import HighDimensionalNeumannPolya.OriginalLogDifferenceDensityBoundary
public import HighDimensionalNeumannPolya.NuclearTraceLogComparison

/-!
The actual cutoff-minus-base whole-sum logarithm is holomorphic,
has compact logarithmic growth, and converges under integrable
densities to the difference of the two genuine whole-sum counts.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {ι : Type*} {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}

def ordinaryDiagonalCutoffDensityCountDifference
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (l : ℝ) (r : Point d) (j : Fin d) (σ : ℝ)
    (b : BoundedSymbol (Point d)) (Λ : ℝ) (ρ : ℝ → ℝ) (K : Set ℝ) : ℝ :=
  (∫ x in K, ρ x * ((Module.finrank ℂ (positiveSpectralSubspace
    ((ordinaryDiagonalAnalyticFamily (originalCutoffTraceNumerator hf hL hfinite ε ha ht)
      s v ε t l r j σ b (x : ℂ)).operator - (Λ : ℂ) • 1)) : ℝ) * Real.pi)) -
  ∫ x in K, ρ x * ((Module.finrank ℂ (positiveSpectralSubspace
    ((ordinaryDiagonalAnalyticFamily (originalSignedTraceNumerator Ω hfinite ε ha ht)
      s v ε t l r j σ b (x : ℂ)).operator - (Λ : ℂ) • 1)) : ℝ) * Real.pi)

def centralDiagonalCutoffDensityCountDifference
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (r : Point d) (b : BoundedSymbol (Point d)) (Λ : ℝ) (ρ : ℝ → ℝ) (K : Set ℝ) : ℝ :=
  (∫ x in K, ρ x * ((Module.finrank ℂ (positiveSpectralSubspace
    ((centralDiagonalAnalyticFamily (originalCutoffTraceNumerator hf hL hfinite ε ha ht)
      s v ε t r b (x : ℂ)).operator - (Λ : ℂ) • 1)) : ℝ) * Real.pi)) -
  ∫ x in K, ρ x * ((Module.finrank ℂ (positiveSpectralSubspace
    ((centralDiagonalAnalyticFamily (originalSignedTraceNumerator Ω hfinite ε ha ht)
      s v ε t r b (x : ℂ)).operator - (Λ : ℂ) • 1)) : ℝ) * Real.pi)

theorem ordinaryDiagonalCutoffLogAnalyticDifference_shifted_differentiable
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l x u σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hl₂ : l ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hx : |x| ≤ ε * decayWeight j.val)
    (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val) (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j) :
    DifferentiableAt ℂ (ordinaryDiagonalCutoffLogAnalyticDifference hf hL hfinite ε
      ha (hδ.trans_le hδt) s v l r j σ b Λ) ((x : ℂ) + Complex.I * u) := by
  exact (ordinaryDiagonalAnalyticFamily_shifted_traceLog_differentiable
    (originalCutoffTraceNumerator hf hL hfinite ε ha (hδ.trans_le hδt))
    (originalCutoffNumerator_selfAdjoint hf hL ε ha (hδ.trans_le hδt))
    s v hv ε hδ hδt hl hl₂ hΛ hε hεδ r hr j hσ hx hu huε b hb hbreal hang).sub
      (ordinaryDiagonalAnalyticFamily_shifted_traceLog_differentiable
        (originalSignedTraceNumerator Ω hfinite ε ha (hδ.trans_le hδt))
        (originalSignedNumerator_selfAdjoint Ω ε ha (hδ.trans_le hδt))
        s v hv ε hδ hδt hl hl₂ hΛ hε hεδ r hr j hσ hx hu huε b hb hbreal hang)

theorem centralDiagonalCutoffLogAnalyticDifference_differentiable
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) (hd : 0 < d)
    {a δ t x u Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hx : 0 ≤ x) (hx₂ : x ≤ 2) (hΛ : 0 < Λ) (hε : (ε : ℝ) ≤ 1 / 1000)
    (hu : 0 < u) (hu₂ : u ≤ 1 / 2)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5) :
    DifferentiableAt ℂ (centralDiagonalCutoffLogAnalyticDifference hf hL hfinite ε
      ha (hδ.trans_le hδt) s v r b Λ) ((x : ℂ) + Complex.I * u) := by
  exact (centralDiagonalAnalyticFamily_traceLog_differentiable
    (originalCutoffTraceNumerator hf hL hfinite ε ha (hδ.trans_le hδt))
    (originalCutoffNumerator_selfAdjoint hf hL ε ha (hδ.trans_le hδt))
    s v hv ε hd hδ hδt hx hx₂ hΛ hε hu hu₂ r hr b hb hbreal hang).sub
      (centralDiagonalAnalyticFamily_traceLog_differentiable
        (originalSignedTraceNumerator Ω hfinite ε ha (hδ.trans_le hδt))
        (originalSignedNumerator_selfAdjoint Ω ε ha (hδ.trans_le hδt))
        s v hv ε hd hδ hδt hx hx₂ hΛ hε hu hu₂ r hr b hb hbreal hang)

theorem ordinaryDiagonalCutoffLogAnalyticDifference_compact_growth
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hl₂ : l ≤ 2) (hεpos : 0 < (ε : ℝ))
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j)
    (hΛ : 0 < Λ) {K : Set ℝ} (hK : IsCompact K)
    (hKsub : ∀ x ∈ K, |x| ≤ ε * decayWeight j.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ x ∈ K,
      ‖ordinaryDiagonalCutoffLogAnalyticDifference hf hL hfinite ε ha (hδ.trans_le hδt)
        s v l r j σ b Λ ((x : ℂ) + Complex.I * u)‖ ≤ C * (1 + |Real.log u|) := by
  obtain ⟨C₁, M₁, hC₁, _hM₁, h₁⟩ := ordinaryDiagonalAnalyticFamily_compact_traceLog_bounds
    (originalCutoffTraceNumerator hf hL hfinite ε ha (hδ.trans_le hδt))
    (originalCutoffNumerator_selfAdjoint hf hL ε ha (hδ.trans_le hδt))
    s v hv ε hδ hδt hl hl₂ hεpos hε hεδ r hr j hσ b hb hbreal hang hΛ hK hKsub
  obtain ⟨C₀, M₀, hC₀, _hM₀, h₀⟩ := ordinaryDiagonalAnalyticFamily_compact_traceLog_bounds
    (originalSignedTraceNumerator Ω hfinite ε ha (hδ.trans_le hδt))
    (originalSignedNumerator_selfAdjoint Ω ε ha (hδ.trans_le hδt))
    s v hv ε hδ hδt hl hl₂ hεpos hε hεδ r hr j hσ b hb hbreal hang hΛ hK hKsub
  simpa only [ordinaryDiagonalCutoffLogAnalyticDifference] using
    upperLogDifference_compact_growth
      (Q := fun z => operatorTrace (TraceOperator.spectralLog
        (ordinaryDiagonalAnalyticFamily
          (originalCutoffTraceNumerator hf hL hfinite ε ha (hδ.trans_le hδt))
          s v ε t l r j σ b z) Λ).operator)
      (P := fun z => operatorTrace (TraceOperator.spectralLog
        (ordinaryDiagonalAnalyticFamily
          (originalSignedTraceNumerator Ω hfinite ε ha (hδ.trans_le hδt))
          s v ε t l r j σ b z) Λ).operator) hC₁ hC₀
      (h₁.mono fun u hu x hx => (hu x hx).1) (h₀.mono fun u hu x hx => (hu x hx).1)

theorem centralDiagonalCutoffLogAnalyticDifference_compact_growth
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) (hd : 0 < d)
    {a δ t Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hε : (ε : ℝ) ≤ 1 / 1000)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5)
    (hΛ : 0 < Λ) {K : Set ℝ} (hK : IsCompact K) (hKsub : K ⊆ Icc 0 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ x ∈ K,
      ‖centralDiagonalCutoffLogAnalyticDifference hf hL hfinite ε ha (hδ.trans_le hδt)
        s v r b Λ ((x : ℂ) + Complex.I * u)‖ ≤ C * (1 + |Real.log u|) := by
  obtain ⟨C₁, M₁, hC₁, _hM₁, h₁⟩ := centralDiagonalAnalyticFamily_compact_traceLog_bounds
    (originalCutoffTraceNumerator hf hL hfinite ε ha (hδ.trans_le hδt))
    (originalCutoffNumerator_selfAdjoint hf hL ε ha (hδ.trans_le hδt))
    s v hv ε hd hδ hδt hε r hr b hb hbreal hang hΛ hK hKsub
  obtain ⟨C₀, M₀, hC₀, _hM₀, h₀⟩ := centralDiagonalAnalyticFamily_compact_traceLog_bounds
    (originalSignedTraceNumerator Ω hfinite ε ha (hδ.trans_le hδt))
    (originalSignedNumerator_selfAdjoint Ω ε ha (hδ.trans_le hδt))
    s v hv ε hd hδ hδt hε r hr b hb hbreal hang hΛ hK hKsub
  simpa only [centralDiagonalCutoffLogAnalyticDifference] using
    upperLogDifference_compact_growth
      (Q := fun z => operatorTrace (TraceOperator.spectralLog
        (centralDiagonalAnalyticFamily
          (originalCutoffTraceNumerator hf hL hfinite ε ha (hδ.trans_le hδt))
          s v ε t r b z) Λ).operator)
      (P := fun z => operatorTrace (TraceOperator.spectralLog
        (centralDiagonalAnalyticFamily
          (originalSignedTraceNumerator Ω hfinite ε ha (hδ.trans_le hδt))
          s v ε t r b z) Λ).operator) hC₁ hC₀
      (h₁.mono fun u hu x hx => (hu x hx).1) (h₀.mono fun u hu x hx => (hu x hx).1)

set_option maxHeartbeats 1000000 in
theorem ordinaryDiagonalCutoffLogAnalyticDifference_density_boundary
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hl₂ : l ≤ 2) (hεpos : 0 < (ε : ℝ))
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j)
    (hΛ : 0 < Λ) {K : Set ℝ} (hK : IsCompact K)
    (hKsub : ∀ x ∈ K, |x| ≤ ε * decayWeight j.val)
    {ρ : ℝ → ℝ} (hρ : IntegrableOn ρ K) :
    Tendsto (fun u : ℝ => ∫ x in K, ρ x *
      (ordinaryDiagonalCutoffLogAnalyticDifference hf hL hfinite ε ha (hδ.trans_le hδt)
        s v l r j σ b Λ ((x : ℂ) + Complex.I * u)).im) (𝓝[>] 0)
      (𝓝 (ordinaryDiagonalCutoffDensityCountDifference hf hL hfinite ε ha
        (hδ.trans_le hδt) s v l r j σ b Λ ρ K)) := by
  let Z₁ := originalCutoffTraceNumerator hf hL hfinite ε ha (hδ.trans_le hδt)
  let Z₀ := originalSignedTraceNumerator Ω hfinite ε ha (hδ.trans_le hδt)
  have hZ₁ : IsSelfAdjoint Z₁.operator :=
    originalCutoffNumerator_selfAdjoint hf hL ε ha (hδ.trans_le hδt)
  have hZ₀ : IsSelfAdjoint Z₀.operator :=
    originalSignedNumerator_selfAdjoint Ω ε ha (hδ.trans_le hδt)
  have hheight : ∀ᶠ u : ℝ in 𝓝[>] 0, u ≤ ε * decayWeight j.val :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (mul_pos hεpos (decayWeight_pos _)))).mono fun _ h => h.le
  have hcont (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator) :
      ∀ᶠ u : ℝ in 𝓝[>] 0, ContinuousOn (fun x : ℝ =>
        (operatorTrace (TraceOperator.spectralLog
          (ordinaryDiagonalAnalyticFamily Z s v ε t l r j σ b
            ((x : ℂ) + Complex.I * u)) Λ).operator).im) K := by
    filter_upwards [hheight, self_mem_nhdsWithin] with u hle hpos
    exact ordinaryDiagonalAnalyticFamily_continuousOn_real_traceLog_im Z hZ s v hv ε
      hδ hδt hl hl₂ hε hεδ r hr j hσ hpos hle b hb hbreal hang hΛ hKsub
  have hh := tendsto_density_im_log_difference (V := 1)
    (Q := fun z => operatorTrace (TraceOperator.spectralLog
      (ordinaryDiagonalAnalyticFamily Z₁ s v ε t l r j σ b z) Λ).operator)
    (P := fun z => operatorTrace (TraceOperator.spectralLog
      (ordinaryDiagonalAnalyticFamily Z₀ s v ε t l r j σ b z) Λ).operator)
    hK hρ (hcont Z₁ hZ₁) (hcont Z₀ hZ₀)
    (ordinaryDiagonalAnalyticFamily_density_traceLog_boundary Z₁ hZ₁ s v hv ε
      hδ hδt hl hl₂ hεpos hε hεδ r hr j hσ b hb hbreal hang hΛ hK hKsub hρ)
    (ordinaryDiagonalAnalyticFamily_density_traceLog_boundary Z₀ hZ₀ s v hv ε
      hδ hδt hl hl₂ hεpos hε hεδ r hr j hσ b hb hbreal hang hΛ hK hKsub hρ)
  simpa only [Complex.ofReal_one, one_mul, Z₁, Z₀,
    ordinaryDiagonalCutoffDensityCountDifference,
    ordinaryDiagonalCutoffLogAnalyticDifference] using hh

set_option maxHeartbeats 1000000 in
theorem centralDiagonalCutoffLogAnalyticDifference_density_boundary
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) (hd : 0 < d)
    {a δ t Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hε : (ε : ℝ) ≤ 1 / 1000)
    (s : Finset ι) (v : ι → BoundedSymbol (Point d))
    (hv : ∀ n ∈ s, ∀ ξ, (starRingEnd ℂ) ((v n).symbol ξ) = (v n).symbol ξ)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → ∀ i : Fin d, |physicalMomentum ξ i| ≤ 1 / 5)
    (hΛ : 0 < Λ) {K : Set ℝ} (hK : IsCompact K) (hKsub : K ⊆ Icc 0 2)
    {ρ : ℝ → ℝ} (hρ : IntegrableOn ρ K) :
    Tendsto (fun u : ℝ => ∫ x in K, ρ x *
      (centralDiagonalCutoffLogAnalyticDifference hf hL hfinite ε ha (hδ.trans_le hδt)
        s v r b Λ ((x : ℂ) + Complex.I * u)).im) (𝓝[>] 0)
      (𝓝 (centralDiagonalCutoffDensityCountDifference hf hL hfinite ε ha
        (hδ.trans_le hδt) s v r b Λ ρ K)) := by
  let Z₁ := originalCutoffTraceNumerator hf hL hfinite ε ha (hδ.trans_le hδt)
  let Z₀ := originalSignedTraceNumerator Ω hfinite ε ha (hδ.trans_le hδt)
  have hZ₁ : IsSelfAdjoint Z₁.operator :=
    originalCutoffNumerator_selfAdjoint hf hL ε ha (hδ.trans_le hδt)
  have hZ₀ : IsSelfAdjoint Z₀.operator :=
    originalSignedNumerator_selfAdjoint Ω ε ha (hδ.trans_le hδt)
  have hheight : ∀ᶠ u : ℝ in 𝓝[>] 0, u ≤ 1 / 2 :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h => h.le
  have hcont (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (hZ : IsSelfAdjoint Z.operator) :
      ∀ᶠ u : ℝ in 𝓝[>] 0, ContinuousOn (fun x : ℝ =>
        (operatorTrace (TraceOperator.spectralLog
          (centralDiagonalAnalyticFamily Z s v ε t r b
            ((x : ℂ) + Complex.I * u)) Λ).operator).im) K := by
    filter_upwards [hheight, self_mem_nhdsWithin] with u hle hpos
    exact centralDiagonalAnalyticFamily_continuousOn_real_traceLog_im Z hZ s v hv ε hd
      hδ hδt hε hpos hle r hr b hb hbreal hang hΛ hKsub
  have hh := tendsto_density_im_log_difference (V := 1)
    (Q := fun z => operatorTrace (TraceOperator.spectralLog
      (centralDiagonalAnalyticFamily Z₁ s v ε t r b z) Λ).operator)
    (P := fun z => operatorTrace (TraceOperator.spectralLog
      (centralDiagonalAnalyticFamily Z₀ s v ε t r b z) Λ).operator)
    hK hρ (hcont Z₁ hZ₁) (hcont Z₀ hZ₀)
    (centralDiagonalAnalyticFamily_density_traceLog_boundary Z₁ hZ₁ s v hv ε hd
      hδ hδt hε r hr b hb hbreal hang hΛ hK hKsub hρ)
    (centralDiagonalAnalyticFamily_density_traceLog_boundary Z₀ hZ₀ s v hv ε hd
      hδ hδt hε r hr b hb hbreal hang hΛ hK hKsub hρ)
  simpa only [Complex.ofReal_one, one_mul, Z₁, Z₀,
    centralDiagonalCutoffDensityCountDifference,
    centralDiagonalCutoffLogAnalyticDifference] using hh

end HighDimensionalNeumannPolya
