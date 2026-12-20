module

public import HighDimensionalNeumannPolya.DiagonalCutoffLogDifferenceDensityBoundary
public import HighDimensionalNeumannPolya.OriginalAlmostAnalyticBoundary

/-!
The manuscript's almost-analytic extension converges to the difference
of genuine whole-sum cutoff and base spectral count integrals.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology ContDiff NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {ι : Type*} {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}

theorem ordinaryDiagonalCutoffLogAnalyticDifference_almostAnalytic_boundary
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (ε : ℝ≥0)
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
    {ρ χ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hχ : ContDiff ℝ ∞ χ)
    {U R : ℝ} (hU : 0 < U) (hR : 0 < R) (N : ℕ)
    (hcut : ∀ u ∈ Icc (0 : ℝ) R, χ u = 1) :
    Tendsto (fun u : ℝ => ∫ x in K,
      (realDensityAlmostAnalyticExtension ρ χ N U ((x : ℂ) + Complex.I * u) *
        ordinaryDiagonalCutoffLogAnalyticDifference hf hL hfinite ε ha (hδ.trans_le hδt)
          s v l r j σ b Λ ((x : ℂ) + Complex.I * u)).im) (𝓝[>] 0)
      (𝓝 (ordinaryDiagonalCutoffDensityCountDifference hf hL hfinite ε ha (hδ.trans_le hδt)
        s v l r j σ b Λ ρ K)) := by
  obtain ⟨C, _hC, hbnd⟩ := ordinaryDiagonalCutoffLogAnalyticDifference_compact_growth hf hL
    hfinite ε ha hδ hδt hl hl₂ hεpos hε hεδ s v hv r hr j hσ b hb hbreal hang hΛ hK hKsub
  apply tendsto_im_almostAnalyticExtension_density_boundary hρ hχ hK hU hR N hcut
    _ hbnd (ordinaryDiagonalCutoffLogAnalyticDifference_density_boundary hf hL hfinite ε
      ha hδ hδt hl hl₂ hεpos hε hεδ s v hv r hr j hσ b hb hbreal hang hΛ hK hKsub
      (hρ.continuous.continuousOn.integrableOn_compact hK))
  have hheight : ∀ᶠ u : ℝ in 𝓝[>] 0, u ≤ ε * decayWeight j.val :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (mul_pos hεpos (decayWeight_pos _)))).mono fun _ h => h.le
  filter_upwards [hheight, self_mem_nhdsWithin] with u hu hpos
  have hγ : Continuous (fun x : ℝ => (x : ℂ) + Complex.I * u) := by fun_prop
  intro x hx
  exact ((ordinaryDiagonalCutoffLogAnalyticDifference_shifted_differentiable hf hL hfinite ε
    ha hδ hδt hl hl₂ hΛ hε hεδ s v hv r hr j hσ (hKsub x hx) hpos hu b hb hbreal
    hang).continuousAt.comp (f := fun x : ℝ => (x : ℂ) + Complex.I * u)
      hγ.continuousAt).continuousWithinAt

theorem centralDiagonalCutoffLogAnalyticDifference_almostAnalytic_boundary
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (ε : ℝ≥0) (hd : 0 < d)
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
    {ρ χ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hχ : ContDiff ℝ ∞ χ)
    {U R : ℝ} (hU : 0 < U) (hR : 0 < R) (N : ℕ)
    (hcut : ∀ u ∈ Icc (0 : ℝ) R, χ u = 1) :
    Tendsto (fun u : ℝ => ∫ x in K,
      (realDensityAlmostAnalyticExtension ρ χ N U ((x : ℂ) + Complex.I * u) *
        centralDiagonalCutoffLogAnalyticDifference hf hL hfinite ε ha (hδ.trans_le hδt)
          s v r b Λ ((x : ℂ) + Complex.I * u)).im) (𝓝[>] 0)
      (𝓝 (centralDiagonalCutoffDensityCountDifference hf hL hfinite ε ha (hδ.trans_le hδt)
        s v r b Λ ρ K)) := by
  obtain ⟨C, _hC, hbnd⟩ := centralDiagonalCutoffLogAnalyticDifference_compact_growth hf hL hfinite
    ε hd ha hδ hδt hε s v hv r hr b hb hbreal hang hΛ hK hKsub
  apply tendsto_im_almostAnalyticExtension_density_boundary hρ hχ hK hU hR N hcut
    _ hbnd (centralDiagonalCutoffLogAnalyticDifference_density_boundary hf hL hfinite ε
      hd ha hδ hδt hε s v hv r hr b hb hbreal hang hΛ hK hKsub
      (hρ.continuous.continuousOn.integrableOn_compact hK))
  have hheight : ∀ᶠ u : ℝ in 𝓝[>] 0, u ≤ 1 / 2 :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h => h.le
  filter_upwards [hheight, self_mem_nhdsWithin] with u hu hpos
  have hγ : Continuous (fun x : ℝ => (x : ℂ) + Complex.I * u) := by fun_prop
  intro x hx
  exact ((centralDiagonalCutoffLogAnalyticDifference_differentiable hf hL hfinite ε hd
    ha hδ hδt (hKsub hx).1 (hKsub hx).2 hΛ hε hpos hu s v hv r hr b hb hbreal
    hang).continuousAt.comp (f := fun x : ℝ => (x : ℂ) + Complex.I * u)
      hγ.continuousAt).continuousWithinAt

end HighDimensionalNeumannPolya
