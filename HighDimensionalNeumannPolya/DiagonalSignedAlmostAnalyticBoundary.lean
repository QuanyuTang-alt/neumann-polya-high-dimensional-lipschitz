module

public import HighDimensionalNeumannPolya.DiagonalSignedDensityBoundary
public import HighDimensionalNeumannPolya.OriginalAlmostAnalyticBoundary

/-! Actual almost-analytic density boundaries for the whole signed sums. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology ContDiff NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {ι : Type*}

theorem ordinaryDiagonalSignedLogAnalyticDifference_almostAnalytic_boundary
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (ε : ℝ≥0)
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
    {ρ χ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hχ : ContDiff ℝ ∞ χ)
    {U R : ℝ} (hU : 0 < U) (hR : 0 < R) (N : ℕ)
    (hcut : ∀ v ∈ Icc (0 : ℝ) R, χ v = 1) :
    Tendsto (fun u : ℝ => ∫ x in K,
      (realDensityAlmostAnalyticExtension ρ χ N U ((x : ℂ) + Complex.I * u) *
        ordinaryDiagonalSignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt)
          s v l r j σ b hb hv Λ ((x : ℂ) + Complex.I * u)).im) (𝓝[>] 0)
      (𝓝 (ordinaryDiagonalSignedDensityCountDifference Ω hfinite ε ha (hδ.trans_le hδt)
        s v l r j σ b hb hv Λ ρ K)) := by
  obtain ⟨C, _hC, hbound⟩ := ordinaryDiagonalSignedLogAnalyticDifference_compact_growth
    Ω hfinite ε ha hδ hδt s v hvreal hl hl2 hεpos hε hεδ r hr j hσ hΛ b hb hv
      hsource hang hK hKsub
  apply tendsto_im_almostAnalyticExtension_density_boundary hρ hχ hK hU hR N hcut _ hbound
    (ordinaryDiagonalSignedLogAnalyticDifference_density_boundary Ω hfinite ε ha hδ hδt
      s v hvreal hl hl2 hεpos hε hεδ r hr j hσ hΛ b hb hv hsource hang hK hKsub
        (hρ.continuous.continuousOn.integrableOn_compact hK))
  have hheight : ∀ᶠ u : ℝ in 𝓝[>] 0, u ≤ ε * decayWeight j.val :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (mul_pos hεpos (decayWeight_pos _)))).mono fun _ h => h.le
  filter_upwards [hheight, self_mem_nhdsWithin] with u hu hpos
  have hγ : Continuous (fun x : ℝ => (x : ℂ) + Complex.I * u) := by fun_prop
  intro x hx
  exact ((ordinaryDiagonalSignedLogAnalyticDifference_shifted_differentiable Ω hfinite ε
    ha hδ hδt s v hvreal hl hl2 hΛ hε hεδ r hr j hσ (hKsub x hx) hpos hu
      b hb hv hsource hang).continuousAt.comp
        (f := fun x : ℝ => (x : ℂ) + Complex.I * u) hγ.continuousAt).continuousWithinAt

theorem centralDiagonalSignedLogAnalyticDifference_almostAnalytic_boundary
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞))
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
    {ρ χ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hχ : ContDiff ℝ ∞ χ)
    {U R : ℝ} (hU : 0 < U) (hR : 0 < R) (N : ℕ)
    (hcut : ∀ v ∈ Icc (0 : ℝ) R, χ v = 1) :
    Tendsto (fun u : ℝ => ∫ x in K,
      (realDensityAlmostAnalyticExtension ρ χ N U ((x : ℂ) + Complex.I * u) *
        centralDiagonalSignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt)
          s v r b hb hv Λ ((x : ℂ) + Complex.I * u)).im) (𝓝[>] 0)
      (𝓝 (centralDiagonalSignedDensityCountDifference Ω hfinite ε ha (hδ.trans_le hδt)
        s v r b hb hv Λ ρ K)) := by
  obtain ⟨C, _hC, hbound⟩ := centralDiagonalSignedLogAnalyticDifference_compact_growth
    Ω hfinite ε hd ha hδ hδt s v hvreal hε r hr hΛ b hb hv hsource hang hK hKsub
  apply tendsto_im_almostAnalyticExtension_density_boundary hρ hχ hK hU hR N hcut _ hbound
    (centralDiagonalSignedLogAnalyticDifference_density_boundary Ω hfinite ε hd ha hδ hδt
      s v hvreal hε r hr hΛ b hb hv hsource hang hK hKsub
        (hρ.continuous.continuousOn.integrableOn_compact hK))
  have hheight : ∀ᶠ u : ℝ in 𝓝[>] 0, u ≤ 1 / 2 :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h => h.le
  filter_upwards [hheight, self_mem_nhdsWithin] with u hu hpos
  have hγ : Continuous (fun x : ℝ => (x : ℂ) + Complex.I * u) := by fun_prop
  intro x hx
  exact ((centralDiagonalSignedLogAnalyticDifference_differentiable Ω hfinite ε hd
    ha hδ hδt s v hvreal (hKsub hx).1 (hKsub hx).2 hΛ hε hpos hu r hr
      b hb hv hsource hang).continuousAt.comp
        (f := fun x : ℝ => (x : ℂ) + Complex.I * u) hγ.continuousAt).continuousWithinAt

end HighDimensionalNeumannPolya
