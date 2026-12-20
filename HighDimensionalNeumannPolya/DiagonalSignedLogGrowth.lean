module

public import HighDimensionalNeumannPolya.DiagonalSignedLogDifference
public import HighDimensionalNeumannPolya.DiagonalQuantumTraceGrowth
public import HighDimensionalNeumannPolya.OriginalScalarLogGrowth

/-! Compact-support logarithmic growth for the whole signed differences. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {ι : Type*}

theorem ordinaryDiagonalSignedLogAnalyticDifference_compact_growth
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
    (hKsub : ∀ x ∈ K, |x| ≤ ε * decayWeight j.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ x ∈ K,
      ‖ordinaryDiagonalSignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt)
        s v l r j σ b hb hv Λ ((x : ℂ) + Complex.I * u)‖ ≤ C * (1 + |Real.log u|) := by
  obtain ⟨Cq, M, hCq, _hM, hq⟩ := ordinaryDiagonalAnalyticFamily_compact_traceLog_bounds
    (originalSignedTraceNumerator Ω hfinite ε ha (hδ.trans_le hδt))
    (originalSignedNumerator_selfAdjoint Ω ε ha (hδ.trans_le hδt)) s v hvreal ε
    hδ hδt hl hl2 hεpos hε hεδ r hr j hσ (angularBoundedSymbol b hb hv)
    (angularBoundedSymbol_frozen_source ε t b hb hv hsource) (angularBoundedSymbol_real b hb hv)
    (angularBoundedSymbol_ordinary_support b hb hv j σ hang) hΛ hK hKsub
  obtain ⟨Cs, hCs, hs⟩ := ordinarySignedScalarAnalyticFamily_compact_traceLog_growth ε
    ha hδ hδt hl hεpos hε hεδ r hr j hσ hb.continuous hsource hang hK hKsub (Λ := Λ)
  let V := (domainVolume (Ω : Set (Point d)) : ℂ)
  refine ⟨Cq + ‖V‖ * Cs, add_pos_of_pos_of_nonneg hCq
    (mul_nonneg (norm_nonneg _) hCs.le), ?_⟩
  have hheight : ∀ᶠ u : ℝ in 𝓝[>] 0, u ≤ ε * decayWeight j.val :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (mul_pos hεpos (decayWeight_pos _)))).mono fun _ h => h.le
  filter_upwards [hq, hheight, self_mem_nhdsWithin] with u hq hu hupos
  intro x hmem
  unfold ordinaryDiagonalSignedLogAnalyticDifference
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  exact (add_le_add (hq x hmem).1
    (mul_le_mul_of_nonneg_left (hs x hmem u ⟨hupos, hu⟩).2 (norm_nonneg V))).trans_eq
      (by dsimp only [V]; ring)

theorem centralDiagonalSignedLogAnalyticDifference_compact_growth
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
    {K : Set ℝ} (hK : IsCompact K) (hKsub : K ⊆ Icc 0 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ x ∈ K,
      ‖centralDiagonalSignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt)
        s v r b hb hv Λ ((x : ℂ) + Complex.I * u)‖ ≤ C * (1 + |Real.log u|) := by
  obtain ⟨Cq, M, hCq, _hM, hq⟩ := centralDiagonalAnalyticFamily_compact_traceLog_bounds
    (originalSignedTraceNumerator Ω hfinite ε ha (hδ.trans_le hδt))
    (originalSignedNumerator_selfAdjoint Ω ε ha (hδ.trans_le hδt)) s v hvreal ε hd
    hδ hδt hε r hr (angularBoundedSymbol b hb hv)
    (angularBoundedSymbol_frozen_source ε t b hb hv hsource) (angularBoundedSymbol_real b hb hv)
    (angularBoundedSymbol_central_support b hb hv hang) hΛ hK hKsub
  obtain ⟨Cs, hCs, hs⟩ := centralSignedScalarAnalyticFamily_compact_traceLog_growth ε
    hd ha (hδ.trans_le hδt) (by norm_num : (0 : ℝ) < 1 / 2) r hr hb.continuous
      hsource hang hK (fun x hx => (hKsub hx).1) (Λ := Λ)
  let V := (domainVolume (Ω : Set (Point d)) : ℂ)
  refine ⟨Cq + ‖V‖ * Cs, add_pos_of_pos_of_nonneg hCq
    (mul_nonneg (norm_nonneg _) hCs.le), ?_⟩
  have hheight : ∀ᶠ u : ℝ in 𝓝[>] 0, u ≤ 1 / 2 :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h => h.le
  filter_upwards [hq, hheight, self_mem_nhdsWithin] with u hq hu hupos
  intro x hmem
  unfold centralDiagonalSignedLogAnalyticDifference
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  exact (add_le_add (hq x hmem).1
    (mul_le_mul_of_nonneg_left (hs x hmem u ⟨hupos, hu⟩).2 (norm_nonneg V))).trans_eq
      (by dsimp only [V]; ring)

end HighDimensionalNeumannPolya
