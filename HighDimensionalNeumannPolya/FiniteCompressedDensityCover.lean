module

public import HighDimensionalNeumannPolya.FiniteSignedPairDirectionalCharts

/-!
Finite density decompositions assemble actual directional chart averages
on one common parameter measure. A cover is chosen separately for each
sign assignment, and every piece can have its own coordinate chart.
-/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace HighDimensionalNeumannPolya

variable (P Z ι : Type*) [MeasurableSpace P] [MeasurableSpace Z] [Fintype ι]

structure FiniteDirectionalDensityCover (μ : Measure P) (ρ : P → ℂ) where
  transverseMeasure : ι → Measure Z
  transverse_sfinite : ∀ i, SFinite (transverseMeasure i)
  coordinate : ι → (Z × ℝ ≃ᵐ P)
  coordinate_measurePreserving : ∀ i,
    MeasurePreserving (coordinate i) ((transverseMeasure i).prod volume) μ
  pieceDensity : ι → P → ℂ
  density_sum : ∀ p, ρ p = ∑ i, pieceDensity i p

theorem exists_finiteCompressedSignedTrace_density_cover_average
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {r : ℝ}
    (hr : 0 < r) (hcut : ∀ v ∈ Icc (0 : ℝ) r, χ v = 1) (hχtop : χ 1 = 0) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (P Z ι H K : Type*) [MeasurableSpace P] [MeasurableSpace Z] [Fintype ι]
        [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        [FiniteDimensional ℂ H] [FiniteDimensional ℂ K],
        ∀ (μ : Measure P) (ρ : P → ℂ) (D : FiniteDirectionalDensityCover P Z ι μ ρ)
          (A : P → H →L[ℂ] H) (C : K →L[ℂ] H) (a σ : ℝ),
          0 ≤ a → |σ| = 1 → ∀ L : ι → Z → FiniteSignedAnalyticLine H σ,
            (∀ i t (s : ℝ), (L i t).operator (s : ℂ) = A (D.coordinate i (t, s))) →
            (∀ i t s, (L i t).density s = D.pieceDensity i (D.coordinate i (t, s))) →
            (∀ i, Integrable (fun p : Z × ℝ => D.pieceDensity i (D.coordinate i p) *
              operatorTrace (signedDampedResolvent
                (compressedResolvent (A (D.coordinate i p)) C) a σ))
                  ((D.transverseMeasure i).prod volume)) →
            (∀ i, Integrable (fun t => (L i t).cost 1) (D.transverseMeasure i)) →
            ‖∫ p, ρ p *
                operatorTrace (signedDampedResolvent (compressedResolvent (A p) C) a σ)
                  ∂μ‖ ≤ C₀ * a * hilbertSchmidtNorm C ^ 2 *
                    ∑ i, ∫ t, (L i t).cost 1 ∂D.transverseMeasure i := by
  obtain ⟨C₀, hC₀, hchart⟩ :=
    exists_finiteCompressedSignedTrace_directional_chart_average hχ hr hcut hχtop
  refine ⟨C₀, hC₀, ?_⟩
  intro P Z ι H K _ _ _ _ _ _ _ _ _ _ _ μ ρ D A C a σ ha hσ L hA hρ hG hcost
  have hint : ∀ i, Integrable (fun p => D.pieceDensity i p *
      operatorTrace (signedDampedResolvent (compressedResolvent (A p) C) a σ)) μ := by
    intro i
    exact ((D.coordinate_measurePreserving i).integrable_comp_emb
      (D.coordinate i).measurableEmbedding).mp (hG i)
  have hbound : ∀ i, ‖∫ p, D.pieceDensity i p *
      operatorTrace (signedDampedResolvent (compressedResolvent (A p) C) a σ) ∂μ‖ ≤
      C₀ * a * hilbertSchmidtNorm C ^ 2 * ∫ t, (L i t).cost 1 ∂D.transverseMeasure i := by
    intro i
    let : SFinite (D.transverseMeasure i) := D.transverse_sfinite i
    exact hchart P Z H K μ (D.transverseMeasure i) (D.coordinate i)
      (D.coordinate_measurePreserving i) A (D.pieceDensity i) C a σ ha hσ (L i)
        (hA i) (hρ i) (hG i) (hcost i)
  exact (integral_density_piece_norm_le μ D.density_sum hint hbound).trans_eq
    (Finset.mul_sum _ _ _).symm

theorem exists_finiteCompressedSignedPairTrace_density_cover_average
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {r : ℝ}
    (hr : 0 < r) (hcut : ∀ v ∈ Icc (0 : ℝ) r, χ v = 1) (hχtop : χ 1 = 0) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (P Z ι H₁ H₂ K₁ K₂ : Type*)
        [MeasurableSpace P] [MeasurableSpace Z] [Fintype ι]
        [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
        [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
        [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
        [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
        [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂]
        [FiniteDimensional ℂ K₁] [FiniteDimensional ℂ K₂],
        ∀ (μ : Measure P) (ρ : P → ℂ) (D : FiniteDirectionalDensityCover P Z ι μ ρ)
          (A₁ : P → H₁ →L[ℂ] H₁) (A₂ : P → H₂ →L[ℂ] H₂)
          (C₁ : K₁ →L[ℂ] H₁) (C₂ : K₂ →L[ℂ] H₂) (U : K₂ →L[ℂ] K₁)
          (a σ₁ σ₂ : ℝ), 0 ≤ a → |σ₁| = 1 → |σ₂| = 1 →
          ∀ L : ι → Z → FiniteSignedPairAnalyticLine H₁ H₂ σ₁ σ₂,
            (∀ i t (s : ℝ), (L i t).operator (s : ℂ) = A₁ (D.coordinate i (t, s))) →
            (∀ i t (s : ℝ), (L i t).operator₂ (s : ℂ) = A₂ (D.coordinate i (t, s))) →
            (∀ i t s, (L i t).density s = D.pieceDensity i (D.coordinate i (t, s))) →
            (∀ i, Integrable (fun p : Z × ℝ => D.pieceDensity i (D.coordinate i p) *
              operatorTrace ((signedDampedResolvent
                (compressedResolvent (A₁ (D.coordinate i p)) C₁) a σ₁).comp
                  (U.comp ((signedDampedResolvent
                    (compressedResolvent (A₂ (D.coordinate i p)) C₂) a σ₂).comp U.adjoint))))
                      ((D.transverseMeasure i).prod volume)) →
            (∀ i, Integrable (fun t => (L i t).toFiniteSignedAnalyticLine.cost 2)
              (D.transverseMeasure i)) →
            ‖∫ p, ρ p * operatorTrace
              ((signedDampedResolvent (compressedResolvent (A₁ p) C₁) a σ₁).comp
                (U.comp ((signedDampedResolvent (compressedResolvent (A₂ p) C₂)
                  a σ₂).comp U.adjoint))) ∂μ‖ ≤
                C₀ * a ^ 2 * hilbertSchmidtNorm (columnInteraction C₁ U C₂) ^ 2 *
                  ∑ i, ∫ t, (L i t).toFiniteSignedAnalyticLine.cost 2 ∂D.transverseMeasure i := by
  obtain ⟨C₀, hC₀, hchart⟩ :=
    exists_finiteCompressedSignedPairTrace_directional_chart_average hχ hr hcut hχtop
  refine ⟨C₀, hC₀, ?_⟩
  intro P Z ι H₁ H₂ K₁ K₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ ρ D
    A₁ A₂ C₁ C₂ U a σ₁ σ₂ ha hσ₁ hσ₂ L hA₁ hA₂ hρ hG hcost
  let F := fun p => operatorTrace
    ((signedDampedResolvent (compressedResolvent (A₁ p) C₁) a σ₁).comp
      (U.comp ((signedDampedResolvent (compressedResolvent (A₂ p) C₂) a σ₂).comp U.adjoint)))
  have hint : ∀ i, Integrable (fun p => D.pieceDensity i p * F p) μ := by
    intro i
    exact ((D.coordinate_measurePreserving i).integrable_comp_emb
      (D.coordinate i).measurableEmbedding).mp (hG i)
  have hbound : ∀ i, ‖∫ p, D.pieceDensity i p * F p ∂μ‖ ≤
      C₀ * a ^ 2 * hilbertSchmidtNorm (columnInteraction C₁ U C₂) ^ 2 *
        ∫ t, (L i t).toFiniteSignedAnalyticLine.cost 2 ∂D.transverseMeasure i := by
    intro i
    let : SFinite (D.transverseMeasure i) := D.transverse_sfinite i
    exact hchart P Z H₁ H₂ K₁ K₂ μ (D.transverseMeasure i) (D.coordinate i)
      (D.coordinate_measurePreserving i) A₁ A₂ (D.pieceDensity i) C₁ C₂ U a σ₁ σ₂
        ha hσ₁ hσ₂ (L i) (hA₁ i) (hA₂ i) (hρ i) (hG i) (hcost i)
  exact (integral_density_piece_norm_le μ D.density_sum hint hbound).trans_eq
    (Finset.mul_sum _ _ _).symm

end HighDimensionalNeumannPolya
