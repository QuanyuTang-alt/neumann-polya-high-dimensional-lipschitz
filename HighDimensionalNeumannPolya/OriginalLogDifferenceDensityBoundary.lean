module

public import HighDimensionalNeumannPolya.OriginalLogDifferenceGrowth
public import HighDimensionalNeumannPolya.OriginalQuantumDensityBoundary
public import HighDimensionalNeumannPolya.ScalarDensityBoundary

/-!
The actual quantum-minus-classical logarithms converge under an
integrable density to the difference of their actual spectral counts.
The subtraction under the integral is justified by integrability.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal

namespace HighDimensionalNeumannPolya

theorem integrableOn_density_mul_continuousOn {ρ F : ℝ → ℝ} {K : Set ℝ}
    (hK : IsCompact K) (hρ : IntegrableOn ρ K) (hF : ContinuousOn F K) :
    IntegrableOn (fun s => ρ s * F s) K := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF
  have hmem : ∀ᵐ s : ℝ ∂volume.restrict K, s ∈ K :=
    self_mem_ae_restrict hK.isClosed.measurableSet
  exact hρ.mul_bdd (hF.aestronglyMeasurable hK.isClosed.measurableSet)
    (hmem.mono fun s hs => hM s hs)

theorem continuousOn_im_upper_slice {F : ℂ → ℂ} {K : Set ℝ} {u : ℝ}
    (hF : ∀ s ∈ K, DifferentiableAt ℂ F ((s : ℂ) + Complex.I * u)) :
    ContinuousOn (fun s : ℝ => (F ((s : ℂ) + Complex.I * u)).im) K := by
  have hγ : Continuous (fun s : ℝ => (s : ℂ) + Complex.I * u) := by fun_prop
  intro s hs
  exact ((Complex.continuous_im.continuousAt.comp (hF s hs).continuousAt).comp
    (f := fun s : ℝ => (s : ℂ) + Complex.I * u) hγ.continuousAt).continuousWithinAt

theorem tendsto_density_im_log_difference
    {Q P : ℂ → ℂ} {ρ : ℝ → ℝ} {K : Set ℝ} {V A B : ℝ}
    (hK : IsCompact K) (hρ : IntegrableOn ρ K)
    (hQ : ∀ᶠ u : ℝ in 𝓝[>] 0,
      ContinuousOn (fun s : ℝ => (Q ((s : ℂ) + Complex.I * u)).im) K)
    (hP : ∀ᶠ u : ℝ in 𝓝[>] 0,
      ContinuousOn (fun s : ℝ => (P ((s : ℂ) + Complex.I * u)).im) K)
    (hq : Tendsto (fun u : ℝ => ∫ s in K,
      ρ s * (Q ((s : ℂ) + Complex.I * u)).im) (𝓝[>] 0) (𝓝 A))
    (hp : Tendsto (fun u : ℝ => ∫ s in K,
      ρ s * (P ((s : ℂ) + Complex.I * u)).im) (𝓝[>] 0) (𝓝 B)) :
    Tendsto (fun u : ℝ => ∫ s in K,
      ρ s * (Q ((s : ℂ) + Complex.I * u) -
        (V : ℂ) * P ((s : ℂ) + Complex.I * u)).im)
      (𝓝[>] 0) (𝓝 (A - V * B)) := by
  apply (hq.sub (hp.const_mul V)).congr'
  filter_upwards [hQ, hP] with u hq hp
  have hqi := integrableOn_density_mul_continuousOn hK hρ hq
  have hpi := integrableOn_density_mul_continuousOn hK hρ hp
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, mul_sub]
  rw [integral_sub hqi (by
    simpa only [mul_assoc, mul_comm V, mul_left_comm V] using hpi.const_mul V)]
  congr 1
  simpa only [mul_assoc, mul_comm V, mul_left_comm V] using
    (integral_const_mul V (fun s => ρ s * (P ((s : ℂ) + Complex.I * u)).im)
      (μ := volume.restrict K)).symm

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem ordinarySignedLogAnalyticDifference_density_boundary
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hl₂ : l ≤ 2) (hεpos : 0 < (ε : ℝ))
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hΛ : 0 < Λ)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0)
    (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j)
    {K : Set ℝ} (hK : IsCompact K)
    (hKsub : ∀ s ∈ K, |s| ≤ ε * decayWeight j.val)
    {ρ : ℝ → ℝ} (hρ : IntegrableOn ρ K) :
    Tendsto (fun u : ℝ => ∫ s in K, ρ s *
      (ordinarySignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt)
        l r j σ b hb hv Λ ((s : ℂ) + Complex.I * u)).im) (𝓝[>] 0)
      (𝓝 ((∫ s in K, ρ s * ((Module.finrank ℂ (positiveSpectralSubspace
          ((ordinarySignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt) l r j σ
            (angularBoundedSymbol b hb hv) (s : ℂ)).operator - (Λ : ℂ) • 1)) : ℝ) *
              Real.pi)) -
        domainVolume (Ω : Set (Point d)) * ∫ s in K, ρ s * (Real.pi * ∫ ξ,
          scalarBoundaryCount (ordinaryScalarBoundaryValue ε a t l r j σ b s ξ) Λ))) := by
  have hbs := angularBoundedSymbol_frozen_source ε t b hb hv hsource
  have hbr := angularBoundedSymbol_real b hb hv
  have hba := angularBoundedSymbol_ordinary_support b hb hv j σ hang
  unfold ordinarySignedLogAnalyticDifference
  apply tendsto_density_im_log_difference
    (Q := fun z => operatorTrace (TraceOperator.spectralLog
      (ordinarySignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt)
        l r j σ (angularBoundedSymbol b hb hv) z) Λ).operator)
    (P := fun z => ∫ ξ, Complex.log (1 - (Λ⁻¹ : ℂ) *
      ordinarySignedScalarAnalyticFamily ε a t l r j σ b z ξ)) hK hρ
  · have hheight : ∀ᶠ u : ℝ in 𝓝[>] 0, u ≤ ε * decayWeight j.val :=
      ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds (mul_pos hεpos (decayWeight_pos _)))).mono fun _ h => h.le
    filter_upwards [hheight, self_mem_nhdsWithin] with u hu hpos
    exact continuousOn_im_upper_slice fun s hs =>
      ordinarySignedAnalyticFamily_shifted_traceLog_differentiable Ω hfinite ε ha hδ
        hδt hl hl₂ hΛ hε hεδ r hr j hσ (hKsub s hs) hpos hu
          (angularBoundedSymbol b hb hv) hbs hbr hba
  · have hheight : ∀ᶠ u : ℝ in 𝓝[>] 0, u ≤ ε * decayWeight j.val :=
      ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds (mul_pos hεpos (decayWeight_pos _)))).mono fun _ h => h.le
    filter_upwards [hheight, self_mem_nhdsWithin] with u hu hpos
    exact continuousOn_im_upper_slice fun s hs =>
      ordinarySignedScalarAnalyticFamily_shifted_traceLog_differentiable ε ha hδ hδt
        hl hΛ hε hεδ r hr j hσ (hKsub s hs) hpos hu hb.continuous hsource hang
  · exact ordinarySignedAnalyticFamily_density_traceLog_boundary Ω hfinite ε ha hδ hδt
      hl hl₂ hεpos hε hεδ r hr j hσ (angularBoundedSymbol b hb hv) hbs hbr hba hΛ
        hK hKsub hρ
  · exact ordinarySignedScalarAnalyticFamily_density_traceLog_boundary ε ha hδ hδt hl
      hΛ hε hεδ r hr j hσ hb.continuous hsource hang hK hKsub hρ

theorem centralSignedLogAnalyticDifference_density_boundary
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) (hd : 0 < d) {a δ t Λ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hε : (ε : ℝ) ≤ 1 / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (hΛ : 0 < Λ) (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0)
    (hang : ∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5)
    {K : Set ℝ} (hK : IsCompact K) (hKsub : K ⊆ Icc 0 2)
    {ρ : ℝ → ℝ} (hρ : IntegrableOn ρ K) :
    Tendsto (fun u : ℝ => ∫ s in K, ρ s *
      (centralSignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt)
        r b hb hv Λ ((s : ℂ) + Complex.I * u)).im) (𝓝[>] 0)
      (𝓝 ((∫ s in K, ρ s * ((Module.finrank ℂ (positiveSpectralSubspace
          ((centralSignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt) r
            (angularBoundedSymbol b hb hv) (s : ℂ)).operator - (Λ : ℂ) • 1)) : ℝ) *
              Real.pi)) -
        domainVolume (Ω : Set (Point d)) * ∫ s in K, ρ s * (Real.pi * ∫ ξ,
          scalarBoundaryCount (centralScalarBoundaryValue ε a t r b s ξ) Λ))) := by
  have hbs := angularBoundedSymbol_frozen_source ε t b hb hv hsource
  have hbr := angularBoundedSymbol_real b hb hv
  have hba := angularBoundedSymbol_central_support b hb hv hang
  unfold centralSignedLogAnalyticDifference
  apply tendsto_density_im_log_difference
    (Q := fun z => operatorTrace (TraceOperator.spectralLog
      (centralSignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt)
        r (angularBoundedSymbol b hb hv) z) Λ).operator)
    (P := fun z => ∫ ξ, Complex.log (1 - (Λ⁻¹ : ℂ) *
      centralSignedScalarAnalyticFamily ε a t r b z ξ)) hK hρ
  · have hheight : ∀ᶠ u : ℝ in 𝓝[>] 0, u ≤ 1 / 2 :=
      ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h => h.le
    filter_upwards [hheight, self_mem_nhdsWithin] with u hu hpos
    exact continuousOn_im_upper_slice fun s hs =>
      centralSignedAnalyticFamily_traceLog_differentiable Ω hfinite ε hd ha hδ hδt
        (hKsub hs).1 (hKsub hs).2 hΛ hε hpos hu r hr
          (angularBoundedSymbol b hb hv) hbs hbr hba
  · filter_upwards [self_mem_nhdsWithin] with u hpos
    exact continuousOn_im_upper_slice fun s hs =>
      centralSignedScalarAnalyticFamily_traceLog_differentiable ε hd ha hδ hδt
        (hKsub hs).1 hΛ hpos r hr hb.continuous hsource hang
  · exact centralSignedAnalyticFamily_density_traceLog_boundary Ω hfinite ε hd ha hδ
      hδt hε r hr (angularBoundedSymbol b hb hv) hbs hbr hba hΛ hK hKsub hρ
  · exact centralSignedScalarAnalyticFamily_density_traceLog_boundary ε hd ha
      (hδ.trans_le hδt) hΛ r hr hb.continuous hsource hang hK
        (fun s hs => (hKsub hs).1) hρ

end HighDimensionalNeumannPolya
