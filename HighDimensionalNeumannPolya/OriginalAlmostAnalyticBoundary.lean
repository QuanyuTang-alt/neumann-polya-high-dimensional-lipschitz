module

public import HighDimensionalNeumannPolya.OriginalLogDifferenceDensityBoundary
public import HighDimensionalNeumannPolya.AlmostAnalyticIntegratedDerivative

/-!
The manuscript's actual almost-analytic density has the same integrated
imaginary boundary value as the original real density, for both literal
quantum-minus-classical logarithms.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology ContDiff NNReal ENNReal

namespace HighDimensionalNeumannPolya

theorem tendsto_im_almostAnalyticExtension_density_boundary
    {ρ χ : ℝ → ℝ} {L : ℂ → ℂ} {K : Set ℝ} {U r C A : ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hχ : ContDiff ℝ ∞ χ) (hK : IsCompact K)
    (hU : 0 < U) (hr : 0 < r) (N : ℕ)
    (hcut : ∀ v ∈ Icc (0 : ℝ) r, χ v = 1)
    (hLc : ∀ᶠ u : ℝ in 𝓝[>] 0,
      ContinuousOn (fun s : ℝ => L ((s : ℂ) + Complex.I * u)) K)
    (hbound : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ s ∈ K,
      ‖L ((s : ℂ) + Complex.I * u)‖ ≤ C * (1 + |Real.log u|))
    (hlim : Tendsto (fun u : ℝ => ∫ s in K,
      ρ s * (L ((s : ℂ) + Complex.I * u)).im) (𝓝[>] 0) (𝓝 A)) :
    Tendsto (fun u : ℝ => ∫ s in K,
      (realDensityAlmostAnalyticExtension ρ χ N U ((s : ℂ) + Complex.I * u) *
        L ((s : ℂ) + Complex.I * u)).im) (𝓝[>] 0) (𝓝 A) := by
  have hf : ContDiff ℝ ∞ (fun s => (ρ s : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hρ
  have hc := tendsto_almostAnalyticExtension_boundary_correction hf hK hU hr N hcut hbound
  have hci : Tendsto (fun u : ℝ => (∫ s in K,
      (almostAnalyticExtension (fun s => (ρ s : ℂ)) χ N U
        ((s : ℂ) + Complex.I * u) - (ρ s : ℂ)) *
          L ((s : ℂ) + Complex.I * u)).im) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Complex.zero_im, Function.comp_def] using
      Complex.continuous_im.continuousAt.tendsto.comp hc
  have ht := hci.add hlim
  simp only [zero_add] at ht
  apply ht.congr'
  filter_upwards [hLc] with u hlc
  have hγ : Continuous (fun s : ℝ => (s : ℂ) + Complex.I * u) := by fun_prop
  have hφ : Continuous (fun s : ℝ =>
      almostAnalyticExtension (fun s => (ρ s : ℂ)) χ N U
        ((s : ℂ) + Complex.I * u)) :=
    (almostAnalyticExtension_contDiff hf hχ N U).continuous.comp hγ
  have hcorr : IntegrableOn (fun s : ℝ =>
      (almostAnalyticExtension (fun s => (ρ s : ℂ)) χ N U
        ((s : ℂ) + Complex.I * u) - (ρ s : ℂ)) *
          L ((s : ℂ) + Complex.I * u)) K :=
    ((hφ.continuousOn.sub hf.continuous.continuousOn).mul hlc).integrableOn_compact hK
  have hbase : IntegrableOn (fun s : ℝ =>
      ((ρ s : ℂ) * L ((s : ℂ) + Complex.I * u)).im) K :=
    (Complex.continuous_im.comp_continuousOn
      (hf.continuous.continuousOn.mul hlc)).integrableOn_compact hK
  have hcorrIm : IntegrableOn (fun s : ℝ =>
      ((almostAnalyticExtension (fun s => (ρ s : ℂ)) χ N U
        ((s : ℂ) + Complex.I * u) - (ρ s : ℂ)) *
          L ((s : ℂ) + Complex.I * u)).im) K := hcorr.im
  have he : (∫ s in K,
      (almostAnalyticExtension (fun s => (ρ s : ℂ)) χ N U
        ((s : ℂ) + Complex.I * u) - (ρ s : ℂ)) *
          L ((s : ℂ) + Complex.I * u)).im =
      ∫ s in K, ((almostAnalyticExtension (fun s => (ρ s : ℂ)) χ N U
        ((s : ℂ) + Complex.I * u) - (ρ s : ℂ)) *
          L ((s : ℂ) + Complex.I * u)).im := (integral_im hcorr).symm
  rw [he]
  have hbe : (fun s : ℝ => ((ρ s : ℂ) * L ((s : ℂ) + Complex.I * u)).im) =
      fun s => ρ s * (L ((s : ℂ) + Complex.I * u)).im := by
    funext s
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  rw [← hbe, ← integral_add hcorrIm hbase]
  apply integral_congr_ae
  exact Eventually.of_forall fun s => by
    dsimp only
    rw [← Complex.add_im, sub_mul, sub_add_cancel]
    rfl

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem ordinarySignedLogAnalyticDifference_almostAnalytic_boundary
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (ε : ℝ≥0)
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
    {ρ χ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hχ : ContDiff ℝ ∞ χ)
    {U R : ℝ} (hU : 0 < U) (hR : 0 < R) (N : ℕ)
    (hcut : ∀ v ∈ Icc (0 : ℝ) R, χ v = 1) :
    Tendsto (fun u : ℝ => ∫ s in K,
      (realDensityAlmostAnalyticExtension ρ χ N U ((s : ℂ) + Complex.I * u) *
        ordinarySignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt)
          l r j σ b hb hv Λ ((s : ℂ) + Complex.I * u)).im) (𝓝[>] 0)
      (𝓝 ((∫ s in K, ρ s * ((Module.finrank ℂ (positiveSpectralSubspace
          ((ordinarySignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt) l r j σ
            (angularBoundedSymbol b hb hv) (s : ℂ)).operator - (Λ : ℂ) • 1)) : ℝ) *
              Real.pi)) -
        domainVolume (Ω : Set (Point d)) * ∫ s in K, ρ s * (Real.pi * ∫ ξ,
          scalarBoundaryCount (ordinaryScalarBoundaryValue ε a t l r j σ b s ξ) Λ))) := by
  obtain ⟨C, _hC, hbound⟩ := ordinarySignedLogAnalyticDifference_compact_growth Ω hfinite
    ε ha hδ hδt hl hl₂ hεpos hε hεδ r hr j hσ hΛ b hb hv hsource hang hK hKsub
  apply tendsto_im_almostAnalyticExtension_density_boundary hρ hχ hK hU hR N hcut
    _ hbound
    (ordinarySignedLogAnalyticDifference_density_boundary Ω hfinite ε ha hδ hδt hl hl₂
      hεpos hε hεδ r hr j hσ hΛ b hb hv hsource hang hK hKsub
        (hρ.continuous.continuousOn.integrableOn_compact hK))
  have hheight : ∀ᶠ u : ℝ in 𝓝[>] 0, u ≤ ε * decayWeight j.val :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (mul_pos hεpos (decayWeight_pos _)))).mono fun _ h => h.le
  filter_upwards [hheight, self_mem_nhdsWithin] with u hu hpos
  have hγ : Continuous (fun s : ℝ => (s : ℂ) + Complex.I * u) := by fun_prop
  intro s hs
  exact ((ordinarySignedLogAnalyticDifference_shifted_differentiable Ω hfinite ε ha hδ
    hδt hl hl₂ hΛ hε hεδ r hr j hσ (hKsub s hs) hpos hu b hb hv hsource hang).continuousAt.comp
      (f := fun s : ℝ => (s : ℂ) + Complex.I * u) hγ.continuousAt).continuousWithinAt

theorem centralSignedLogAnalyticDifference_almostAnalytic_boundary
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞))
    (ε : ℝ≥0) (hd : 0 < d) {a δ t Λ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hε : (ε : ℝ) ≤ 1 / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (hΛ : 0 < Λ) (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0)
    (hang : ∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5)
    {K : Set ℝ} (hK : IsCompact K) (hKsub : K ⊆ Icc 0 2)
    {ρ χ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hχ : ContDiff ℝ ∞ χ)
    {U R : ℝ} (hU : 0 < U) (hR : 0 < R) (N : ℕ)
    (hcut : ∀ v ∈ Icc (0 : ℝ) R, χ v = 1) :
    Tendsto (fun u : ℝ => ∫ s in K,
      (realDensityAlmostAnalyticExtension ρ χ N U ((s : ℂ) + Complex.I * u) *
        centralSignedLogAnalyticDifference Ω hfinite ε ha (hδ.trans_le hδt)
          r b hb hv Λ ((s : ℂ) + Complex.I * u)).im) (𝓝[>] 0)
      (𝓝 ((∫ s in K, ρ s * ((Module.finrank ℂ (positiveSpectralSubspace
          ((centralSignedAnalyticFamily Ω hfinite ε ha (hδ.trans_le hδt) r
            (angularBoundedSymbol b hb hv) (s : ℂ)).operator - (Λ : ℂ) • 1)) : ℝ) *
              Real.pi)) -
        domainVolume (Ω : Set (Point d)) * ∫ s in K, ρ s * (Real.pi * ∫ ξ,
          scalarBoundaryCount (centralScalarBoundaryValue ε a t r b s ξ) Λ))) := by
  obtain ⟨C, _hC, hbound⟩ := centralSignedLogAnalyticDifference_compact_growth Ω hfinite ε
    hd ha hδ hδt hε r hr hΛ b hb hv hsource hang hK hKsub
  apply tendsto_im_almostAnalyticExtension_density_boundary hρ hχ hK hU hR N hcut
    _ hbound
    (centralSignedLogAnalyticDifference_density_boundary Ω hfinite ε hd ha hδ hδt hε
      r hr hΛ b hb hv hsource hang hK hKsub
        (hρ.continuous.continuousOn.integrableOn_compact hK))
  have hheight : ∀ᶠ u : ℝ in 𝓝[>] 0, u ≤ 1 / 2 :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h => h.le
  filter_upwards [hheight, self_mem_nhdsWithin] with u hu hpos
  have hγ : Continuous (fun s : ℝ => (s : ℂ) + Complex.I * u) := by fun_prop
  intro s hs
  exact ((centralSignedLogAnalyticDifference_differentiable Ω hfinite ε hd ha hδ hδt
    (hKsub hs).1 (hKsub hs).2 hΛ hε hpos hu r hr b hb hv hsource hang).continuousAt.comp
      (f := fun s : ℝ => (s : ℂ) + Complex.I * u) hγ.continuousAt).continuousWithinAt

end HighDimensionalNeumannPolya
