module

public import HighDimensionalNeumannPolya.FinitePairStripEstimate
public import HighDimensionalNeumannPolya.AlmostAnalyticBoundaryCorrection

/-!
Bounded real boundary limits justify the complex almost-analytic
averaging integral. Neither a prescribed integral limit nor a separate
boundary-integrability hypothesis is needed in the strip estimate.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HighDimensionalNeumannPolya

theorem tendsto_complex_density_integral_of_uniform_bound
    {f : ℝ → ℂ} {L : ℂ → ℂ} {l : ℝ → ℂ} {K : Set ℝ} {M : ℝ}
    (hf : IntegrableOn f K) (hK : MeasurableSet K)
    (hLc : ∀ᶠ u : ℝ in 𝓝[>] 0,
      ContinuousOn (fun s : ℝ => L ((s : ℂ) + Complex.I * u)) K)
    (hbound : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ s ∈ K,
      ‖L ((s : ℂ) + Complex.I * u)‖ ≤ M)
    (hlim : ∀ᵐ s : ℝ ∂volume.restrict K,
      Tendsto (fun u : ℝ => L ((s : ℂ) + Complex.I * u)) (𝓝[>] 0) (𝓝 (l s))) :
    Tendsto (fun u : ℝ => ∫ s in K, f s * L ((s : ℂ) + Complex.I * u))
      (𝓝[>] 0) (𝓝 (∫ s in K, f s * l s)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun s => ‖f s‖ * M)
  · exact hLc.mono fun u hu =>
      hf.aestronglyMeasurable.mul (hu.aestronglyMeasurable hK)
  · filter_upwards [hbound] with u hu
    filter_upwards [self_mem_ae_restrict hK] with s hs
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hu s hs) (norm_nonneg _)
  · exact hf.norm.mul_const M
  · filter_upwards [hlim] with s hs
    exact hs.const_mul (f s)

theorem tendsto_complex_almostAnalytic_density_bounded_boundary
    {f : ℝ → ℂ} {χ : ℝ → ℝ} {L : ℂ → ℂ} {l : ℝ → ℂ}
    {K : Set ℝ} {U r M : ℝ}
    (hf : ContDiff ℝ ∞ f) (hK : IsCompact K) (hU : 0 < U) (hr : 0 < r)
    (hM : 0 ≤ M) (N : ℕ) (hcut : ∀ v ∈ Icc (0 : ℝ) r, χ v = 1)
    (hLc : ∀ᶠ u : ℝ in 𝓝[>] 0,
      ContinuousOn (fun s : ℝ => L ((s : ℂ) + Complex.I * u)) K)
    (hbound : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ s ∈ K,
      ‖L ((s : ℂ) + Complex.I * u)‖ ≤ M)
    (hlim : ∀ᵐ s : ℝ ∂volume.restrict K,
      Tendsto (fun u : ℝ => L ((s : ℂ) + Complex.I * u)) (𝓝[>] 0) (𝓝 (l s))) :
    Tendsto (fun u : ℝ => ∫ s in K,
      almostAnalyticExtension f χ N U ((s : ℂ) + Complex.I * u) *
        L ((s : ℂ) + Complex.I * u))
      (𝓝[>] 0) (𝓝 (∫ s in K, f s * l s)) := by
  have hfi : IntegrableOn f K := hf.continuous.continuousOn.integrableOn_compact hK
  have hbase := tendsto_complex_density_integral_of_uniform_bound hfi hK.measurableSet
    hLc hbound hlim
  have hlog : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ s ∈ K,
      ‖L ((s : ℂ) + Complex.I * u)‖ ≤ M * (1 + |Real.log u|) := by
    filter_upwards [hbound] with u hu
    intro s hs
    exact (hu s hs).trans (by nlinarith [abs_nonneg (Real.log u)])
  have hcorr := tendsto_almostAnalyticExtension_boundary_correction hf hK hU hr N hcut hlog
  have hh := hcorr.add hbase
  simp only [zero_add] at hh
  apply hh.congr'
  filter_upwards [hLc] with u hu
  have hγ : Continuous (fun s : ℝ => (s : ℂ) + Complex.I * u) := by fun_prop
  have hχc : ContinuousOn (fun s : ℝ =>
      almostAnalyticExtension f χ N U ((s : ℂ) + Complex.I * u)) K := by
    unfold almostAnalyticExtension
    have ht := (almostAnalyticTaylor_contDiff hf N).continuous.comp hγ
    simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_zero, zero_add,
      one_mul, zero_mul, Function.comp_def] using
        ht.const_mul (χ (u / U) : ℂ) |>.continuousOn
  have hi₁ := ((hχc.sub hf.continuous.continuousOn).mul hu).integrableOn_compact
    (μ := volume) hK
  have hi₂ := (hf.continuous.continuousOn.mul hu).integrableOn_compact (μ := volume) hK
  change IntegrableOn (fun s : ℝ =>
    (almostAnalyticExtension f χ N U ((s : ℂ) + Complex.I * u) - f s) *
      L ((s : ℂ) + Complex.I * u)) K at hi₁
  change IntegrableOn (fun s : ℝ => f s * L ((s : ℂ) + Complex.I * u)) K at hi₂
  rw [← integral_add hi₁ hi₂]
  apply integral_congr_ae
  exact Eventually.of_forall fun s => by ring

theorem exists_finitePair_strip_bounded_real_boundary_estimate
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {r : ℝ}
    (hr : 0 < r) (hcut : ∀ v ∈ Icc (0 : ℝ) r, χ v = 1) (hχtop : χ 1 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ U : ℝ, 0 < U → U ≤ 1 → ∀ q : ℕ, 1 ≤ q → q ≤ 2 →
        ∀ x y : ℝ, x ≤ y → x ∉ tsupport f → y ∉ tsupport f →
          ∀ B : ℝ, 0 ≤ B → ∀ L : ℂ → ℂ,
            (∀ s ∈ Icc x y, ∀ u ∈ Ioc (0 : ℝ) U,
              DifferentiableAt ℂ L ((s : ℂ) + u * Complex.I)) →
            (∀ u ∈ Ioc (0 : ℝ) U, ∀ s ∈ Icc x y,
              ‖L ((s : ℂ) + Complex.I * u)‖ ≤ B * u⁻¹ ^ q) →
              ∀ M : ℝ, 0 ≤ M →
                (∀ᶠ u : ℝ in 𝓝[>] 0, ∀ s ∈ Icc x y,
                  ‖L ((s : ℂ) + Complex.I * u)‖ ≤ M) →
                ∀ l : ℝ → ℂ,
                  (∀ᵐ s : ℝ ∂volume.restrict (Icc x y),
                    Tendsto (fun u : ℝ => L ((s : ℂ) + Complex.I * u))
                      (𝓝[>] 0) (𝓝 (l s))) →
                    ‖∫ s in Icc x y, f s * l s‖ ≤ C * B * U⁻¹ ^ q *
                      scaledDensityDerivativeCost f 2 U := by
  obtain ⟨C, hC, he⟩ := exists_finitePair_strip_complex_boundary_estimate hχ hr hcut hχtop
  refine ⟨C, hC, ?_⟩
  intro f hf hc U hU hU1 q hq1 hq2 x y hxy hleft hright B hB L hLd hLb M hM hbound l hlim
  have hsmall : ∀ᶠ u : ℝ in 𝓝[>] 0, u ∈ Ioc (0 : ℝ) U := by
    filter_upwards [self_mem_nhdsWithin,
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hU)] with u hu ht
    exact ⟨hu, ht.le⟩
  have hLc : ∀ᶠ u : ℝ in 𝓝[>] 0,
      ContinuousOn (fun s : ℝ => L ((s : ℂ) + Complex.I * u)) (Icc x y) := by
    filter_upwards [hsmall] with u hu
    intro s hs
    have hd := (hLd s hs u hu).continuousAt
    rw [mul_comm (u : ℂ) Complex.I] at hd
    have hγ : Continuous (fun t : ℝ => (t : ℂ) + Complex.I * u) := by fun_prop
    exact (hd.comp (f := fun t : ℝ => (t : ℂ) + Complex.I * u)
      hγ.continuousAt).continuousWithinAt
  apply he f hf hc U hU hU1 q hq1 hq2 x y hxy hleft hright B hB L hLd
    (fun u hu s hs => by simpa only [mul_comm Complex.I] using hLb u hu s hs)
  exact tendsto_complex_almostAnalytic_density_bounded_boundary hf isCompact_Icc hU hr hM
    2 hcut hLc hbound hlim

end HighDimensionalNeumannPolya
