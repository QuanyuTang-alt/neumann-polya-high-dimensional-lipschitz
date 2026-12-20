module

public import HighDimensionalNeumannPolya.AlmostAnalyticBoundaryEstimate

/-!
The difference of two actual density boundary limits is the boundary
limit of the logarithmic difference. All subtraction and integrability
steps are discharged before applying the same Cauchy--Green estimate.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HighDimensionalNeumannPolya

theorem tendsto_im_almostAnalyticExtension_sub
    {ρ χ : ℝ → ℝ} {L₁ L₂ : ℂ → ℂ} {K : Set ℝ} {U A₁ A₂ : ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hχ : ContDiff ℝ ∞ χ) (hK : IsCompact K)
    (hU : 0 < U) (N : ℕ)
    (h₁ : ∀ s ∈ K, ∀ u ∈ Ioc (0 : ℝ) U,
      DifferentiableAt ℂ L₁ ((s : ℂ) + Complex.I * u))
    (h₂ : ∀ s ∈ K, ∀ u ∈ Ioc (0 : ℝ) U,
      DifferentiableAt ℂ L₂ ((s : ℂ) + Complex.I * u))
    (hlim₁ : Tendsto (fun u : ℝ => ∫ s in K,
      (realDensityAlmostAnalyticExtension ρ χ N U ((s : ℂ) + Complex.I * u) *
        L₁ ((s : ℂ) + Complex.I * u)).im) (𝓝[>] 0) (𝓝 A₁))
    (hlim₂ : Tendsto (fun u : ℝ => ∫ s in K,
      (realDensityAlmostAnalyticExtension ρ χ N U ((s : ℂ) + Complex.I * u) *
        L₂ ((s : ℂ) + Complex.I * u)).im) (𝓝[>] 0) (𝓝 A₂)) :
    Tendsto (fun u : ℝ => ∫ s in K,
      (realDensityAlmostAnalyticExtension ρ χ N U ((s : ℂ) + Complex.I * u) *
        (L₁ ((s : ℂ) + Complex.I * u) - L₂ ((s : ℂ) + Complex.I * u))).im)
          (𝓝[>] 0) (𝓝 (A₁ - A₂)) := by
  have hf : ContDiff ℝ ∞ (fun s => (ρ s : ℂ)) := Complex.ofRealCLM.contDiff.comp hρ
  have hsmall : ∀ᶠ u : ℝ in 𝓝[>] 0, u ≤ U :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds hU)).mono fun _ h => h.le
  apply (hlim₁.sub hlim₂).congr'
  filter_upwards [hsmall, self_mem_nhdsWithin] with u hu hupos
  have hmap : Continuous (fun s : ℝ => (s : ℂ) + Complex.I * u) := by fun_prop
  have hφ : Continuous (fun s : ℝ =>
      realDensityAlmostAnalyticExtension ρ χ N U ((s : ℂ) + Complex.I * u)) :=
    (almostAnalyticExtension_contDiff hf hχ N U).continuous.comp hmap
  have hi : ∀ L : ℂ → ℂ,
      (∀ s ∈ K, DifferentiableAt ℂ L ((s : ℂ) + Complex.I * u)) →
        IntegrableOn (fun s : ℝ =>
          (realDensityAlmostAnalyticExtension ρ χ N U ((s : ℂ) + Complex.I * u) *
            L ((s : ℂ) + Complex.I * u)).im) K := by
    intro L hL
    have hLc : ContinuousOn (fun s : ℝ => L ((s : ℂ) + Complex.I * u)) K := by
      intro s hs
      exact ((hL s hs).continuousAt.comp
        (f := fun s : ℝ => (s : ℂ) + Complex.I * u) hmap.continuousAt).continuousWithinAt
    exact (Complex.continuous_im.comp_continuousOn
      (hφ.continuousOn.mul hLc)).integrableOn_compact hK
  rw [← integral_sub (hi L₁ (fun s hs => h₁ s hs u ⟨hupos, hu⟩))
    (hi L₂ (fun s hs => h₂ s hs u ⟨hupos, hu⟩))]
  apply integral_congr_ae
  exact Eventually.of_forall fun s => by
    simp only [mul_sub, Complex.sub_im]

theorem exists_almostAnalytic_density_twoBoundary_bound
    {ρ χ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (hχ : ContDiff ℝ ∞ χ)
    {R : ℝ} (hR : 0 < R) (hcut : ∀ v ∈ Icc (0 : ℝ) R, χ v = 1)
    (hχtop : χ 1 = 0) (N q : ℕ) (hq : q ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ U ∈ Ioc (0 : ℝ) 1,
      ∀ x y : ℝ, x ≤ y → x ∉ tsupport ρ → y ∉ tsupport ρ →
        ∀ B : ℝ, 0 ≤ B → ∀ L₁ L₂ : ℂ → ℂ,
          (∀ s ∈ Icc x y, ∀ u ∈ Ioc (0 : ℝ) U,
            DifferentiableAt ℂ L₁ ((s : ℂ) + Complex.I * u)) →
          (∀ s ∈ Icc x y, ∀ u ∈ Ioc (0 : ℝ) U,
            DifferentiableAt ℂ L₂ ((s : ℂ) + Complex.I * u)) →
          (∀ u ∈ Ioc (0 : ℝ) U, ∀ s ∈ Icc x y,
            ‖L₁ ((s : ℂ) + Complex.I * u) - L₂ ((s : ℂ) + Complex.I * u)‖ ≤ B * u⁻¹ ^ q) →
          ∀ A₁ A₂ : ℝ,
            Tendsto (fun u : ℝ => ∫ s in Icc x y,
              (realDensityAlmostAnalyticExtension ρ χ N U ((s : ℂ) + Complex.I * u) *
                L₁ ((s : ℂ) + Complex.I * u)).im) (𝓝[>] 0) (𝓝 A₁) →
            Tendsto (fun u : ℝ => ∫ s in Icc x y,
              (realDensityAlmostAnalyticExtension ρ χ N U ((s : ℂ) + Complex.I * u) *
                L₂ ((s : ℂ) + Complex.I * u)).im) (𝓝[>] 0) (𝓝 A₂) →
            |A₁ - A₂| ≤ B * C * (U ^ (N + 1))⁻¹ *
              (U ^ (N - q + 1) / ((N - q : ℕ) + 1 : ℝ)) := by
  obtain ⟨C, hC, hbnd⟩ :=
    exists_almostAnalytic_density_boundary_bound hρ hc hχ hR hcut hχtop N q hq
  refine ⟨C, hC, ?_⟩
  intro U hU x y hxy hleft hright B hB L₁ L₂ h₁ h₂ hnorm A₁ A₂ hlim₁ hlim₂
  apply hbnd U hU x y hxy hleft hright B hB (fun z => L₁ z - L₂ z)
  · intro s hs u hu
    have h : DifferentiableAt ℂ (fun z => L₁ z - L₂ z)
        ((s : ℂ) + Complex.I * u) := (h₁ s hs u hu).sub (h₂ s hs u hu)
    simpa only [mul_comm Complex.I] using h
  · intro u hu s hs
    simpa only [mul_comm Complex.I] using hnorm u hu s hs
  · exact tendsto_im_almostAnalyticExtension_sub hρ hχ isCompact_Icc hU.1 N h₁ h₂ hlim₁ hlim₂

end HighDimensionalNeumannPolya
