module

public import HighDimensionalNeumannPolya.UniformDensityDerivativeBudget
public import HighDimensionalNeumannPolya.AlmostAnalyticTwoBoundaryEstimate

/-!
Boundary estimates uniform over smooth compact densities under a finite
derivative L1 budget. The cutoff constant is selected before the density,
its budget, its support and either actual boundary limit.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HighDimensionalNeumannPolya

theorem exists_uniform_density_boundary_bound
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {R : ℝ}
    (hR : 0 < R) (hcut : ∀ v ∈ Icc (0 : ℝ) R, χ v = 1)
    (hχtop : χ 1 = 0) (N q : ℕ) (hq : q ≤ N) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ →
        ∀ D : ℝ, 0 ≤ D →
          (∀ a : ℕ, a ≤ N + 1 →
            densityDerivativeL1 (fun s => (ρ s : ℂ)) a ≤ D) →
          ∀ U ∈ Ioc (0 : ℝ) 1,
            ∀ x y : ℝ, x ≤ y → x ∉ tsupport ρ → y ∉ tsupport ρ →
              ∀ B : ℝ, 0 ≤ B → ∀ L : ℂ → ℂ,
                (∀ s ∈ Icc x y, ∀ u ∈ Ioc (0 : ℝ) U,
                  DifferentiableAt ℂ L ((s : ℂ) + Complex.I * u)) →
                (∀ u ∈ Ioc (0 : ℝ) U, ∀ s ∈ Icc x y,
                  ‖L ((s : ℂ) + Complex.I * u)‖ ≤ B * u⁻¹ ^ q) →
                ∀ A : ℝ,
                  Tendsto (fun u : ℝ => ∫ s in Icc x y,
                    (realDensityAlmostAnalyticExtension ρ χ N U
                      ((s : ℂ) + Complex.I * u) * L ((s : ℂ) + Complex.I * u)).im)
                    (𝓝[>] 0) (𝓝 A) →
                  |A| ≤ B * C * D * (U ^ (N + 1))⁻¹ *
                    (U ^ (N - q + 1) / ((N - q : ℕ) + 1 : ℝ)) := by
  obtain ⟨C, hC, hanti⟩ := exists_uniform_density_anti_height_bound hχ hR hcut N
  refine ⟨C, hC, ?_⟩
  intro ρ hρ hc D hD hder U hU x y hxy hleft hright B hB L hL hnorm A hlim
  have hf : ContDiff ℝ ∞ (fun s => (ρ s : ℂ)) := Complex.ofRealCLM.contDiff.comp hρ
  have he := almostAnalytic_density_boundary_bound_of_anti hρ hc hχ hχtop
    (mul_nonneg hC.le hD) hB hU.1 hxy hleft hright N q hq
    (hanti _ hf (compactSupport_real_to_complex hc) D hD hder U hU)
    (fun s hs u hu => by simpa only [mul_comm Complex.I] using hL s hs u hu)
    (fun u hu s hs => by simpa only [mul_comm Complex.I] using hnorm u hu s hs)
    hlim
  exact he.trans_eq (by ring)

theorem exists_uniform_density_twoBoundary_bound
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {R : ℝ}
    (hR : 0 < R) (hcut : ∀ v ∈ Icc (0 : ℝ) R, χ v = 1)
    (hχtop : χ 1 = 0) (N q : ℕ) (hq : q ≤ N) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ →
        ∀ D : ℝ, 0 ≤ D →
          (∀ a : ℕ, a ≤ N + 1 →
            densityDerivativeL1 (fun s => (ρ s : ℂ)) a ≤ D) →
          ∀ U ∈ Ioc (0 : ℝ) 1,
            ∀ x y : ℝ, x ≤ y → x ∉ tsupport ρ → y ∉ tsupport ρ →
              ∀ B : ℝ, 0 ≤ B → ∀ L₁ L₂ : ℂ → ℂ,
                (∀ s ∈ Icc x y, ∀ u ∈ Ioc (0 : ℝ) U,
                  DifferentiableAt ℂ L₁ ((s : ℂ) + Complex.I * u)) →
                (∀ s ∈ Icc x y, ∀ u ∈ Ioc (0 : ℝ) U,
                  DifferentiableAt ℂ L₂ ((s : ℂ) + Complex.I * u)) →
                (∀ u ∈ Ioc (0 : ℝ) U, ∀ s ∈ Icc x y,
                  ‖L₁ ((s : ℂ) + Complex.I * u) -
                    L₂ ((s : ℂ) + Complex.I * u)‖ ≤ B * u⁻¹ ^ q) →
                ∀ A₁ A₂ : ℝ,
                  Tendsto (fun u : ℝ => ∫ s in Icc x y,
                    (realDensityAlmostAnalyticExtension ρ χ N U
                      ((s : ℂ) + Complex.I * u) * L₁ ((s : ℂ) + Complex.I * u)).im)
                    (𝓝[>] 0) (𝓝 A₁) →
                  Tendsto (fun u : ℝ => ∫ s in Icc x y,
                    (realDensityAlmostAnalyticExtension ρ χ N U
                      ((s : ℂ) + Complex.I * u) * L₂ ((s : ℂ) + Complex.I * u)).im)
                    (𝓝[>] 0) (𝓝 A₂) →
                  |A₁ - A₂| ≤ B * C * D * (U ^ (N + 1))⁻¹ *
                    (U ^ (N - q + 1) / ((N - q : ℕ) + 1 : ℝ)) := by
  obtain ⟨C, hC, hbnd⟩ := exists_uniform_density_boundary_bound hχ hR hcut hχtop N q hq
  refine ⟨C, hC, ?_⟩
  intro ρ hρ hc D hD hder U hU x y hxy hleft hright B hB
    L₁ L₂ h₁ h₂ hnorm A₁ A₂ hlim₁ hlim₂
  apply hbnd ρ hρ hc D hD hder U hU x y hxy hleft hright B hB
    (fun z => L₁ z - L₂ z)
  · intro s hs u hu
    exact (h₁ s hs u hu).sub (h₂ s hs u hu)
  · exact hnorm
  · exact tendsto_im_almostAnalyticExtension_sub hρ hχ isCompact_Icc hU.1 N
      h₁ h₂ hlim₁ hlim₂

end HighDimensionalNeumannPolya
