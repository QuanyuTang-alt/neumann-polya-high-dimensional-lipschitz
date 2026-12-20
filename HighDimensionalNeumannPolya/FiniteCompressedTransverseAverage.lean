module

public import HighDimensionalNeumannPolya.FiniteCompressedSignedPair
public import Mathlib.MeasureTheory.Integral.Prod

/-!
Transverse integration of the actual signed compression estimates.
The strip constants precede the transverse parameter space, its measure,
all Hilbert spaces and all dimensions. The cost is the integral of the
height-weighted line derivative cost, with no dimension factor.
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff InnerProductSpace

namespace HighDimensionalNeumannPolya

theorem integral_transverse_norm_le
    {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    {G : Z × ℝ → ℂ} {x y : ℝ} {b : Z → ℝ}
    (hG : Integrable G (μ.prod (volume.restrict (Icc x y))))
    (hb : Integrable b μ)
    (hle : ∀ᵐ t ∂μ, ‖∫ s in Icc x y, G (t, s)‖ ≤ b t) :
    ‖∫ t, (∫ s in Icc x y, G (t, s)) ∂μ‖ ≤ ∫ t, b t ∂μ :=
  (norm_integral_le_integral_norm _).trans
    (integral_mono_ae hG.integral_prod_left.norm hb hle)

theorem exists_finiteCompressedSignedTrace_transverse_average
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {r : ℝ}
    (hr : 0 < r) (hcut : ∀ v ∈ Icc (0 : ℝ) r, χ v = 1) (hχtop : χ 1 = 0) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (Z H K : Type*) [MeasurableSpace Z]
        [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        [FiniteDimensional ℂ H] [FiniteDimensional ℂ K],
        ∀ (μ : Measure Z) (A : Z → ℂ → H →L[ℂ] H) (C : K →L[ℂ] H)
          (a σ κ h x y : ℝ) (f : Z → ℝ → ℂ),
          0 ≤ a → |σ| = 1 → 0 < κ → 0 < h → h ≤ 1 → x ≤ y →
          (∀ t, ContDiff ℝ ∞ (f t)) → (∀ t, HasCompactSupport (f t)) →
          (∀ t, x ∉ tsupport (f t)) → (∀ t, y ∉ tsupport (f t)) →
          (∀ t s, s ∈ Icc x y → AnalyticAt ℂ (A t) (s : ℂ)) →
          (∀ t s, s ∈ Icc x y → IsSelfAdjoint (A t (s : ℂ))) →
          (∀ t u, u ∈ Ioc (0 : ℝ) h → ∀ s ∈ Icc x y,
            DifferentiableAt ℂ (A t) ((s : ℂ) + Complex.I * u)) →
          (∀ t u, u ∈ Ioc (0 : ℝ) h → ∀ s ∈ Icc x y, ∀ v,
            κ * u * ‖v‖ ^ 2 ≤ σ * (⟪v, A t ((s : ℂ) + Complex.I * u) v⟫_ℂ).im) →
          Integrable (fun p : Z × ℝ =>
            f p.1 p.2 * finiteCompressedSignedTrace (A p.1) C a σ (p.2 : ℂ))
            (μ.prod (volume.restrict (Icc x y))) →
          Integrable (fun t => scaledDensityDerivativeCost (f t) 2 h) μ →
          ‖∫ t, (∫ s in Icc x y,
              f t s * finiteCompressedSignedTrace (A t) C a σ (s : ℂ)) ∂μ‖ ≤
            C₀ * (κ * h)⁻¹ * a * hilbertSchmidtNorm C ^ 2 *
              ∫ t, scaledDensityDerivativeCost (f t) 2 h ∂μ := by
  obtain ⟨C₀, hC₀, he⟩ := exists_finiteCompressedSignedTrace_line_average hχ hr hcut hχtop
  refine ⟨C₀, hC₀, ?_⟩
  intro Z H K _ _ _ _ _ _ _ _ _ μ A C a σ κ h x y f ha hσ hκ hh hh1 hxy
    hf hc hleft hright hAa hAr hAd hAc hG hcost
  have hbound : ∀ᵐ t ∂μ, ‖∫ s in Icc x y,
      f t s * finiteCompressedSignedTrace (A t) C a σ (s : ℂ)‖ ≤
      C₀ * (κ * h)⁻¹ * a * hilbertSchmidtNorm C ^ 2 *
        scaledDensityDerivativeCost (f t) 2 h := Eventually.of_forall fun t =>
    he H K (A t) C a σ κ h ha hσ hκ hh hh1 (f t) (hf t) (hc t) x y hxy
      (hleft t) (hright t) (hAa t) (hAr t) (hAd t) (hAc t)
  exact (integral_transverse_norm_le μ hG
    (hcost.const_mul (C₀ * (κ * h)⁻¹ * a * hilbertSchmidtNorm C ^ 2)) hbound).trans_eq
      (integral_const_mul _ _)

theorem exists_finiteCompressedSignedPairTrace_transverse_average
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {r : ℝ}
    (hr : 0 < r) (hcut : ∀ v ∈ Icc (0 : ℝ) r, χ v = 1) (hχtop : χ 1 = 0) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (Z H₁ H₂ K₁ K₂ : Type*) [MeasurableSpace Z]
        [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
        [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
        [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
        [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
        [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂]
        [FiniteDimensional ℂ K₁] [FiniteDimensional ℂ K₂],
        ∀ (μ : Measure Z) (A₁ : Z → ℂ → H₁ →L[ℂ] H₁)
          (A₂ : Z → ℂ → H₂ →L[ℂ] H₂) (C₁ : K₁ →L[ℂ] H₁)
          (C₂ : K₂ →L[ℂ] H₂) (U : K₂ →L[ℂ] K₁)
          (a σ₁ σ₂ κ h x y : ℝ) (f : Z → ℝ → ℂ),
          0 ≤ a → |σ₁| = 1 → |σ₂| = 1 → 0 < κ → 0 < h → h ≤ 1 → x ≤ y →
          (∀ t, ContDiff ℝ ∞ (f t)) → (∀ t, HasCompactSupport (f t)) →
          (∀ t, x ∉ tsupport (f t)) → (∀ t, y ∉ tsupport (f t)) →
          (∀ t s, s ∈ Icc x y → AnalyticAt ℂ (A₁ t) (s : ℂ)) →
          (∀ t s, s ∈ Icc x y → AnalyticAt ℂ (A₂ t) (s : ℂ)) →
          (∀ t s, s ∈ Icc x y → IsSelfAdjoint (A₁ t (s : ℂ))) →
          (∀ t s, s ∈ Icc x y → IsSelfAdjoint (A₂ t (s : ℂ))) →
          (∀ t u, u ∈ Ioc (0 : ℝ) h → ∀ s ∈ Icc x y,
            DifferentiableAt ℂ (A₁ t) ((s : ℂ) + Complex.I * u)) →
          (∀ t u, u ∈ Ioc (0 : ℝ) h → ∀ s ∈ Icc x y,
            DifferentiableAt ℂ (A₂ t) ((s : ℂ) + Complex.I * u)) →
          (∀ t u, u ∈ Ioc (0 : ℝ) h → ∀ s ∈ Icc x y, ∀ v,
            κ * u * ‖v‖ ^ 2 ≤ σ₁ * (⟪v, A₁ t ((s : ℂ) + Complex.I * u) v⟫_ℂ).im) →
          (∀ t u, u ∈ Ioc (0 : ℝ) h → ∀ s ∈ Icc x y, ∀ v,
            κ * u * ‖v‖ ^ 2 ≤ σ₂ * (⟪v, A₂ t ((s : ℂ) + Complex.I * u) v⟫_ℂ).im) →
          Integrable (fun p : Z × ℝ => f p.1 p.2 *
            finiteCompressedSignedPairTrace (A₁ p.1) (A₂ p.1) C₁ C₂ U a σ₁ σ₂ (p.2 : ℂ))
              (μ.prod (volume.restrict (Icc x y))) →
          Integrable (fun t => scaledDensityDerivativeCost (f t) 2 h) μ →
          ‖∫ t, (∫ s in Icc x y, f t s *
              finiteCompressedSignedPairTrace (A₁ t) (A₂ t) C₁ C₂ U a σ₁ σ₂ (s : ℂ)) ∂μ‖ ≤
            C₀ * (κ * h)⁻¹ ^ 2 * a ^ 2 * hilbertSchmidtNorm (columnInteraction C₁ U C₂) ^ 2 *
              ∫ t, scaledDensityDerivativeCost (f t) 2 h ∂μ := by
  obtain ⟨C₀, hC₀, he⟩ := exists_finiteCompressedSignedPairTrace_line_average hχ hr hcut hχtop
  refine ⟨C₀, hC₀, ?_⟩
  intro Z H₁ H₂ K₁ K₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ A₁ A₂ C₁ C₂ U
    a σ₁ σ₂ κ h x y f ha hσ₁ hσ₂ hκ hh hh1 hxy hf hc hleft hright hAa₁ hAa₂
    hAr₁ hAr₂ hAd₁ hAd₂ hAc₁ hAc₂ hG hcost
  have hbound : ∀ᵐ t ∂μ, ‖∫ s in Icc x y, f t s *
      finiteCompressedSignedPairTrace (A₁ t) (A₂ t) C₁ C₂ U a σ₁ σ₂ (s : ℂ)‖ ≤
      C₀ * (κ * h)⁻¹ ^ 2 * a ^ 2 * hilbertSchmidtNorm (columnInteraction C₁ U C₂) ^ 2 *
        scaledDensityDerivativeCost (f t) 2 h := Eventually.of_forall fun t =>
    he H₁ H₂ K₁ K₂ (A₁ t) (A₂ t) C₁ C₂ U a σ₁ σ₂ κ h ha hσ₁ hσ₂ hκ hh hh1
      (f t) (hf t) (hc t) x y hxy (hleft t) (hright t) (hAa₁ t) (hAa₂ t) (hAr₁ t)
        (hAr₂ t) (hAd₁ t) (hAd₂ t) (hAc₁ t) (hAc₂ t)
  exact (integral_transverse_norm_le μ hG
    (hcost.const_mul (C₀ * (κ * h)⁻¹ ^ 2 * a ^ 2 *
      hilbertSchmidtNorm (columnInteraction C₁ U C₂) ^ 2)) hbound).trans_eq
        (integral_const_mul _ _)

end HighDimensionalNeumannPolya
