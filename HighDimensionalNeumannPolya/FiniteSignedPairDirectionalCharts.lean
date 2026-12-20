module

public import HighDimensionalNeumannPolya.FiniteSignedDirectionalCharts

/-!
Directional charts for a prescribed pair of signs. Both analytic block
families share the density and strip data in each chart; another sign
assignment may have entirely different charts.
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff InnerProductSpace

namespace HighDimensionalNeumannPolya

variable (H₁ H₂ : Type*)
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

structure FiniteSignedPairAnalyticLine (σ₁ σ₂ : ℝ) extends FiniteSignedAnalyticLine H₁ σ₁ where
  operator₂ : ℂ → H₂ →L[ℂ] H₂
  analytic_real₂ : ∀ s ∈ Icc left right, AnalyticAt ℂ operator₂ (s : ℂ)
  selfAdjoint_real₂ : ∀ s ∈ Icc left right, IsSelfAdjoint (operator₂ (s : ℂ))
  differentiable_strip₂ : ∀ u ∈ Ioc (0 : ℝ) height, ∀ s ∈ Icc left right,
    DifferentiableAt ℂ operator₂ ((s : ℂ) + Complex.I * u)
  signed_coercivity₂ : ∀ u ∈ Ioc (0 : ℝ) height, ∀ s ∈ Icc left right, ∀ v,
    κ * u * ‖v‖ ^ 2 ≤ σ₂ * (⟪v, operator₂ ((s : ℂ) + Complex.I * u) v⟫_ℂ).im

theorem exists_finiteCompressedSignedPairTrace_directional_chart_average
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {r : ℝ}
    (hr : 0 < r) (hcut : ∀ v ∈ Icc (0 : ℝ) r, χ v = 1) (hχtop : χ 1 = 0) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (P Z H₁ H₂ K₁ K₂ : Type*) [MeasurableSpace P] [MeasurableSpace Z]
        [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
        [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
        [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
        [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
        [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂]
        [FiniteDimensional ℂ K₁] [FiniteDimensional ℂ K₂],
        ∀ (μ : Measure P) (ν : Measure Z) [SFinite ν] (e : Z × ℝ ≃ᵐ P),
          MeasurePreserving e (ν.prod volume) μ →
          ∀ (A₁ : P → H₁ →L[ℂ] H₁) (A₂ : P → H₂ →L[ℂ] H₂) (ρ : P → ℂ)
            (C₁ : K₁ →L[ℂ] H₁) (C₂ : K₂ →L[ℂ] H₂) (U : K₂ →L[ℂ] K₁)
            (a σ₁ σ₂ : ℝ), 0 ≤ a → |σ₁| = 1 → |σ₂| = 1 →
            ∀ L : Z → FiniteSignedPairAnalyticLine H₁ H₂ σ₁ σ₂,
              (∀ t (s : ℝ), (L t).operator (s : ℂ) = A₁ (e (t, s))) →
              (∀ t (s : ℝ), (L t).operator₂ (s : ℂ) = A₂ (e (t, s))) →
              (∀ t s, (L t).density s = ρ (e (t, s))) →
              Integrable (fun p : Z × ℝ => ρ (e p) * operatorTrace
                ((signedDampedResolvent (compressedResolvent (A₁ (e p)) C₁) a σ₁).comp
                  (U.comp ((signedDampedResolvent (compressedResolvent (A₂ (e p)) C₂)
                    a σ₂).comp U.adjoint)))) (ν.prod volume) →
              Integrable (fun t => (L t).toFiniteSignedAnalyticLine.cost 2) ν →
              ‖∫ p, ρ p * operatorTrace
                ((signedDampedResolvent (compressedResolvent (A₁ p) C₁) a σ₁).comp
                  (U.comp ((signedDampedResolvent (compressedResolvent (A₂ p) C₂)
                    a σ₂).comp U.adjoint))) ∂μ‖ ≤
                C₀ * a ^ 2 * hilbertSchmidtNorm (columnInteraction C₁ U C₂) ^ 2 *
                  ∫ t, (L t).toFiniteSignedAnalyticLine.cost 2 ∂ν := by
  obtain ⟨C₀, hC₀, hline⟩ := exists_finiteCompressedSignedPairTrace_line_average
    hχ hr hcut hχtop
  refine ⟨C₀, hC₀, ?_⟩
  intro P Z H₁ H₂ K₁ K₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ ν _ e he
    A₁ A₂ ρ C₁ C₂ U a σ₁ σ₂ ha hσ₁ hσ₂ L hA₁ hA₂ hρ hG hcost
  have hbound : ∀ᵐ t ∂ν, ‖∫ s : ℝ, ρ (e (t, s)) * operatorTrace
      ((signedDampedResolvent (compressedResolvent (A₁ (e (t, s))) C₁) a σ₁).comp
        (U.comp ((signedDampedResolvent (compressedResolvent (A₂ (e (t, s))) C₂)
          a σ₂).comp U.adjoint)))‖ ≤
      C₀ * a ^ 2 * hilbertSchmidtNorm (columnInteraction C₁ U C₂) ^ 2 *
        (L t).toFiniteSignedAnalyticLine.cost 2 := by
    apply Eventually.of_forall
    intro t
    simp_rw [← hA₁ t, ← hA₂ t, ← hρ t]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Icc (L t).left (L t).right) (fun s hs => by
        rw [(L t).density_zero_off_interval s hs, zero_mul])]
    exact (hline H₁ H₂ K₁ K₂ (L t).operator (L t).operator₂ C₁ C₂ U a σ₁ σ₂
      (L t).κ (L t).height ha hσ₁ hσ₂ (L t).κ_pos (L t).height_pos (L t).height_le_one
      (L t).density (L t).density_smooth (L t).density_compact (L t).left (L t).right
      (L t).left_le_right (L t).left_off_support (L t).right_off_support
      (L t).analytic_real (L t).analytic_real₂ (L t).selfAdjoint_real (L t).selfAdjoint_real₂
      (L t).differentiable_strip (L t).differentiable_strip₂
      (L t).signed_coercivity (L t).signed_coercivity₂).trans_eq
        (by simp only [FiniteSignedAnalyticLine.cost]; ring)
  exact (integral_directional_chart_norm_le μ ν e he hG
    (hcost.const_mul (C₀ * a ^ 2 * hilbertSchmidtNorm (columnInteraction C₁ U C₂) ^ 2))
      hbound).trans_eq (integral_const_mul _ _)

end HighDimensionalNeumannPolya
