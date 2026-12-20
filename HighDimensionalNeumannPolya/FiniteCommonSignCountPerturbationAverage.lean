module

public import HighDimensionalNeumannPolya.FiniteCommonSignEndpointCountAverage
public import HighDimensionalNeumannPolya.FiniteNegativeCountAverageBracket

/-!
The actual common-sign finite matrix perturbation bound on an averaging
line. This bounds the average of the pointwise absolute count difference.
All logarithmic boundary, exceptional set, measurability, integrability
and modulus comparison premises are discharged from the signed analytic
denominator. The constant precedes the Hilbert space and its dimension.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace NNReal ContDiff

namespace HighDimensionalNeumannPolya

theorem exists_finiteMatrix_commonSign_count_perturbation_average
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {R : ℝ} (hR : 0 < R)
    (hcut : ∀ v ∈ Icc (0 : ℝ) R, χ v = 1) (hχtop : χ 1 = 0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        [CompleteSpace H] [FiniteDimensional ℂ H],
        ∀ (V : ℂ → H →L[ℂ] H) (X : H →L[ℂ] H), IsSelfAdjoint X →
          ∀ Y : TraceOperator H H, IsSelfAdjoint Y.operator →
            ∀ Λ κ U σ : ℝ, 0 < Λ → 0 < κ → 0 < U → U ≤ 1 → |σ| = 1 →
              ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ →
                ∀ x y : ℝ, x ≤ y → x ∉ tsupport ρ → y ∉ tsupport ρ →
                  (∀ s ∈ Icc x y, 0 ≤ ρ s) →
                  (∀ s ∈ Icc x y, AnalyticAt ℂ V (s : ℂ)) →
                  (∀ s ∈ Icc x y, ∀ᶠ t : ℝ in 𝓝 s, IsSelfAdjoint (V (t : ℂ))) →
                  (∀ u ∈ Ioc (0 : ℝ) U, ∀ s ∈ Icc x y,
                    DifferentiableAt ℂ V ((s : ℂ) + Complex.I * u)) →
                  (∀ u ∈ Ioc (0 : ℝ) U, ∀ s ∈ Icc x y, ∀ v,
                    κ * u * ‖v‖ ^ 2 ≤ σ * (⟪v, V ((s : ℂ) + Complex.I * u) v⟫_ℂ).im) →
                    (∫ s in Icc x y, ρ s *
                      |(finiteMatrixNegativeCount
                          ((Λ : ℂ) • V (s : ℂ) - X - Y.operator) : ℝ) -
                        finiteMatrixNegativeCount ((Λ : ℂ) • V (s : ℂ) - X)|) ≤
                      C * (Λ * κ * U)⁻¹ * ‖Y‖ *
                        scaledDensityDerivativeCost (fun s => (ρ s : ℂ)) 2 U := by
  obtain ⟨C, hC, he⟩ := exists_finiteMatrix_commonSign_endpoint_count_average
    hχ hR hcut hχtop
  refine ⟨C, hC, ?_⟩
  intro H _ _ _ _ V X hX Y hY Λ κ U σ hΛ hκ hU hU1 hσ ρ hρ hc x y
    hxy hleft hright hρpos hVa hVr hVd hVc
  let F := fun (B : H →L[ℂ] H) z => (Λ : ℂ) • V z - B
  have hFa (B : H →L[ℂ] H) : ∀ s ∈ Icc x y, AnalyticAt ℂ (F B) (s : ℂ) :=
    fun s hs => ((hVa s hs).const_smul (c := (Λ : ℂ))).sub analyticAt_const
  have hFr (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) :
      ∀ s ∈ Icc x y, ∀ᶠ t : ℝ in 𝓝 s, IsSelfAdjoint (F B (t : ℂ)) := by
    intro s hs
    exact (hVr s hs).mono fun t ht =>
      ((show IsSelfAdjoint (Λ : ℂ) by simp [isSelfAdjoint_iff]).smul ht).sub hB
  have hFd (B : H →L[ℂ] H) : ∀ u ∈ Ioc (0 : ℝ) U, ∀ s ∈ Icc x y,
      DifferentiableAt ℂ (F B) ((s : ℂ) + Complex.I * u) := by
    intro u hu s hs
    have hconst : DifferentiableAt ℂ (fun _ : ℂ => B)
        ((s : ℂ) + Complex.I * u) := differentiableAt_const _
    exact ((hVd u hu s hs).const_smul (Λ : ℂ)).sub hconst
  have hFc (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) :
      ∀ u ∈ Ioc (0 : ℝ) U, ∀ s ∈ Icc x y, ∃ c : ℝ≥0, 0 < c ∧
        ∀ v, (c : ℝ) * ‖v‖ ^ 2 ≤ σ * (⟪v, F B ((s : ℂ) + Complex.I * u) v⟫_ℂ).im := by
    intro u hu s hs
    refine ⟨⟨Λ * κ * u, mul_nonneg (mul_nonneg hΛ.le hκ.le) hu.1.le⟩,
      mul_pos (mul_pos hΛ hκ) hu.1, ?_⟩
    intro v
    change (Λ * κ * u) * ‖v‖ ^ 2 ≤ _
    have hh := mul_le_mul_of_nonneg_left (hVc u hu s hs v) hΛ.le
    simpa only [F, sub_apply, smul_apply, inner_sub_right, inner_smul_right, Complex.sub_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_add,
      selfAdjoint_inner_im_zero B hB v, sub_zero, add_zero, mul_left_comm, mul_assoc] using hh
  have hρi : IntegrableOn ρ (Icc x y) :=
    hρ.continuous.continuousOn.integrableOn_compact isCompact_Icc
  have hci (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) :
      IntegrableOn (fun s => ρ s * (finiteMatrixNegativeCount (F B (s : ℂ)) : ℝ))
        (Icc x y) :=
    integrable_density_finiteMatrixNegativeCount hρi
      (finiteMatrix_commonSign_negativeCount_aestronglyMeasurable isCompact_Icc
        (hFa B) (hFr B hB) hσ hU (hFd B) (hFc B hB))
  let M := operatorModulus Y.operator
  let YM := finiteMatrixTraceOperator M
  have hM : IsSelfAdjoint M := operatorModulus_selfAdjoint Y.operator
  have hYM : IsSelfAdjoint YM.operator := hM
  have hFadd (B : H →L[ℂ] H) (z : ℂ) : F (X + B) z = F X z - B := by
    dsimp only [F]
    abel
  have hFsub (B : H →L[ℂ] H) (z : ℂ) : F (X - B) z = F X z + B := by
    dsimp only [F]
    abel
  have hb := finiteMatrixNegativeCount_density_perturbation_bracket
    (A := fun s => F X (s : ℂ)) measurableSet_Icc
    (fun s hs => (hFr X hX s hs).self_of_nhds) hY hρpos
    (by simpa only [hFadd] using hci (X + Y.operator) (hX.add hY))
    (hci X hX)
    (by simpa only [hFadd] using hci (X + M) (hX.add hM))
    (by simpa only [hFsub] using hci (X - M) (hX.sub hM))
  have he' := he H V X hX YM hYM Λ κ U σ hΛ hκ hU hU1 hσ ρ hρ hc x y
    hxy hleft hright hVa hVr hVd hVc
  have hnorm : ‖YM‖ = ‖Y‖ := norm_finiteMatrixTraceOperator_modulus Y
  rw [hnorm] at he'
  exact hb.trans he'

end HighDimensionalNeumannPolya
