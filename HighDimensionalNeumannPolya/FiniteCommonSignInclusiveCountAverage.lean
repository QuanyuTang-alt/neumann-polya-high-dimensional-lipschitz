module

public import HighDimensionalNeumannPolya.FiniteCommonSignCountPerturbationAverage
public import HighDimensionalNeumannPolya.OriginalInclusiveCountEquality

/-!
Either finite negative count can independently include its zero
eigenspace. The actual signed analytic singular set is countable, so
the nonnegative density perturbation average is unchanged.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace NNReal ContDiff

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]

def finiteMatrixNegativeCountWithInclusion (inclusive : Bool) (A : H →L[ℂ] H) : ℕ :=
  Module.finrank ℂ (boundaryCountSubspace inclusive (-A))

omit [FiniteDimensional ℂ H] in
theorem finiteMatrixNegativeCountWithInclusion_eq_of_isUnit
    (inclusive : Bool) {A : H →L[ℂ] H} (hA : IsUnit A) :
    finiteMatrixNegativeCountWithInclusion inclusive A = finiteMatrixNegativeCount A := by
  cases inclusive
  · rfl
  · change Module.finrank ℂ (inclusivePositiveSpectralSubspace (-A)) = _
    rw [inclusivePositiveSpectralSubspace,
      continuousLinearMap_ker_eq_bot_of_isUnit _ hA.neg, sup_bot_eq]
    rfl

theorem finiteMatrix_commonSign_negativeCountWithInclusion_ae_eq
    (inclusive : Bool) {A : ℂ → H →L[ℂ] H} {K : Set ℝ} (hK : MeasurableSet K)
    (hA : ∀ s ∈ K, AnalyticAt ℂ A (s : ℂ))
    {σ h : ℝ} (hσ : |σ| = 1) (hh : 0 < h)
    (hcoer : ∀ u ∈ Ioc (0 : ℝ) h, ∀ s ∈ K, ∃ c : ℝ≥0, 0 < c ∧
      ∀ v, (c : ℝ) * ‖v‖ ^ 2 ≤ σ * (⟪v, A ((s : ℂ) + Complex.I * u) v⟫_ℂ).im) :
    (fun s : ℝ => finiteMatrixNegativeCountWithInclusion inclusive (A (s : ℂ))) =ᵐ[volume.restrict K]
      fun s => finiteMatrixNegativeCount (A (s : ℂ)) := by
  have hreg : ∀ᵐ s : ℝ ∂volume, s ∈ K → IsUnit (A (s : ℂ)) := by
    have he := (finiteMatrix_commonSign_real_exception_countable hA hσ hh hcoer).measure_zero volume
    simpa only [ae_iff, not_imp, not_not] using he
  filter_upwards [ae_restrict_of_ae hreg, self_mem_ae_restrict hK] with s hs hmem
  exact finiteMatrixNegativeCountWithInclusion_eq_of_isUnit inclusive (hs hmem)

theorem exists_finiteMatrix_commonSign_inclusive_count_perturbation_average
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
                  ∀ perturbedInclusive baseInclusive : Bool,
                    (∫ s in Icc x y, ρ s *
                      |(finiteMatrixNegativeCountWithInclusion perturbedInclusive
                          ((Λ : ℂ) • V (s : ℂ) - X - Y.operator) : ℝ) -
                        finiteMatrixNegativeCountWithInclusion baseInclusive
                          ((Λ : ℂ) • V (s : ℂ) - X)|) ≤
                      C * (Λ * κ * U)⁻¹ * ‖Y‖ *
                        scaledDensityDerivativeCost (fun s => (ρ s : ℂ)) 2 U := by
  obtain ⟨C, hC, he⟩ := exists_finiteMatrix_commonSign_count_perturbation_average
    hχ hR hcut hχtop
  refine ⟨C, hC, ?_⟩
  intro H _ _ _ _ V X hX Y hY Λ κ U σ hΛ hκ hU hU1 hσ ρ hρ hc x y
    hxy hleft hright hρpos hVa hVr hVd hVc qi bi
  have he' := he H V X hX Y hY Λ κ U σ hΛ hκ hU hU1 hσ ρ hρ hc x y
    hxy hleft hright hρpos hVa hVr hVd hVc
  let F := fun (B : H →L[ℂ] H) z => (Λ : ℂ) • V z - B
  have hFa (B : H →L[ℂ] H) : ∀ s ∈ Icc x y, AnalyticAt ℂ (F B) (s : ℂ) :=
    fun s hs => ((hVa s hs).const_smul (c := (Λ : ℂ))).sub analyticAt_const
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
  have hqid := finiteMatrix_commonSign_negativeCountWithInclusion_ae_eq qi measurableSet_Icc
    (hFa (X + Y.operator)) hσ hU (hFc (X + Y.operator) (hX.add hY))
  have hbid := finiteMatrix_commonSign_negativeCountWithInclusion_ae_eq bi measurableSet_Icc
    (hFa X) hσ hU (hFc X hX)
  have hFplus (z : ℂ) : F (X + Y.operator) z = (Λ : ℂ) • V z - X - Y.operator := by
    dsimp only [F]
    abel
  have hid : (∫ s in Icc x y, ρ s *
      |(finiteMatrixNegativeCountWithInclusion qi
          ((Λ : ℂ) • V (s : ℂ) - X - Y.operator) : ℝ) -
        finiteMatrixNegativeCountWithInclusion bi ((Λ : ℂ) • V (s : ℂ) - X)|) =
      ∫ s in Icc x y, ρ s *
        |(finiteMatrixNegativeCount ((Λ : ℂ) • V (s : ℂ) - X - Y.operator) : ℝ) -
          finiteMatrixNegativeCount ((Λ : ℂ) • V (s : ℂ) - X)| := by
    apply integral_congr_ae
    filter_upwards [hqid, hbid] with s hs ht
    rw [hFplus] at hs
    change finiteMatrixNegativeCountWithInclusion bi ((Λ : ℂ) • V (s : ℂ) - X) =
      finiteMatrixNegativeCount ((Λ : ℂ) • V (s : ℂ) - X) at ht
    rw [hs, ht]
  exact hid ▸ he'

end HighDimensionalNeumannPolya
