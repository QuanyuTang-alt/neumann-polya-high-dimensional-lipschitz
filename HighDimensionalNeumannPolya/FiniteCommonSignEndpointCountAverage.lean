module

public import HighDimensionalNeumannPolya.FiniteCommonSignMatrixDensityBoundary
public import HighDimensionalNeumannPolya.FinitePairStripEstimate

/-!
An actual endpoint negative-count average for a common signed finite
matrix denominator. Holomorphy, logarithmic growth, count boundary and
almost-analytic correction are discharged from the matrix hypotheses.
The constant is chosen before the Hilbert space and all matrix data.
This is the absolute difference of averages; the perturbation bracket
needed for an average of the pointwise absolute difference is separate.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace NNReal ContDiff

namespace HighDimensionalNeumannPolya

theorem exists_finiteMatrix_commonSign_endpoint_count_average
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
                  (∀ s ∈ Icc x y, AnalyticAt ℂ V (s : ℂ)) →
                  (∀ s ∈ Icc x y, ∀ᶠ t : ℝ in 𝓝 s, IsSelfAdjoint (V (t : ℂ))) →
                  (∀ u ∈ Ioc (0 : ℝ) U, ∀ s ∈ Icc x y,
                    DifferentiableAt ℂ V ((s : ℂ) + Complex.I * u)) →
                  (∀ u ∈ Ioc (0 : ℝ) U, ∀ s ∈ Icc x y, ∀ v,
                    κ * u * ‖v‖ ^ 2 ≤ σ * (⟪v, V ((s : ℂ) + Complex.I * u) v⟫_ℂ).im) →
                    |(∫ s in Icc x y, ρ s *
                        (finiteMatrixNegativeCount ((Λ : ℂ) • V (s : ℂ) - X - Y.operator) : ℝ)) -
                      ∫ s in Icc x y, ρ s *
                        (finiteMatrixNegativeCount ((Λ : ℂ) • V (s : ℂ) - X + Y.operator) : ℝ)| ≤
                      C * (Λ * κ * U)⁻¹ * ‖Y‖ *
                        scaledDensityDerivativeCost (fun s => (ρ s : ℂ)) 2 U := by
  obtain ⟨C, hC, he⟩ := exists_finitePair_strip_im_boundary_estimate hχ hR hcut hχtop
  refine ⟨2 * C / Real.pi, by positivity, ?_⟩
  intro H _ _ _ _ V X hX Y hY Λ κ U σ hΛ hκ hU hU1 hσ ρ hρ hc x y
    hxy hleft hright hVa hVr hVd hVc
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
    have he := mul_le_mul_of_nonneg_left (hVc u hu s hs v) hΛ.le
    simpa only [F, sub_apply, smul_apply, inner_sub_right, inner_smul_right, Complex.sub_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_add,
      selfAdjoint_inner_im_zero B hB v, sub_zero, add_zero, mul_left_comm, mul_assoc] using he
  let Q := fun z => finiteMatrixTraceLog (F (X + Y.operator) z)
  let P := fun z => finiteMatrixTraceLog (F (X - Y.operator) z)
  let L := fun z => Q z - P z
  have hFplus (z : ℂ) : F (X + Y.operator) z = (Λ : ℂ) • V z - X - Y.operator := by
    dsimp only [F]
    abel
  have hFminus (z : ℂ) : F (X - Y.operator) z = (Λ : ℂ) • V z - X + Y.operator := by
    dsimp only [F]
    abel
  have hQd : ∀ u ∈ Ioc (0 : ℝ) U, ∀ s ∈ Icc x y,
      DifferentiableAt ℂ Q ((s : ℂ) + Complex.I * u) := by
    intro u hu s hs
    obtain ⟨c, hc, he⟩ := hFc _ (hX.add hY) u hu s hs
    exact finiteMatrix_commonSign_traceLog_differentiable (hFd _ u hu s hs) hc hσ he
  have hPd : ∀ u ∈ Ioc (0 : ℝ) U, ∀ s ∈ Icc x y,
      DifferentiableAt ℂ P ((s : ℂ) + Complex.I * u) := by
    intro u hu s hs
    obtain ⟨c, hc, he⟩ := hFc _ (hX.sub hY) u hu s hs
    exact finiteMatrix_commonSign_traceLog_differentiable (hFd _ u hu s hs) hc hσ he
  have hheight : ∀ᶠ u : ℝ in 𝓝[>] 0, u ≤ U :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hU)).mono
      fun _ hu => hu.le
  have hQc : ∀ᶠ u : ℝ in 𝓝[>] 0,
      ContinuousOn (fun s : ℝ => (Q ((s : ℂ) + Complex.I * u)).im) (Icc x y) := by
    filter_upwards [hheight, self_mem_nhdsWithin] with u hu hup
    exact continuousOn_im_upper_slice (F := Q) (hQd u ⟨hup, hu⟩)
  have hPc : ∀ᶠ u : ℝ in 𝓝[>] 0,
      ContinuousOn (fun s : ℝ => (P ((s : ℂ) + Complex.I * u)).im) (Icc x y) := by
    filter_upwards [hheight, self_mem_nhdsWithin] with u hu hup
    exact continuousOn_im_upper_slice (F := P) (hPd u ⟨hup, hu⟩)
  have hρi : IntegrableOn ρ (Icc x y) :=
    hρ.continuous.continuousOn.integrableOn_compact isCompact_Icc
  have hqlim := finiteMatrix_commonSign_density_traceLog_boundary isCompact_Icc (hFa _)
    (hFr _ (hX.add hY)) hσ hU (hFd _) (hFc _ (hX.add hY)) hρi
  have hplim := finiteMatrix_commonSign_density_traceLog_boundary isCompact_Icc (hFa _)
    (hFr _ (hX.sub hY)) hσ hU (hFd _) (hFc _ (hX.sub hY)) hρi
  have hlim := tendsto_density_im_log_difference (Q := Q) (P := P) (V := 1)
    isCompact_Icc hρi hQc hPc hqlim hplim
  simp only [Complex.ofReal_one, one_mul] at hlim
  obtain ⟨Cq, hCq, hqg⟩ := finiteMatrix_commonSign_compact_traceLog_growth isCompact_Icc
    (hFa _) hσ hU (hFc _ (hX.add hY))
  obtain ⟨Cp, hCp, hpg⟩ := finiteMatrix_commonSign_compact_traceLog_growth isCompact_Icc
    (hFa _) hσ hU (hFc _ (hX.sub hY))
  obtain ⟨Cg, _hCg, hlg⟩ := upperLogDifference_compact_growth
    (Q := Q) (P := P) (K := Icc x y) hCq hCp hqg hpg
  have hLc : ∀ᶠ u : ℝ in 𝓝[>] 0,
      ContinuousOn (fun s : ℝ => L ((s : ℂ) + Complex.I * u)) (Icc x y) := by
    filter_upwards [hheight, self_mem_nhdsWithin] with u hu hup
    have hγ : Continuous (fun s : ℝ => (s : ℂ) + Complex.I * u) := by fun_prop
    intro s hs
    exact (((hQd u ⟨hup, hu⟩ s hs).sub (hPd u ⟨hup, hu⟩ s hs)).continuousAt.comp
      (f := fun s : ℝ => (s : ℂ) + Complex.I * u) hγ.continuousAt).continuousWithinAt
  have halim := tendsto_im_almostAnalyticExtension_density_boundary
    (L := L) hρ hχ isCompact_Icc hU hR 2 hcut hLc hlg hlim
  have hLs : ∀ s ∈ Icc x y, ∀ u ∈ Ioc (0 : ℝ) U,
      DifferentiableAt ℂ L ((s : ℂ) + u * Complex.I) := by
    intro s hs u hu
    rw [mul_comm (u : ℂ) Complex.I]
    exact (hQd u hu s hs).sub (hPd u hu s hs)
  have hLn : ∀ u ∈ Ioc (0 : ℝ) U, ∀ s ∈ Icc x y,
      ‖L ((s : ℂ) + u * Complex.I)‖ ≤ (2 * ‖Y‖ / (Λ * κ)) * u⁻¹ ^ 1 := by
    intro u hu s hs
    have he := finiteMatrix_commonSign_block_traceLog_endpoints_norm_le
      (V ((s : ℂ) + Complex.I * u)) X hX Y hY hΛ hκ hu.1 hσ (hVc u hu s hs)
    have hrhs : 2 * ‖Y‖ / (Λ * κ * u) = (2 * ‖Y‖ / (Λ * κ)) * u⁻¹ ^ 1 := by
      simp only [pow_one, div_eq_mul_inv, mul_inv_rev]
      ring
    rw [hrhs] at he
    simpa only [L, Q, P, hFplus, hFminus, mul_comm Complex.I] using he
  have hout := he ρ hρ hc U hU hU1 1 (by norm_num) (by norm_num) x y hxy hleft hright
    (2 * ‖Y‖ / (Λ * κ)) (by positivity) L hLs hLn _ halim
  simp only [pow_one] at hout
  simp only [hFplus, hFminus, ← mul_assoc, integral_mul_const] at hout
  rw [← sub_mul, abs_mul, ← sub_mul, abs_mul, hσ, mul_one] at hout
  have hp : |Real.pi| = Real.pi := abs_of_pos Real.pi_pos
  rw [hp] at hout
  have hf := (le_div_iff₀ Real.pi_pos).mpr hout
  exact hf.trans_eq (by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring)

end HighDimensionalNeumannPolya
