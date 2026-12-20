module

public import HighDimensionalNeumannPolya.CompressedResolventTraceBounds
public import HighDimensionalNeumannPolya.FiniteCommonSignMatrixDensityBoundary
public import HighDimensionalNeumannPolya.FinitePairBoundedBoundary

/-!
The actual finite compressed signed trace is differentiable and bounded
in its signed strip. Its almost-everywhere boundary limit follows from
the countable real singular set. The resulting one-line average has a
constant chosen before the Hilbert spaces and all matrix data.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology InnerProductSpace NNReal ContDiff

namespace HighDimensionalNeumannPolya

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace H] [CompleteSpace K]

def finiteCompressedSignedTrace (A : ℂ → H →L[ℂ] H) (C : K →L[ℂ] H)
    (a σ : ℝ) (z : ℂ) : ℂ :=
  operatorTrace (signedDampedResolvent (compressedResolvent (A z) C) a σ)

theorem differentiableAt_compressed_signedDampedResolvent_of_coercivity
    {A : ℂ → H →L[ℂ] H} {z : ℂ} (hA : DifferentiableAt ℂ A z)
    (C : K →L[ℂ] H) {c : ℝ≥0} (hc : 0 < c) {a σ : ℝ}
    (ha : 0 ≤ a) (hσ : |σ| = 1)
    (hcoer : ∀ v, (c : ℝ) * ‖v‖ ^ 2 ≤ σ * (⟪v, A z v⟫_ℂ).im) :
    DifferentiableAt ℂ (fun w => signedDampedResolvent (compressedResolvent (A w) C) a σ)
      z := by
  have hu := (signedImaginaryCoercivity_isUnit_inverse_norm_le _ hc hσ hcoer).1
  have hL : ∀ w, 0 ≤ -σ * (⟪w, compressedResolvent (A z) C w⟫_ℂ).im :=
    compressedResolvent_opposite_imaginary_sign hu C (fun v =>
      (mul_nonneg c.coe_nonneg (sq_nonneg _)).trans (hcoer v))
  have hD := (signedDampedDenominator_isUnit_inverse_norm_le _ ha hL).1
  exact differentiableAt_signedDampedResolvent
    (differentiableAt_compressedResolvent hA hu C) a σ hD

theorem finiteCompressedSignedTrace_differentiable [FiniteDimensional ℂ K]
    {A : ℂ → H →L[ℂ] H} {z : ℂ} (hA : DifferentiableAt ℂ A z)
    (C : K →L[ℂ] H) {c : ℝ≥0} (hc : 0 < c) {a σ : ℝ}
    (ha : 0 ≤ a) (hσ : |σ| = 1)
    (hcoer : ∀ v, (c : ℝ) * ‖v‖ ^ 2 ≤ σ * (⟪v, A z v⟫_ℂ).im) :
    DifferentiableAt ℂ (finiteCompressedSignedTrace A C a σ) z := by
  have hd := differentiableAt_compressed_signedDampedResolvent_of_coercivity
    hA C hc ha hσ hcoer
  exact (finiteOperatorTrace (H := K)).differentiableAt.comp z hd

theorem finiteCompressedSignedTrace_norm_le [FiniteDimensional ℂ K]
    (A : ℂ → H →L[ℂ] H) (z : ℂ) (C : K →L[ℂ] H)
    {c : ℝ≥0} (hc : 0 < c) {a σ : ℝ} (ha : 0 ≤ a) (hσ : |σ| = 1)
    (hcoer : ∀ v, (c : ℝ) * ‖v‖ ^ 2 ≤ σ * (⟪v, A z v⟫_ℂ).im) :
    ‖finiteCompressedSignedTrace A C a σ z‖ ≤ 2 * (Module.finrank ℂ K : ℝ) := by
  have hp := compressedResolvent_signed_pushThrough (A z) C hc ha hσ hcoer
  exact (norm_finiteOperatorTrace_le _).trans
    ((mul_le_mul_of_nonneg_left hp.2.2 (Nat.cast_nonneg _)).trans_eq (mul_comm _ _))

theorem finiteCompressedSignedTrace_real_boundary [FiniteDimensional ℂ K]
    {A : ℂ → H →L[ℂ] H} {s : ℝ}
    (hA : AnalyticAt ℂ A (s : ℂ)) (hu : IsUnit (A (s : ℂ)))
    (hr : IsSelfAdjoint (A (s : ℂ))) (C : K →L[ℂ] H)
    {a : ℝ} (ha : 0 ≤ a) (σ : ℝ) :
    Tendsto (fun u : ℝ => finiteCompressedSignedTrace A C a σ
      ((s : ℂ) + Complex.I * u)) (𝓝[>] 0)
      (𝓝 (finiteCompressedSignedTrace A C a σ (s : ℂ))) :=
  (finiteOperatorTrace (H := K)).continuous.continuousAt.tendsto.comp
    (compressed_signedDampedResolvent_real_boundary hA hu hr C ha σ)

theorem finiteMatrix_signed_regular_ae [FiniteDimensional ℂ H]
    {A : ℂ → H →L[ℂ] H} {S : Set ℝ} (hS : MeasurableSet S)
    (hA : ∀ s ∈ S, AnalyticAt ℂ A (s : ℂ))
    {σ κ U : ℝ} (hσ : |σ| = 1) (hκ : 0 < κ) (hU : 0 < U)
    (hcoer : ∀ u ∈ Ioc (0 : ℝ) U, ∀ s ∈ S, ∀ v,
      κ * u * ‖v‖ ^ 2 ≤ σ * (⟪v, A ((s : ℂ) + Complex.I * u) v⟫_ℂ).im) :
    ∀ᵐ s : ℝ ∂volume.restrict S, IsUnit (A (s : ℂ)) := by
  have hc : ∀ u ∈ Ioc (0 : ℝ) U, ∀ s ∈ S, ∃ c : ℝ≥0, 0 < c ∧
      ∀ v, (c : ℝ) * ‖v‖ ^ 2 ≤ σ * (⟪v, A ((s : ℂ) + Complex.I * u) v⟫_ℂ).im := by
    intro u hu s hs
    exact ⟨⟨κ * u, mul_nonneg hκ.le hu.1.le⟩, mul_pos hκ hu.1, hcoer u hu s hs⟩
  have hr : ∀ᵐ s : ℝ ∂volume, s ∈ S → IsUnit (A (s : ℂ)) := by
    have he := (finiteMatrix_commonSign_real_exception_countable hA hσ hU hc).measure_zero volume
    simpa only [ae_iff, not_imp, not_not] using he
  filter_upwards [ae_restrict_of_ae hr, self_mem_ae_restrict hS] with s hs ht
  exact hs ht

theorem exists_finiteCompressedSignedTrace_line_average
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {r : ℝ}
    (hr : 0 < r) (hcut : ∀ v ∈ Icc (0 : ℝ) r, χ v = 1) (hχtop : χ 1 = 0) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        [NormedAddCommGroup K] [InnerProductSpace ℂ K]
        [CompleteSpace H] [CompleteSpace K] [FiniteDimensional ℂ H] [FiniteDimensional ℂ K],
        ∀ (A : ℂ → H →L[ℂ] H) (C : K →L[ℂ] H) (a σ κ U : ℝ),
          0 ≤ a → |σ| = 1 → 0 < κ → 0 < U → U ≤ 1 →
          ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
            ∀ x y : ℝ, x ≤ y → x ∉ tsupport f → y ∉ tsupport f →
              (∀ s ∈ Icc x y, AnalyticAt ℂ A (s : ℂ)) →
              (∀ s ∈ Icc x y, IsSelfAdjoint (A (s : ℂ))) →
              (∀ u ∈ Ioc (0 : ℝ) U, ∀ s ∈ Icc x y,
                DifferentiableAt ℂ A ((s : ℂ) + Complex.I * u)) →
              (∀ u ∈ Ioc (0 : ℝ) U, ∀ s ∈ Icc x y, ∀ v,
                κ * u * ‖v‖ ^ 2 ≤ σ * (⟪v, A ((s : ℂ) + Complex.I * u) v⟫_ℂ).im) →
                ‖∫ s in Icc x y, f s * finiteCompressedSignedTrace A C a σ (s : ℂ)‖ ≤
                  C₀ * (κ * U)⁻¹ * a * hilbertSchmidtNorm C ^ 2 *
                    scaledDensityDerivativeCost f 2 U := by
  obtain ⟨C₀, hC₀, he⟩ := exists_finitePair_strip_bounded_real_boundary_estimate
    hχ hr hcut hχtop
  refine ⟨C₀, hC₀, ?_⟩
  intro H K _ _ _ _ _ _ _ _ A C a σ κ U ha hσ hκ hU hU1 f hf hc x y hxy hleft hright
    hAa hAr hAd hAc
  have hC := isHilbertSchmidt_of_finiteDimensional_domain C
  have hdiff : ∀ s ∈ Icc x y, ∀ u ∈ Ioc (0 : ℝ) U,
      DifferentiableAt ℂ (finiteCompressedSignedTrace A C a σ)
        ((s : ℂ) + u * Complex.I) := by
    intro s hs u hu
    let cu : ℝ≥0 := ⟨κ * u, mul_nonneg hκ.le hu.1.le⟩
    have hd := finiteCompressedSignedTrace_differentiable (hAd u hu s hs) C
      (c := cu) (mul_pos hκ hu.1) ha hσ (hAc u hu s hs)
    simpa only [mul_comm Complex.I] using hd
  have hbound : ∀ u ∈ Ioc (0 : ℝ) U, ∀ s ∈ Icc x y,
      ‖finiteCompressedSignedTrace A C a σ ((s : ℂ) + Complex.I * u)‖ ≤
        (a * κ⁻¹ * hilbertSchmidtNorm C ^ 2) * u⁻¹ ^ 1 := by
    intro u hu s hs
    let cu : ℝ≥0 := ⟨κ * u, mul_nonneg hκ.le hu.1.le⟩
    exact (norm_operatorTrace_signedDamped_compression_le (A _) hC
      (c := cu) (mul_pos hκ hu.1) ha hσ (hAc u hu s hs)).trans_eq (by
        change a * (κ * u)⁻¹ * hilbertSchmidtNorm C ^ 2 =
          (a * κ⁻¹ * hilbertSchmidtNorm C ^ 2) * u⁻¹ ^ 1
        simp only [mul_inv_rev, pow_one]; ring)
  have hb : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ s ∈ Icc x y,
      ‖finiteCompressedSignedTrace A C a σ ((s : ℂ) + Complex.I * u)‖ ≤
        2 * (Module.finrank ℂ K : ℝ) := by
    filter_upwards [self_mem_nhdsWithin,
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hU)] with u hu ht
    intro s hs
    let cu : ℝ≥0 := ⟨κ * u, mul_nonneg hκ.le hu.le⟩
    exact finiteCompressedSignedTrace_norm_le A _ C (c := cu) (mul_pos hκ hu)
      ha hσ (hAc u ⟨hu, ht.le⟩ s hs)
  have hreg := finiteMatrix_signed_regular_ae measurableSet_Icc hAa hσ hκ hU hAc
  have hlim : ∀ᵐ s : ℝ ∂volume.restrict (Icc x y),
      Tendsto (fun u : ℝ => finiteCompressedSignedTrace A C a σ
        ((s : ℂ) + Complex.I * u)) (𝓝[>] 0)
        (𝓝 (finiteCompressedSignedTrace A C a σ (s : ℂ))) := by
    filter_upwards [hreg, self_mem_ae_restrict measurableSet_Icc] with s hu hs
    exact finiteCompressedSignedTrace_real_boundary (hAa s hs) hu (hAr s hs) C ha σ
  have hout := he f hf hc U hU hU1 1 le_rfl (by omega) x y hxy hleft hright
    (a * κ⁻¹ * hilbertSchmidtNorm C ^ 2) (by positivity)
    (finiteCompressedSignedTrace A C a σ) hdiff hbound
    (2 * (Module.finrank ℂ K : ℝ)) (by positivity) hb
    (fun s => finiteCompressedSignedTrace A C a σ (s : ℂ)) hlim
  exact hout.trans_eq (by simp only [mul_inv_rev, pow_one]; ring)

end HighDimensionalNeumannPolya
