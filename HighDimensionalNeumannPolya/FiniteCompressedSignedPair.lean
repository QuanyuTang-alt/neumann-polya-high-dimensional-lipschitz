module

public import HighDimensionalNeumannPolya.FiniteCompressedSignedFamily
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
Actual two-block signed traces: differentiability, uniform finite boundary
bounds, and limits at regular real parameters. Each specified assignment
of the two signs yields the one-line order-two average with the original
linked interaction cost.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology InnerProductSpace NNReal ContDiff

namespace HighDimensionalNeumannPolya

variable {H₁ H₂ K₁ K₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
  [FiniteDimensional ℂ K₁]

def finiteCompressedSignedPairTrace (A₁ : ℂ → H₁ →L[ℂ] H₁)
    (A₂ : ℂ → H₂ →L[ℂ] H₂) (C₁ : K₁ →L[ℂ] H₁) (C₂ : K₂ →L[ℂ] H₂)
    (U : K₂ →L[ℂ] K₁) (a σ₁ σ₂ : ℝ) (z : ℂ) : ℂ :=
  operatorTrace ((signedDampedResolvent (compressedResolvent (A₁ z) C₁) a σ₁).comp
    (U.comp ((signedDampedResolvent (compressedResolvent (A₂ z) C₂) a σ₂).comp U.adjoint)))

theorem finiteCompressedSignedPairTrace_differentiable
    {A₁ : ℂ → H₁ →L[ℂ] H₁} {A₂ : ℂ → H₂ →L[ℂ] H₂} {z : ℂ}
    (hA₁ : DifferentiableAt ℂ A₁ z) (hA₂ : DifferentiableAt ℂ A₂ z)
    (C₁ : K₁ →L[ℂ] H₁) (C₂ : K₂ →L[ℂ] H₂) (U : K₂ →L[ℂ] K₁)
    {c : ℝ≥0} (hc : 0 < c) {a σ₁ σ₂ : ℝ} (ha : 0 ≤ a)
    (hσ₁ : |σ₁| = 1) (hσ₂ : |σ₂| = 1)
    (hc₁ : ∀ v, (c : ℝ) * ‖v‖ ^ 2 ≤ σ₁ * (⟪v, A₁ z v⟫_ℂ).im)
    (hc₂ : ∀ v, (c : ℝ) * ‖v‖ ^ 2 ≤ σ₂ * (⟪v, A₂ z v⟫_ℂ).im) :
    DifferentiableAt ℂ (finiteCompressedSignedPairTrace A₁ A₂ C₁ C₂ U a σ₁ σ₂) z := by
  have hd₁ := differentiableAt_compressed_signedDampedResolvent_of_coercivity
    hA₁ C₁ hc ha hσ₁ hc₁
  have hd₂ := differentiableAt_compressed_signedDampedResolvent_of_coercivity
    hA₂ C₂ hc ha hσ₂ hc₂
  have hp := hd₁.clm_comp ((differentiableAt_const U).clm_comp
    (hd₂.clm_comp (differentiableAt_const U.adjoint)))
  exact (finiteOperatorTrace (H := K₁)).differentiableAt.comp z hp

theorem norm_finiteOperatorTrace_pair_le (X : K₁ →L[ℂ] K₁) (Y : K₂ →L[ℂ] K₂)
    (U : K₂ →L[ℂ] K₁) :
    ‖operatorTrace (X.comp (U.comp (Y.comp U.adjoint)))‖ ≤
      (Module.finrank ℂ K₁ : ℝ) * ‖X‖ * ‖Y‖ * ‖U‖ ^ 2 := by
  have hp : ‖X.comp (U.comp (Y.comp U.adjoint))‖ ≤ ‖X‖ * (‖U‖ * (‖Y‖ * ‖U‖)) := by
    calc
      _ ≤ ‖X‖ * ‖U.comp (Y.comp U.adjoint)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖X‖ * (‖U‖ * ‖Y.comp U.adjoint‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (by simpa only [ContinuousLinearMap.adjoint.norm_map] using
          ContinuousLinearMap.opNorm_comp_le Y U.adjoint) (norm_nonneg U)) (norm_nonneg X)
  exact (norm_finiteOperatorTrace_le _).trans
    ((mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)).trans_eq (by ring))

theorem finiteCompressedSignedPairTrace_norm_le
    (A₁ : ℂ → H₁ →L[ℂ] H₁) (A₂ : ℂ → H₂ →L[ℂ] H₂) (z : ℂ)
    (C₁ : K₁ →L[ℂ] H₁) (C₂ : K₂ →L[ℂ] H₂) (U : K₂ →L[ℂ] K₁)
    {c : ℝ≥0} (hc : 0 < c) {a σ₁ σ₂ : ℝ} (ha : 0 ≤ a)
    (hσ₁ : |σ₁| = 1) (hσ₂ : |σ₂| = 1)
    (hc₁ : ∀ v, (c : ℝ) * ‖v‖ ^ 2 ≤ σ₁ * (⟪v, A₁ z v⟫_ℂ).im)
    (hc₂ : ∀ v, (c : ℝ) * ‖v‖ ^ 2 ≤ σ₂ * (⟪v, A₂ z v⟫_ℂ).im) :
    ‖finiteCompressedSignedPairTrace A₁ A₂ C₁ C₂ U a σ₁ σ₂ z‖ ≤
      4 * (Module.finrank ℂ K₁ : ℝ) * ‖U‖ ^ 2 := by
  have hp₁ := (compressedResolvent_signed_pushThrough (A₁ z) C₁ hc ha hσ₁ hc₁).2.2
  have hp₂ := (compressedResolvent_signed_pushThrough (A₂ z) C₂ hc ha hσ₂ hc₂).2.2
  exact (norm_finiteOperatorTrace_pair_le _ _ U).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left hp₁ (Nat.cast_nonneg _)) hp₂
        (norm_nonneg _) (by positivity)) (sq_nonneg _)).trans_eq (by ring))

theorem finiteCompressedSignedPairTrace_real_boundary
    {A₁ : ℂ → H₁ →L[ℂ] H₁} {A₂ : ℂ → H₂ →L[ℂ] H₂} {s : ℝ}
    (hA₁ : AnalyticAt ℂ A₁ (s : ℂ)) (hA₂ : AnalyticAt ℂ A₂ (s : ℂ))
    (hu₁ : IsUnit (A₁ (s : ℂ))) (hu₂ : IsUnit (A₂ (s : ℂ)))
    (hr₁ : IsSelfAdjoint (A₁ (s : ℂ))) (hr₂ : IsSelfAdjoint (A₂ (s : ℂ)))
    (C₁ : K₁ →L[ℂ] H₁) (C₂ : K₂ →L[ℂ] H₂) (U : K₂ →L[ℂ] K₁)
    {a : ℝ} (ha : 0 ≤ a) (σ₁ σ₂ : ℝ) :
    Tendsto (fun u : ℝ => finiteCompressedSignedPairTrace A₁ A₂ C₁ C₂ U a σ₁ σ₂
      ((s : ℂ) + Complex.I * u)) (𝓝[>] 0)
      (𝓝 (finiteCompressedSignedPairTrace A₁ A₂ C₁ C₂ U a σ₁ σ₂ (s : ℂ))) := by
  have hi₁ := compressed_signedDampedResolvent_real_boundary hA₁ hu₁ hr₁ C₁ ha σ₁
  have hi₂ := compressed_signedDampedResolvent_real_boundary hA₂ hu₂ hr₂ C₂ ha σ₂
  have hp : Continuous (fun p : (K₁ →L[ℂ] K₁) × (K₂ →L[ℂ] K₂) =>
      p.1.comp (U.comp (p.2.comp U.adjoint))) :=
    continuous_fst.clm_comp (continuous_const.clm_comp
      (continuous_snd.clm_comp continuous_const))
  exact ((finiteOperatorTrace (H := K₁)).continuous.comp hp).continuousAt.tendsto.comp
    (hi₁.prodMk_nhds hi₂)

theorem exists_finiteCompressedSignedPairTrace_line_average
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {r : ℝ}
    (hr : 0 < r) (hcut : ∀ v ∈ Icc (0 : ℝ) r, χ v = 1) (hχtop : χ 1 = 0) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (H₁ H₂ K₁ K₂ : Type*)
        [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
        [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
        [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
        [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
        [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂]
        [FiniteDimensional ℂ K₁] [FiniteDimensional ℂ K₂],
        ∀ (A₁ : ℂ → H₁ →L[ℂ] H₁) (A₂ : ℂ → H₂ →L[ℂ] H₂)
          (C₁ : K₁ →L[ℂ] H₁) (C₂ : K₂ →L[ℂ] H₂) (U : K₂ →L[ℂ] K₁)
          (a σ₁ σ₂ κ h : ℝ),
          0 ≤ a → |σ₁| = 1 → |σ₂| = 1 → 0 < κ → 0 < h → h ≤ 1 →
          ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
            ∀ x y : ℝ, x ≤ y → x ∉ tsupport f → y ∉ tsupport f →
              (∀ s ∈ Icc x y, AnalyticAt ℂ A₁ (s : ℂ)) →
              (∀ s ∈ Icc x y, AnalyticAt ℂ A₂ (s : ℂ)) →
              (∀ s ∈ Icc x y, IsSelfAdjoint (A₁ (s : ℂ))) →
              (∀ s ∈ Icc x y, IsSelfAdjoint (A₂ (s : ℂ))) →
              (∀ u ∈ Ioc (0 : ℝ) h, ∀ s ∈ Icc x y,
                DifferentiableAt ℂ A₁ ((s : ℂ) + Complex.I * u)) →
              (∀ u ∈ Ioc (0 : ℝ) h, ∀ s ∈ Icc x y,
                DifferentiableAt ℂ A₂ ((s : ℂ) + Complex.I * u)) →
              (∀ u ∈ Ioc (0 : ℝ) h, ∀ s ∈ Icc x y, ∀ v,
                κ * u * ‖v‖ ^ 2 ≤ σ₁ * (⟪v, A₁ ((s : ℂ) + Complex.I * u) v⟫_ℂ).im) →
              (∀ u ∈ Ioc (0 : ℝ) h, ∀ s ∈ Icc x y, ∀ v,
                κ * u * ‖v‖ ^ 2 ≤ σ₂ * (⟪v, A₂ ((s : ℂ) + Complex.I * u) v⟫_ℂ).im) →
                ‖∫ s in Icc x y, f s *
                  finiteCompressedSignedPairTrace A₁ A₂ C₁ C₂ U a σ₁ σ₂ (s : ℂ)‖ ≤
                  C₀ * (κ * h)⁻¹ ^ 2 * a ^ 2 *
                    hilbertSchmidtNorm (columnInteraction C₁ U C₂) ^ 2 *
                    scaledDensityDerivativeCost f 2 h := by
  obtain ⟨C₀, hC₀, he⟩ := exists_finitePair_strip_bounded_real_boundary_estimate
    hχ hr hcut hχtop
  refine ⟨C₀, hC₀, ?_⟩
  intro H₁ H₂ K₁ K₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A₁ A₂ C₁ C₂ U a σ₁ σ₂ κ h
    ha hσ₁ hσ₂ hκ hh hh1 f hf hc x y hxy hleft hright hAa₁ hAa₂ hAr₁ hAr₂
    hAd₁ hAd₂ hAc₁ hAc₂
  let L := finiteCompressedSignedPairTrace A₁ A₂ C₁ C₂ U a σ₁ σ₂
  let E := columnInteraction C₁ U C₂
  have hE := isHilbertSchmidt_of_finiteDimensional_domain E
  have hdiff : ∀ s ∈ Icc x y, ∀ u ∈ Ioc (0 : ℝ) h,
      DifferentiableAt ℂ L ((s : ℂ) + u * Complex.I) := by
    intro s hs u hu
    let cu : ℝ≥0 := ⟨κ * u, mul_nonneg hκ.le hu.1.le⟩
    have hd := finiteCompressedSignedPairTrace_differentiable
      (hAd₁ u hu s hs) (hAd₂ u hu s hs) C₁ C₂ U (c := cu) (mul_pos hκ hu.1)
        ha hσ₁ hσ₂ (hAc₁ u hu s hs) (hAc₂ u hu s hs)
    simpa only [mul_comm Complex.I] using hd
  have hbound : ∀ u ∈ Ioc (0 : ℝ) h, ∀ s ∈ Icc x y,
      ‖L ((s : ℂ) + Complex.I * u)‖ ≤
        (a ^ 2 * κ⁻¹ ^ 2 * hilbertSchmidtNorm E ^ 2) * u⁻¹ ^ 2 := by
    intro u hu s hs
    let cu : ℝ≥0 := ⟨κ * u, mul_nonneg hκ.le hu.1.le⟩
    exact (norm_operatorTrace_signedDamped_pair_le (A₁ _) (A₂ _) C₁ C₂ U hE
      (c₁ := cu) (c₂ := cu) (mul_pos hκ hu.1) (mul_pos hκ hu.1)
      ha hσ₁ hσ₂ (hAc₁ u hu s hs) (hAc₂ u hu s hs)).trans_eq (by
        change a ^ 2 * (κ * u)⁻¹ * (κ * u)⁻¹ * hilbertSchmidtNorm E ^ 2 = _
        simp only [mul_inv_rev]; ring)
  have hb : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ s ∈ Icc x y,
      ‖L ((s : ℂ) + Complex.I * u)‖ ≤
        4 * (Module.finrank ℂ K₁ : ℝ) * ‖U‖ ^ 2 := by
    filter_upwards [self_mem_nhdsWithin,
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hh)] with u hu ht
    intro s hs
    let cu : ℝ≥0 := ⟨κ * u, mul_nonneg hκ.le hu.le⟩
    exact finiteCompressedSignedPairTrace_norm_le A₁ A₂ _ C₁ C₂ U
      (c := cu) (mul_pos hκ hu) ha hσ₁ hσ₂ (hAc₁ u ⟨hu, ht.le⟩ s hs)
        (hAc₂ u ⟨hu, ht.le⟩ s hs)
  have hreg₁ := finiteMatrix_signed_regular_ae measurableSet_Icc hAa₁ hσ₁ hκ hh hAc₁
  have hreg₂ := finiteMatrix_signed_regular_ae measurableSet_Icc hAa₂ hσ₂ hκ hh hAc₂
  have hlim : ∀ᵐ s : ℝ ∂volume.restrict (Icc x y),
      Tendsto (fun u : ℝ => L ((s : ℂ) + Complex.I * u)) (𝓝[>] 0) (𝓝 (L (s : ℂ))) := by
    filter_upwards [hreg₁, hreg₂, self_mem_ae_restrict measurableSet_Icc] with s hu₁ hu₂ hs
    exact finiteCompressedSignedPairTrace_real_boundary (hAa₁ s hs) (hAa₂ s hs) hu₁ hu₂
      (hAr₁ s hs) (hAr₂ s hs) C₁ C₂ U ha σ₁ σ₂
  have hout := he f hf hc h hh hh1 2 (by omega) le_rfl x y hxy hleft hright
    (a ^ 2 * κ⁻¹ ^ 2 * hilbertSchmidtNorm E ^ 2) (by positivity) L hdiff hbound
    (4 * (Module.finrank ℂ K₁ : ℝ) * ‖U‖ ^ 2) (by positivity) hb
    (fun s => L (s : ℂ)) hlim
  exact hout.trans_eq (by simp only [mul_inv_rev, mul_pow]; ring)

end HighDimensionalNeumannPolya
