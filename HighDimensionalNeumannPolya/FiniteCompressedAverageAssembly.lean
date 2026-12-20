module

public import HighDimensionalNeumannPolya.FiniteCompressedDensityCover
public import HighDimensionalNeumannPolya.FiniteCompressedPositivePair
public import HighDimensionalNeumannPolya.FiniteSpectralTailProjection

/-!
The actual rational traces and spectral tail averages are assembled from
separately estimated signed averages on the same base parameter measure.
The signed averages can come from different directional density covers.
-/

@[expose] public noncomputable section

open MeasureTheory Filter

namespace HighDimensionalNeumannPolya

theorem norm_twoSignCoefficient : ‖(2 * Complex.I)⁻¹‖ = (1 / 2 : ℝ) := by
  norm_num [norm_inv, norm_mul, Complex.norm_I]

variable {P K₁ K₂ : Type*} [MeasurableSpace P]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
  [FiniteDimensional ℂ K₁]

theorem operatorTrace_compressedPositiveResolvent_two_signs
    {L : K₁ →L[ℂ] K₁} (hL : IsSelfAdjoint L) {a : ℝ} (ha : 0 ≤ a) :
    operatorTrace (compressedPositiveResolvent L a) = (2 * Complex.I)⁻¹ *
      (operatorTrace (signedDampedResolvent L a (-1)) -
        operatorTrace (signedDampedResolvent L a 1)) := by
  rw [compressedPositiveResolvent_two_sign_formula hL ha]
  change finiteOperatorTrace ((2 * Complex.I)⁻¹ •
    (signedDampedResolvent L a (-1) - signedDampedResolvent L a 1)) = _
  rw [map_smul, map_sub]
  rfl

theorem integrable_compressedPositiveTrace_of_signed
    (μ : Measure P) {L : P → K₁ →L[ℂ] K₁} (hL : ∀ p, IsSelfAdjoint (L p))
    {ρ : P → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hm : Integrable (fun p => (ρ p : ℂ) *
      operatorTrace (signedDampedResolvent (L p) a (-1))) μ)
    (hp : Integrable (fun p => (ρ p : ℂ) *
      operatorTrace (signedDampedResolvent (L p) a 1)) μ) :
    Integrable (fun p => (ρ p : ℂ) * operatorTrace (compressedPositiveResolvent (L p) a)) μ := by
  refine ((hm.sub hp).const_mul (2 * Complex.I)⁻¹).congr (Eventually.of_forall fun p => ?_)
  dsimp only [Pi.sub_apply]
  rw [operatorTrace_compressedPositiveResolvent_two_signs (hL p) ha]
  ring

theorem integral_compressedPositiveTrace_le_two_signed_averages
    (μ : Measure P) {L : P → K₁ →L[ℂ] K₁} (hL : ∀ p, IsSelfAdjoint (L p))
    {ρ : P → ℝ} (hρ : ∀ p, 0 ≤ ρ p) {a : ℝ} (ha : 0 ≤ a)
    (hm : Integrable (fun p => (ρ p : ℂ) *
      operatorTrace (signedDampedResolvent (L p) a (-1))) μ)
    (hp : Integrable (fun p => (ρ p : ℂ) *
      operatorTrace (signedDampedResolvent (L p) a 1)) μ) :
    0 ≤ ∫ p, ρ p * (operatorTrace (compressedPositiveResolvent (L p) a)).re ∂μ ∧
      (∫ p, ρ p * (operatorTrace (compressedPositiveResolvent (L p) a)).re ∂μ) ≤
        (‖∫ p, (ρ p : ℂ) * operatorTrace (signedDampedResolvent (L p) a (-1)) ∂μ‖ +
          ‖∫ p, (ρ p : ℂ) * operatorTrace (signedDampedResolvent (L p) a 1) ∂μ‖) / 2 := by
  have hi := integrable_compressedPositiveTrace_of_signed μ hL ha hm hp
  have hr : (∫ p, ρ p * (operatorTrace (compressedPositiveResolvent (L p) a)).re ∂μ) =
      (∫ p, (ρ p : ℂ) * operatorTrace (compressedPositiveResolvent (L p) a) ∂μ).re := by
    have hr := integral_re hi
    change (∫ p, ((ρ p : ℂ) * operatorTrace (compressedPositiveResolvent (L p) a)).re ∂μ) =
      (∫ p, (ρ p : ℂ) * operatorTrace (compressedPositiveResolvent (L p) a) ∂μ).re at hr
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using hr
  have he : (∫ p, (ρ p : ℂ) * operatorTrace (compressedPositiveResolvent (L p) a) ∂μ) =
      (2 * Complex.I)⁻¹ *
        ((∫ p, (ρ p : ℂ) * operatorTrace (signedDampedResolvent (L p) a (-1)) ∂μ) -
          ∫ p, (ρ p : ℂ) * operatorTrace (signedDampedResolvent (L p) a 1) ∂μ) := by
    have hf : (fun p => (ρ p : ℂ) * operatorTrace (compressedPositiveResolvent (L p) a)) =
        fun p => (2 * Complex.I)⁻¹ *
          ((ρ p : ℂ) * operatorTrace (signedDampedResolvent (L p) a (-1)) -
            (ρ p : ℂ) * operatorTrace (signedDampedResolvent (L p) a 1)) := by
      funext p
      rw [operatorTrace_compressedPositiveResolvent_two_signs (hL p) ha]
      ring
    rw [hf, integral_const_mul, integral_sub hm hp]
  refine ⟨integral_nonneg (fun p => mul_nonneg (hρ p)
    (operatorTrace_nonneg_of_nonneg (compressedPositiveResolvent_nonneg_le_one (hL p) ha).1)),
      ?_⟩
  rw [hr]
  calc
    _ ≤ ‖∫ p, (ρ p : ℂ) * operatorTrace (compressedPositiveResolvent (L p) a) ∂μ‖ :=
      Complex.re_le_norm _
    _ = (1 / 2 : ℝ) * ‖(∫ p, (ρ p : ℂ) *
        operatorTrace (signedDampedResolvent (L p) a (-1)) ∂μ) -
          ∫ p, (ρ p : ℂ) * operatorTrace (signedDampedResolvent (L p) a 1) ∂μ‖ := by
      rw [he, norm_mul, norm_twoSignCoefficient]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)).trans_eq (by ring)

theorem integral_finiteAbsoluteSpectralCount_le_signed_averages
    (μ : Measure P) {L : P → K₁ →L[ℂ] K₁} (hL : ∀ p, IsSelfAdjoint (L p))
    {ρ : P → ℝ} (hρ : ∀ p, 0 ≤ ρ p) {T : ℝ} (hT : 0 < T)
    (hcount : Integrable (fun p => ρ p * (finiteAbsoluteSpectralCount (L p) (hL p) T : ℝ)) μ)
    (hm : Integrable (fun p => (ρ p : ℂ) *
      operatorTrace (signedDampedResolvent (L p) T⁻¹ (-1))) μ)
    (hp : Integrable (fun p => (ρ p : ℂ) *
      operatorTrace (signedDampedResolvent (L p) T⁻¹ 1)) μ) :
    (∫ p, ρ p * (finiteAbsoluteSpectralCount (L p) (hL p) T : ℝ) ∂μ) ≤
      ‖∫ p, (ρ p : ℂ) * operatorTrace (signedDampedResolvent (L p) T⁻¹ (-1)) ∂μ‖ +
        ‖∫ p, (ρ p : ℂ) * operatorTrace (signedDampedResolvent (L p) T⁻¹ 1) ∂μ‖ := by
  have ha : 0 ≤ T⁻¹ := inv_nonneg.mpr hT.le
  have hi := integrable_compressedPositiveTrace_of_signed μ hL ha hm hp
  have hir : Integrable (fun p => ρ p *
      (operatorTrace (compressedPositiveResolvent (L p) T⁻¹)).re) μ := by
    have hir := hi.re
    change Integrable (fun p =>
      ((ρ p : ℂ) * operatorTrace (compressedPositiveResolvent (L p) T⁻¹)).re) μ at hir
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using hir
  have hmono := integral_mono hcount (hir.const_mul 2) (fun p => by
    have hb := mul_le_mul_of_nonneg_left
      (finiteAbsoluteSpectralCount_le_twice_positiveTrace (hL p) hT) (hρ p)
    exact hb.trans_eq (by ring))
  rw [integral_const_mul] at hmono
  have hb := (integral_compressedPositiveTrace_le_two_signed_averages μ hL hρ ha hm hp).2
  nlinarith

def signedCompressedPairTrace (L₁ : K₁ →L[ℂ] K₁) (L₂ : K₂ →L[ℂ] K₂)
    (U : K₂ →L[ℂ] K₁) (a σ τ : ℝ) : ℂ :=
  operatorTrace ((signedDampedResolvent L₁ a σ).comp
    (U.comp ((signedDampedResolvent L₂ a τ).comp U.adjoint)))

theorem integrable_positiveCompressedPairTrace_of_signed
    (μ : Measure P) {L₁ : P → K₁ →L[ℂ] K₁} {L₂ : P → K₂ →L[ℂ] K₂}
    (hL₁ : ∀ p, IsSelfAdjoint (L₁ p)) (hL₂ : ∀ p, IsSelfAdjoint (L₂ p))
    (U : K₂ →L[ℂ] K₁) {ρ : P → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hmm : Integrable (fun p => (ρ p : ℂ) * signedCompressedPairTrace (L₁ p) (L₂ p) U a (-1) (-1)) μ)
    (hmp : Integrable (fun p => (ρ p : ℂ) * signedCompressedPairTrace (L₁ p) (L₂ p) U a (-1) 1) μ)
    (hpm : Integrable (fun p => (ρ p : ℂ) * signedCompressedPairTrace (L₁ p) (L₂ p) U a 1 (-1)) μ)
    (hpp : Integrable (fun p => (ρ p : ℂ) * signedCompressedPairTrace (L₁ p) (L₂ p) U a 1 1) μ) :
    Integrable (fun p => (ρ p : ℂ) * positiveCompressedPairTrace (L₁ p) (L₂ p) U a) μ := by
  refine ((((hmm.sub hmp).sub hpm).add hpp).const_mul ((2 * Complex.I)⁻¹ ^ 2)).congr
    (Eventually.of_forall fun p => ?_)
  dsimp only [Pi.sub_apply, Pi.add_apply]
  rw [positiveCompressedPairTrace_four_signs (hL₁ p) (hL₂ p) U ha]
  simp only [signedCompressedPairTrace]
  ring

theorem integral_positiveCompressedPairTrace_le_four_signed_averages
    (μ : Measure P) {L₁ : P → K₁ →L[ℂ] K₁} {L₂ : P → K₂ →L[ℂ] K₂}
    (hL₁ : ∀ p, IsSelfAdjoint (L₁ p)) (hL₂ : ∀ p, IsSelfAdjoint (L₂ p))
    (U : K₂ →L[ℂ] K₁) {ρ : P → ℝ} (hρ : ∀ p, 0 ≤ ρ p) {a : ℝ} (ha : 0 ≤ a)
    (hmm : Integrable (fun p => (ρ p : ℂ) * signedCompressedPairTrace (L₁ p) (L₂ p) U a (-1) (-1)) μ)
    (hmp : Integrable (fun p => (ρ p : ℂ) * signedCompressedPairTrace (L₁ p) (L₂ p) U a (-1) 1) μ)
    (hpm : Integrable (fun p => (ρ p : ℂ) * signedCompressedPairTrace (L₁ p) (L₂ p) U a 1 (-1)) μ)
    (hpp : Integrable (fun p => (ρ p : ℂ) * signedCompressedPairTrace (L₁ p) (L₂ p) U a 1 1) μ) :
    0 ≤ ∫ p, ρ p * (positiveCompressedPairTrace (L₁ p) (L₂ p) U a).re ∂μ ∧
      (∫ p, ρ p * (positiveCompressedPairTrace (L₁ p) (L₂ p) U a).re ∂μ) ≤
        (‖∫ p, (ρ p : ℂ) * signedCompressedPairTrace (L₁ p) (L₂ p) U a (-1) (-1) ∂μ‖ +
          ‖∫ p, (ρ p : ℂ) * signedCompressedPairTrace (L₁ p) (L₂ p) U a (-1) 1 ∂μ‖ +
          ‖∫ p, (ρ p : ℂ) * signedCompressedPairTrace (L₁ p) (L₂ p) U a 1 (-1) ∂μ‖ +
          ‖∫ p, (ρ p : ℂ) * signedCompressedPairTrace (L₁ p) (L₂ p) U a 1 1 ∂μ‖) / 4 := by
  have hi := integrable_positiveCompressedPairTrace_of_signed μ hL₁ hL₂ U ha hmm hmp hpm hpp
  have hr : (∫ p, ρ p * (positiveCompressedPairTrace (L₁ p) (L₂ p) U a).re ∂μ) =
      (∫ p, (ρ p : ℂ) * positiveCompressedPairTrace (L₁ p) (L₂ p) U a ∂μ).re := by
    have hr := integral_re hi
    change (∫ p, ((ρ p : ℂ) * positiveCompressedPairTrace (L₁ p) (L₂ p) U a).re ∂μ) =
      (∫ p, (ρ p : ℂ) * positiveCompressedPairTrace (L₁ p) (L₂ p) U a ∂μ).re at hr
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using hr
  let F := fun σ τ => ∫ p, (ρ p : ℂ) * signedCompressedPairTrace (L₁ p) (L₂ p) U a σ τ ∂μ
  have he : (∫ p, (ρ p : ℂ) * positiveCompressedPairTrace (L₁ p) (L₂ p) U a ∂μ) =
      (2 * Complex.I)⁻¹ ^ 2 * (F (-1) (-1) - F (-1) 1 - F 1 (-1) + F 1 1) := by
    have hf : (fun p => (ρ p : ℂ) * positiveCompressedPairTrace (L₁ p) (L₂ p) U a) =
        fun p => (2 * Complex.I)⁻¹ ^ 2 *
          ((ρ p : ℂ) * signedCompressedPairTrace (L₁ p) (L₂ p) U a (-1) (-1) -
            (ρ p : ℂ) * signedCompressedPairTrace (L₁ p) (L₂ p) U a (-1) 1 -
            (ρ p : ℂ) * signedCompressedPairTrace (L₁ p) (L₂ p) U a 1 (-1) +
            (ρ p : ℂ) * signedCompressedPairTrace (L₁ p) (L₂ p) U a 1 1) := by
      funext p
      rw [positiveCompressedPairTrace_four_signs (hL₁ p) (hL₂ p) U ha]
      simp only [signedCompressedPairTrace]
      ring
    rw [hf, integral_const_mul]
    have hsub : Integrable (fun p =>
        (ρ p : ℂ) * signedCompressedPairTrace (L₁ p) (L₂ p) U a (-1) (-1) -
          (ρ p : ℂ) * signedCompressedPairTrace (L₁ p) (L₂ p) U a (-1) 1) μ := by
      exact hmm.sub hmp
    have hsub₂ : Integrable (fun p =>
        (ρ p : ℂ) * signedCompressedPairTrace (L₁ p) (L₂ p) U a (-1) (-1) -
          (ρ p : ℂ) * signedCompressedPairTrace (L₁ p) (L₂ p) U a (-1) 1 -
          (ρ p : ℂ) * signedCompressedPairTrace (L₁ p) (L₂ p) U a 1 (-1)) μ := by
      exact hsub.sub hpm
    rw [integral_add hsub₂ hpp, integral_sub hsub hpm, integral_sub hmm hmp]
  have hn : ‖F (-1) (-1) - F (-1) 1 - F 1 (-1) + F 1 1‖ ≤
      ‖F (-1) (-1)‖ + ‖F (-1) 1‖ + ‖F 1 (-1)‖ + ‖F 1 1‖ := by
    have h₁ := norm_sub_le (F (-1) (-1)) (F (-1) 1)
    have h₂ := norm_sub_le (F (-1) (-1) - F (-1) 1) (F 1 (-1))
    have h₃ := norm_add_le (F (-1) (-1) - F (-1) 1 - F 1 (-1)) (F 1 1)
    linarith
  refine ⟨integral_nonneg (fun p => mul_nonneg (hρ p)
    (positiveCompressedPairTrace_nonneg (hL₁ p) (hL₂ p) U ha)), ?_⟩
  rw [hr]
  calc
    _ ≤ ‖∫ p, (ρ p : ℂ) * positiveCompressedPairTrace (L₁ p) (L₂ p) U a ∂μ‖ :=
      Complex.re_le_norm _
    _ = (1 / 4 : ℝ) * ‖F (-1) (-1) - F (-1) 1 - F 1 (-1) + F 1 1‖ := by
      rw [he, norm_mul, norm_pow, norm_twoSignCoefficient]
      norm_num
    _ ≤ _ := (mul_le_mul_of_nonneg_left hn (by norm_num)).trans_eq (by dsimp [F]; ring)

end HighDimensionalNeumannPolya
