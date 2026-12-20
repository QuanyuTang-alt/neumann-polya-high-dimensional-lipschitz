module

public import HighDimensionalNeumannPolya.CompressedResolventTwoSigns
public import HighDimensionalNeumannPolya.HilbertSchmidtNorm
public import HighDimensionalNeumannPolya.FiniteMatrixNuclearEmbedding

/-!
The single-column and linked two-column trace bounds use the actual
Hilbert--Schmidt norms. Cyclicity identifies the linked interaction as
C₁ U C₂*, so its cost does not contain the dimensions of the column
spaces. Finite-dimensional trace maps also give uniform boundary bounds.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace NNReal
open TopologicalSpace

namespace HighDimensionalNeumannPolya

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace H] [CompleteSpace K]

theorem isHilbertSchmidt_of_finiteDimensional_domain [FiniteDimensional ℂ H]
    (C : H →L[ℂ] K) : IsHilbertSchmidt C := by
  change hilbertSchmidtSq C < ⊤
  rw [hilbertSchmidtSq_eq_hilbertBasis_tsum C (stdOrthonormalBasis ℂ H).toHilbertBasis,
    tsum_fintype]
  exact ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)

def finiteOperatorTrace [FiniteDimensional ℂ H] : (H →L[ℂ] H) →L[ℂ] ℂ :=
  TraceOperator.trace.comp finiteMatrixTraceOperatorContinuous

@[simp] theorem finiteOperatorTrace_apply [FiniteDimensional ℂ H] (A : H →L[ℂ] H) :
    finiteOperatorTrace A = operatorTrace A := rfl

theorem norm_finiteOperatorTrace_le [FiniteDimensional ℂ H] (A : H →L[ℂ] H) :
    ‖operatorTrace A‖ ≤ (Module.finrank ℂ H : ℝ) * ‖A‖ := by
  have he := norm_operatorTrace_mul_traceOperator_le (1 : H →L[ℂ] H)
    (finiteMatrixTraceOperator A)
  change ‖operatorTrace (1 * A)‖ ≤ ‖(1 : H →L[ℂ] H)‖ * ‖finiteMatrixTraceOperator A‖ at he
  rw [one_mul] at he
  exact (he.trans (mul_le_mul_of_nonneg_right ContinuousLinearMap.norm_id_le
    (norm_nonneg _))).trans (by simpa only [one_mul] using norm_finiteMatrixTraceOperator_le A)

theorem norm_operatorTrace_hilbertSchmidt_adjoint_comp_le
    {C D : H →L[ℂ] K} (hC : IsHilbertSchmidt C) (hD : IsHilbertSchmidt D)
    [SeparableSpace K] :
    ‖operatorTrace (C.adjoint.comp D)‖ ≤ hilbertSchmidtNorm C * hilbertSchmidtNorm D := by
  have hh := (ofReal_norm_operatorTrace_le_nuclearNorm (C.adjoint.comp D)).trans
    (hilbertSchmidt_adjoint_comp_nuclearNorm_le hC hD)
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _), hilbertSchmidtNorm,
    ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] using ht

theorem norm_operatorTrace_compression_le {C : K →L[ℂ] H}
    (hC : IsHilbertSchmidt C) [SeparableSpace H] (R : H →L[ℂ] H) :
    ‖operatorTrace (C.adjoint.comp (R.comp C))‖ ≤ ‖R‖ * hilbertSchmidtNorm C ^ 2 := by
  calc
    _ ≤ hilbertSchmidtNorm C * hilbertSchmidtNorm (R.comp C) :=
      norm_operatorTrace_hilbertSchmidt_adjoint_comp_le hC (hC.comp_left R)
    _ ≤ hilbertSchmidtNorm C * (‖R‖ * hilbertSchmidtNorm C) :=
      mul_le_mul_of_nonneg_left (hilbertSchmidtNorm_comp_left_le hC R)
        (hilbertSchmidtNorm_nonneg C)
    _ = _ := by ring

theorem norm_operatorTrace_signedDamped_compression_le
    (A : H →L[ℂ] H) {C : K →L[ℂ] H} (hC : IsHilbertSchmidt C) [SeparableSpace H]
    {c : ℝ≥0} (hc : 0 < c) {a σ : ℝ} (ha : 0 ≤ a) (hσ : |σ| = 1)
    (hA : ∀ v, (c : ℝ) * ‖v‖ ^ 2 ≤ σ * (⟪v, A v⟫_ℂ).im) :
    ‖operatorTrace (signedDampedResolvent (compressedResolvent A C) a σ)‖ ≤
      a * (c : ℝ)⁻¹ * hilbertSchmidtNorm C ^ 2 := by
  have hp := compressedResolvent_signed_pushThrough A C hc ha hσ hA
  let R := Ring.inverse (signedColumnPerturbation A C a σ)
  have hT := hilbertSchmidt_adjoint_comp_isTraceClass hC (hC.comp_left R)
  rw [hp.1, operatorTrace_smul hT, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ha]
  calc
    _ ≤ a * (‖R‖ * hilbertSchmidtNorm C ^ 2) :=
      mul_le_mul_of_nonneg_left (norm_operatorTrace_compression_le hC R) ha
    _ ≤ a * ((c : ℝ)⁻¹ * hilbertSchmidtNorm C ^ 2) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hp.2.1 (sq_nonneg _)) ha
    _ = _ := by ring

def linkedResolventProduct (R₁ : H →L[ℂ] H) (R₂ : K →L[ℂ] K)
    (E : K →L[ℂ] H) : H →L[ℂ] H :=
  (R₁.comp E).comp (R₂.comp E.adjoint)

theorem norm_operatorTrace_linkedResolventProduct_le {E : K →L[ℂ] H}
    (hE : IsHilbertSchmidt E) [SeparableSpace K]
    (R₁ : H →L[ℂ] H) (R₂ : K →L[ℂ] K) :
    ‖operatorTrace (linkedResolventProduct R₁ R₂ E)‖ ≤
      ‖R₁‖ * ‖R₂‖ * hilbertSchmidtNorm E ^ 2 := by
  let F := (R₁.comp E).comp R₂
  have hF : IsHilbertSchmidt F := (hE.comp_left R₁).comp_right R₂
  have he : linkedResolventProduct R₁ R₂ E = F.comp E.adjoint := by
    simp only [linkedResolventProduct, F, ContinuousLinearMap.comp_assoc]
  rw [he]
  have hn := norm_operatorTrace_hilbertSchmidt_adjoint_comp_le hF.adjoint hE.adjoint
  rw [ContinuousLinearMap.adjoint_adjoint, hilbertSchmidtNorm_adjoint,
    hilbertSchmidtNorm_adjoint] at hn
  calc
    _ ≤ hilbertSchmidtNorm F * hilbertSchmidtNorm E := hn
    _ ≤ (‖R₂‖ * hilbertSchmidtNorm (R₁.comp E)) * hilbertSchmidtNorm E :=
      mul_le_mul_of_nonneg_right (hilbertSchmidtNorm_comp_right_le
        (hE.comp_left R₁) R₂) (hilbertSchmidtNorm_nonneg E)
    _ ≤ (‖R₂‖ * (‖R₁‖ * hilbertSchmidtNorm E)) * hilbertSchmidtNorm E :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hilbertSchmidtNorm_comp_left_le hE R₁) (norm_nonneg R₂))
          (hilbertSchmidtNorm_nonneg E)
    _ = _ := by ring

variable {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₁] [CompleteSpace K₂]

def columnInteraction (C₁ : K₁ →L[ℂ] H) (U : K₂ →L[ℂ] K₁)
    (C₂ : K₂ →L[ℂ] K) : K →L[ℂ] H :=
  (C₁.comp U).comp C₂.adjoint

theorem operatorTrace_compressed_pair_cyclic [FiniteDimensional ℂ K₁]
    (C₁ : K₁ →L[ℂ] H) (C₂ : K₂ →L[ℂ] K) (U : K₂ →L[ℂ] K₁)
    (R₁ : H →L[ℂ] H) (R₂ : K →L[ℂ] K) :
    operatorTrace ((C₁.adjoint.comp (R₁.comp C₁)).comp
      (U.comp ((C₂.adjoint.comp (R₂.comp C₂)).comp U.adjoint))) =
      operatorTrace (linkedResolventProduct R₁ R₂ (columnInteraction C₁ U C₂)) := by
  let F := R₁.comp (C₁.comp (U.comp
    (C₂.adjoint.comp (R₂.comp (C₂.comp U.adjoint)))))
  have hc := operatorTrace_cyclic (isTraceClass_of_finiteDimensional_domain F) C₁.adjoint
  simpa only [F, linkedResolventProduct, columnInteraction,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_assoc] using hc

theorem norm_operatorTrace_compressed_pair_le [FiniteDimensional ℂ K₁]
    [SeparableSpace K] (C₁ : K₁ →L[ℂ] H) (C₂ : K₂ →L[ℂ] K) (U : K₂ →L[ℂ] K₁)
    (hE : IsHilbertSchmidt (columnInteraction C₁ U C₂))
    (R₁ : H →L[ℂ] H) (R₂ : K →L[ℂ] K) :
    ‖operatorTrace ((C₁.adjoint.comp (R₁.comp C₁)).comp
      (U.comp ((C₂.adjoint.comp (R₂.comp C₂)).comp U.adjoint)))‖ ≤
      ‖R₁‖ * ‖R₂‖ * hilbertSchmidtNorm (columnInteraction C₁ U C₂) ^ 2 := by
  rw [operatorTrace_compressed_pair_cyclic]
  exact norm_operatorTrace_linkedResolventProduct_le hE R₁ R₂

theorem norm_operatorTrace_signedDamped_pair_le [FiniteDimensional ℂ K₁]
    [SeparableSpace K] (A₁ : H →L[ℂ] H) (A₂ : K →L[ℂ] K)
    (C₁ : K₁ →L[ℂ] H) (C₂ : K₂ →L[ℂ] K) (U : K₂ →L[ℂ] K₁)
    (hE : IsHilbertSchmidt (columnInteraction C₁ U C₂))
    {c₁ c₂ : ℝ≥0} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {a σ₁ σ₂ : ℝ} (ha : 0 ≤ a) (hσ₁ : |σ₁| = 1) (hσ₂ : |σ₂| = 1)
    (hA₁ : ∀ v, (c₁ : ℝ) * ‖v‖ ^ 2 ≤ σ₁ * (⟪v, A₁ v⟫_ℂ).im)
    (hA₂ : ∀ v, (c₂ : ℝ) * ‖v‖ ^ 2 ≤ σ₂ * (⟪v, A₂ v⟫_ℂ).im) :
    ‖operatorTrace ((signedDampedResolvent (compressedResolvent A₁ C₁) a σ₁).comp
      (U.comp ((signedDampedResolvent (compressedResolvent A₂ C₂) a σ₂).comp
        U.adjoint)))‖ ≤
      a ^ 2 * (c₁ : ℝ)⁻¹ * (c₂ : ℝ)⁻¹ *
        hilbertSchmidtNorm (columnInteraction C₁ U C₂) ^ 2 := by
  have hp₁ := compressedResolvent_signed_pushThrough A₁ C₁ hc₁ ha hσ₁ hA₁
  have hp₂ := compressedResolvent_signed_pushThrough A₂ C₂ hc₂ ha hσ₂ hA₂
  let R₁ := Ring.inverse (signedColumnPerturbation A₁ C₁ a σ₁)
  let R₂ := Ring.inverse (signedColumnPerturbation A₂ C₂ a σ₂)
  let B := (C₁.adjoint.comp (R₁.comp C₁)).comp
    (U.comp ((C₂.adjoint.comp (R₂.comp C₂)).comp U.adjoint))
  have he : (signedDampedResolvent (compressedResolvent A₁ C₁) a σ₁).comp
      (U.comp ((signedDampedResolvent (compressedResolvent A₂ C₂) a σ₂).comp U.adjoint)) =
      (a ^ 2 : ℂ) • B := by
    rw [hp₁.1, hp₂.1]
    ext w
    simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul, smul_smul, B, R₁, R₂,
      pow_two]
  rw [he, operatorTrace_smul (isTraceClass_of_finiteDimensional_domain B),
    norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
  calc
    _ ≤ a ^ 2 * (‖R₁‖ * ‖R₂‖ * hilbertSchmidtNorm (columnInteraction C₁ U C₂) ^ 2) :=
      mul_le_mul_of_nonneg_left (norm_operatorTrace_compressed_pair_le C₁ C₂ U hE R₁ R₂)
        (sq_nonneg a)
    _ ≤ a ^ 2 * ((c₁ : ℝ)⁻¹ * (c₂ : ℝ)⁻¹ *
        hilbertSchmidtNorm (columnInteraction C₁ U C₂) ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul hp₁.2.1 hp₂.2.1 (norm_nonneg R₂) (by positivity))
          (sq_nonneg _)) (sq_nonneg a)
    _ = _ := by ring

end HighDimensionalNeumannPolya
