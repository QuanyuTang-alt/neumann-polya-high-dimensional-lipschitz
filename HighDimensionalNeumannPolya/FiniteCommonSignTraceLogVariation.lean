module

public import HighDimensionalNeumannPolya.SignedImaginaryCoerciveInverse
public import HighDimensionalNeumannPolya.FiniteNuclearTrace
public import HighDimensionalNeumannPolya.NuclearLogAffineIntegration

/-!
Actual finite matrix trace logarithms under a common imaginary sign.
Arbitrary self-adjoint perturbations obey the nuclear norm bound.
All positive spectral-parameter resolvents are discharged from the
signed numerical range, rather than supplied as additional hypotheses.
-/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]

def finiteMatrixTraceOperator (A : H →L[ℂ] H) : TraceOperator H H :=
  ⟨A, isTraceClass_of_finiteDimensional_domain A⟩

def finiteMatrixTraceLog (A : H →L[ℂ] H) : ℂ :=
  operatorTrace (TraceOperator.spectralLog (finiteMatrixTraceOperator (1 - A)) 1).operator

omit [FiniteDimensional ℂ H] in
theorem norm_operatorTrace_mul_traceOperator_le (R : H →L[ℂ] H) (Y : TraceOperator H H) :
    ‖operatorTrace (R * Y.operator)‖ ≤ ‖R‖ * ‖Y‖ := by
  have hT : IsTraceClass (R * Y.operator) := Y.traceClass.comp_left R
  have ht := ENNReal.toReal_mono hT.nuclearNorm_lt_top.ne
    (ofReal_norm_operatorTrace_le_nuclearNorm (R * Y.operator))
  have hn : ‖operatorTrace (R * Y.operator)‖ ≤ traceNorm (R * Y.operator) := by
    simpa only [traceNorm, ENNReal.toReal_ofReal (norm_nonneg _)] using ht
  exact hn.trans (traceNorm_comp_left_le Y.traceClass R)

theorem finiteMatrix_commonSign_positive_resolvents (A : H →L[ℂ] H)
    (Y : TraceOperator H H) (hY : IsSelfAdjoint Y.operator)
    {c : ℝ≥0} (hc : 0 < c) {σ : ℝ} (hσ : |σ| = 1)
    (hA : ∀ v, (c : ℝ) * ‖v‖ ^ 2 ≤ σ * (⟪v, A v⟫_ℂ).im)
    (θ r : ℝ) (hr : 0 < r) :
    IsUnit (1 - (r⁻¹ : ℂ) •
      (finiteMatrixTraceOperator (1 - A) + (θ : ℂ) • Y).operator) := by
  let c' : ℝ≥0 := ⟨(c : ℝ) * r⁻¹, mul_nonneg c.coe_nonneg (inv_nonneg.mpr hr.le)⟩
  have hc' : 0 < c' := mul_pos (show (0 : ℝ) < c from hc) (inv_pos.mpr hr)
  apply (signedImaginaryCoercivity_isUnit_inverse_norm_le _ hc' hσ ?_).1
  intro v
  have hself : (⟪v, v⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) v
  have he := mul_le_mul_of_nonneg_left (hA v) (inv_nonneg.mpr hr.le)
  change ((c : ℝ) * r⁻¹) * ‖v‖ ^ 2 ≤ _
  simpa only [finiteMatrixTraceOperator, TraceOperator.operator_add, TraceOperator.operator_smul,
    sub_apply, smul_apply, add_apply, one_apply_eq_self, inner_sub_right, inner_add_right,
    inner_smul_right, Complex.sub_im, Complex.add_im, Complex.mul_im,
    ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_add,
    selfAdjoint_inner_im_zero Y.operator hY v,
    hself, mul_zero, add_zero, zero_sub, mul_neg, neg_neg, mul_left_comm, mul_assoc] using he

theorem finiteMatrix_commonSign_traceLog_difference_norm_le (A : H →L[ℂ] H)
    (Y : TraceOperator H H) (hY : IsSelfAdjoint Y.operator)
    {c : ℝ≥0} (hc : 0 < c) {σ : ℝ} (hσ : |σ| = 1)
    (hA : ∀ v, (c : ℝ) * ‖v‖ ^ 2 ≤ σ * (⟪v, A v⟫_ℂ).im) :
    ‖finiteMatrixTraceLog (A - Y.operator) - finiteMatrixTraceLog A‖ ≤
      (c : ℝ)⁻¹ * ‖Y‖ := by
  let B := finiteMatrixTraceOperator (1 - A)
  have hunit : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, 0 < r →
      IsUnit (1 - (r⁻¹ : ℂ) • (B + (θ : ℂ) • Y).operator) :=
    fun θ _ r hr => finiteMatrix_commonSign_positive_resolvents A Y hY hc hσ hA θ r hr
  have hbnd : ∀ θ ∈ Ioc (0 : ℝ) 1,
      ‖TraceOperator.spectralAffineTraceKernel B Y 1 θ‖ ≤ (c : ℝ)⁻¹ * ‖Y‖ := by
    intro θ _
    have hinv := signedImaginaryCoercivity_selfAdjoint_perturbation_inverse A Y.operator
      hY hc hσ hA θ
    have he : 1 - (B + (θ : ℂ) • Y).operator = A - (θ : ℂ) • Y.operator := by
      simp only [B, finiteMatrixTraceOperator, TraceOperator.operator_add, TraceOperator.operator_smul]
      abel
    dsimp only [TraceOperator.spectralAffineTraceKernel]
    simp only [inv_one, Complex.ofReal_one, one_smul, relativeResolvent, he]
    exact (norm_operatorTrace_mul_traceOperator_le _ Y).trans
      (mul_le_mul_of_nonneg_right hinv.2 (norm_nonneg Y))
  have hout := TraceOperator.trace_spectralLog_affine_norm_le B Y
    (by norm_num : (0 : ℝ) < 1) hunit hbnd
  have he : B + Y = finiteMatrixTraceOperator (1 - (A - Y.operator)) := by
    apply TraceOperator.ext
    simp only [B, finiteMatrixTraceOperator, TraceOperator.operator_add]
    abel
  simpa only [he, B, finiteMatrixTraceLog, inv_one, one_mul] using hout

theorem finiteMatrix_commonSign_traceLog_endpoints_norm_le (A : H →L[ℂ] H)
    (Y : TraceOperator H H) (hY : IsSelfAdjoint Y.operator)
    {c : ℝ≥0} (hc : 0 < c) {σ : ℝ} (hσ : |σ| = 1)
    (hA : ∀ v, (c : ℝ) * ‖v‖ ^ 2 ≤ σ * (⟪v, A v⟫_ℂ).im) :
    ‖finiteMatrixTraceLog (A - Y.operator) - finiteMatrixTraceLog (A + Y.operator)‖ ≤
      2 * (c : ℝ)⁻¹ * ‖Y‖ := by
  have hminus := finiteMatrix_commonSign_traceLog_difference_norm_le A Y hY hc hσ hA
  have hplus := finiteMatrix_commonSign_traceLog_difference_norm_le A (-Y) hY.neg hc hσ hA
  simp only [TraceOperator.operator_neg, sub_neg_eq_add, norm_neg] at hplus
  have he : finiteMatrixTraceLog (A - Y.operator) - finiteMatrixTraceLog (A + Y.operator) =
      (finiteMatrixTraceLog (A - Y.operator) - finiteMatrixTraceLog A) +
        (finiteMatrixTraceLog A - finiteMatrixTraceLog (A + Y.operator)) := by abel
  rw [he]
  exact (norm_add_le _ _).trans
    ((add_le_add hminus (by simpa only [norm_sub_rev] using hplus)).trans_eq (by ring))

theorem finiteMatrix_commonSign_block_traceLog_endpoints_norm_le
    (V X : H →L[ℂ] H) (hX : IsSelfAdjoint X)
    (Y : TraceOperator H H) (hY : IsSelfAdjoint Y.operator)
    {Λ κ u σ : ℝ} (hΛ : 0 < Λ) (hκ : 0 < κ) (hu : 0 < u) (hσ : |σ| = 1)
    (hV : ∀ v, κ * u * ‖v‖ ^ 2 ≤ σ * (⟪v, V v⟫_ℂ).im) :
    ‖finiteMatrixTraceLog ((Λ : ℂ) • V - X - Y.operator) -
      finiteMatrixTraceLog ((Λ : ℂ) • V - X + Y.operator)‖ ≤
        2 * ‖Y‖ / (Λ * κ * u) := by
  let c : ℝ≥0 := ⟨Λ * κ * u, by positivity⟩
  have hc : 0 < c := mul_pos (mul_pos hΛ hκ) hu
  have hA : ∀ v, (c : ℝ) * ‖v‖ ^ 2 ≤
      σ * (⟪v, ((Λ : ℂ) • V - X) v⟫_ℂ).im := by
    intro v
    have he := mul_le_mul_of_nonneg_left (hV v) hΛ.le
    change (Λ * κ * u) * ‖v‖ ^ 2 ≤ _
    simpa only [sub_apply, smul_apply, inner_sub_right, inner_smul_right, Complex.sub_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_add,
      selfAdjoint_inner_im_zero X hX v, sub_zero, add_zero, mul_left_comm, mul_assoc] using he
  exact (finiteMatrix_commonSign_traceLog_endpoints_norm_le
    ((Λ : ℂ) • V - X) Y hY hc hσ hA).trans_eq (by
      dsimp only [c]
      rw [div_eq_mul_inv]
      ac_rfl)

end HighDimensionalNeumannPolya
