module

public import HighDimensionalNeumannPolya.WeakCompression
public import HighDimensionalNeumannPolya.UniversalStripConstants

/-! A single analytic sign suffices for a row. Its scalar spectral
weight is recovered by taking the signed imaginary part. -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace ContDiff
namespace HighDimensionalNeumannPolya

variable {H K : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [FiniteDimensional ℂ H] [FiniteDimensional ℂ K]
  {a σ : ℝ}

theorem stripTrace_imaginary {L : K →L[ℂ] K} (h : IsSelfAdjoint L)
    (ha : 0 ≤ a) (hσ : |σ| = 1) :
    stripTrace L a = -σ * (operatorTrace (signedDampedResolvent L a σ)).im := by
  have hs := operatorTrace_adjoint (isTraceClass_of_finiteDimensional_domain
    (signedDampedResolvent L a 1))
  rw [signedDampedResolvent_adjoint h ha] at hs
  rw [stripTrace,compressedPositiveResolvent_two_sign_formula h ha,
    ← finiteOperatorTrace_apply,map_smul,map_sub,finiteOperatorTrace_apply,finiteOperatorTrace_apply,
    hs,Complex.star_def]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hσ with he|he
  · subst σ
    norm_num [smul_eq_mul, Complex.mul_re,Complex.inv_re,Complex.inv_im]
    ring
  · subst σ
    rw [hs,Complex.star_def]
    norm_num [smul_eq_mul, Complex.mul_re,Complex.inv_re,Complex.inv_im]
    ring

omit [FiniteDimensional ℂ H] in
theorem stripTrace_integral_signed {A : ℝ → H →L[ℂ] H} (hm : Measurable A)
    (hs : ∀ x, IsSelfAdjoint (A x)) (C : K →L[ℂ] H) (ha : 0 ≤ a) (hσ : |σ| = 1)
    {ρ : ℝ → ℝ} (hi : Integrable ρ) (hr : Measurable ρ) (hn : ∀ x, 0 ≤ ρ x)
    {S : Set ℝ} (hc : Function.support ρ ⊆ S) :
    (∫ x, stripTrace (compressedResolvent (A x) C) a ∂densityLaw ρ) ≤
      ‖∫ x in S, (ρ x:ℂ) * operatorTrace
        (signedDampedResolvent (compressedResolvent (A x) C) a σ)‖ := by
  have hh : Integrable (fun x => (ρ x:ℂ)) := Complex.ofRealCLM.integrable_comp hi
  have hi' := integrable_density_signedCompressedTrace volume hm hs C hh ha hσ
  let f (x : ℝ) := (ρ x:ℂ) * operatorTrace
    (signedDampedResolvent (compressedResolvent (A x) C) a σ)
  have eq : (∫ x in S, f x) = ∫ x, f x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : ρ x = 0 := by_contra fun he => hx (hc he)
    simp [f,hz]
  rw [integral_densityLaw hr hn,eq]
  have heq : (∫ x, ρ x * stripTrace (compressedResolvent (A x) C) a) =
      -σ * (∫ x, f x).im := by
    have hfi := integral_im (show Integrable f volume from hi')
    simp only [RCLike.im_eq_complex_im] at hfi
    rw [← hfi,← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [stripTrace_imaginary (compressedResolvent_selfAdjoint (hs x) C) ha hσ, f,
        Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      ring
  rw [heq]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_neg,hσ,one_mul]
  exact Complex.abs_im_le_norm _

end HighDimensionalNeumannPolya
