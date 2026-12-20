module

public import HighDimensionalNeumannPolya.InsideLinearExpansion
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
Trace pairings of actual Hilbert--Schmidt integral operators.
Jointly measurable kernels give integrability before any product
integral or complex polarization formula is used.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

theorem kernel_norm_sq_integrable
    {A : FreeL2 d →L[ℂ] FreeL2 d} (hA : IsHilbertSchmidt A)
    (a : Point d → FreeL2 d) (K : Point d → Point d → ℂ)
    (hrow : ∀ f, A f =ᵐ[volume] fun ξ => ⟪a ξ, f⟫_ℂ)
    (hK : ∀ ξ, a ξ =ᵐ[volume] fun η => (starRingEnd ℂ) (K ξ η))
    (hm : Measurable (Function.uncurry K)) :
    Integrable (fun z : Point d × Point d => ‖K z.1 z.2‖ ^ 2) (volume.prod volume) := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    (hm.norm.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => sq_nonneg ‖K z.1 z.2‖)).mp
  change (∫⁻ z : Point d × Point d, ENNReal.ofReal (‖K z.1 z.2‖ ^ 2)
    ∂volume.prod volume) ≠ ∞
  rw [lintegral_prod (fun z : Point d × Point d => ENNReal.ofReal (‖K z.1 z.2‖ ^ 2))
      (ENNReal.measurable_ofReal.comp (hm.norm.pow_const 2)).aemeasurable,
    ← hilbertSchmidtSq_of_rows_kernel A a K hrow hK]
  exact hA.ne

theorem hilbertSchmidtSq_toReal_eq_integral_kernel
    {A : FreeL2 d →L[ℂ] FreeL2 d} (hA : IsHilbertSchmidt A)
    (a : Point d → FreeL2 d) (K : Point d → Point d → ℂ)
    (hrow : ∀ f, A f =ᵐ[volume] fun ξ => ⟪a ξ, f⟫_ℂ)
    (hK : ∀ ξ, a ξ =ᵐ[volume] fun η => (starRingEnd ℂ) (K ξ η))
    (hm : Measurable (Function.uncurry K)) :
    (hilbertSchmidtSq A).toReal =
      ∫ z : Point d × Point d, ‖K z.1 z.2‖ ^ 2 ∂volume.prod volume := by
  have hi := kernel_norm_sq_integrable hA a K hrow hK hm
  have he := ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun z => sq_nonneg ‖K z.1 z.2‖)
  rw [lintegral_prod (fun z : Point d × Point d => ENNReal.ofReal (‖K z.1 z.2‖ ^ 2))
      (ENNReal.measurable_ofReal.comp (hm.norm.pow_const 2)).aemeasurable,
    ← hilbertSchmidtSq_of_rows_kernel A a K hrow hK] at he
  have hr := congrArg ENNReal.toReal he
  have hn : 0 ≤ ∫ z : Point d × Point d, ‖K z.1 z.2‖ ^ 2 ∂volume.prod volume :=
    integral_nonneg (fun z : Point d × Point d => sq_nonneg ‖K z.1 z.2‖)
  simpa only [ENNReal.toReal_ofReal hn] using hr.symm

theorem operatorAddScaled_rows_kernel
    (A B : FreeL2 d →L[ℂ] FreeL2 d) (a b : Point d → FreeL2 d)
    (K L : Point d → Point d → ℂ)
    (ha : ∀ f, A f =ᵐ[volume] fun ξ => ⟪a ξ, f⟫_ℂ)
    (hb : ∀ f, B f =ᵐ[volume] fun ξ => ⟪b ξ, f⟫_ℂ)
    (hK : ∀ ξ, a ξ =ᵐ[volume] fun η => (starRingEnd ℂ) (K ξ η))
    (hL : ∀ ξ, b ξ =ᵐ[volume] fun η => (starRingEnd ℂ) (L ξ η)) (z : ℂ) :
    (∀ f, (A + z • B) f =ᵐ[volume]
      fun ξ => ⟪a ξ + (starRingEnd ℂ) z • b ξ, f⟫_ℂ) ∧
    (∀ ξ, a ξ + (starRingEnd ℂ) z • b ξ =ᵐ[volume]
      fun η => (starRingEnd ℂ) (K ξ η + z * L ξ η)) := by
  constructor
  · intro f
    filter_upwards [Lp.coeFn_add (A f) (z • B f), Lp.coeFn_smul z (B f), ha f, hb f]
      with ξ hs hz ha hb
    change (A f + z • B f) ξ = _
    rw [hs]
    change A f ξ + (z • B f) ξ = _
    rw [hz, ha]
    change ⟪a ξ, f⟫_ℂ + z * B f ξ = _
    rw [hb]
    simp only [inner_add_left, inner_smul_left, starRingEnd_self_apply]
  · intro ξ
    filter_upwards [Lp.coeFn_add (a ξ) ((starRingEnd ℂ) z • b ξ),
      Lp.coeFn_smul ((starRingEnd ℂ) z) (b ξ), hK ξ, hL ξ] with η hs hz hk hl
    rw [hs]
    change a ξ η + ((starRingEnd ℂ) z • b ξ) η = _
    rw [hz, hk]
    change (starRingEnd ℂ) (K ξ η) + (starRingEnd ℂ) z * b ξ η = _
    rw [hl]
    simp only [map_add, map_mul]

theorem kernel_pairing_integrable
    {A B : FreeL2 d →L[ℂ] FreeL2 d} (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B)
    (a b : Point d → FreeL2 d) (K L : Point d → Point d → ℂ)
    (ha : ∀ f, A f =ᵐ[volume] fun ξ => ⟪a ξ, f⟫_ℂ)
    (hb : ∀ f, B f =ᵐ[volume] fun ξ => ⟪b ξ, f⟫_ℂ)
    (hK : ∀ ξ, a ξ =ᵐ[volume] fun η => (starRingEnd ℂ) (K ξ η))
    (hL : ∀ ξ, b ξ =ᵐ[volume] fun η => (starRingEnd ℂ) (L ξ η))
    (hmK : Measurable (Function.uncurry K)) (hmL : Measurable (Function.uncurry L)) :
    Integrable (fun z : Point d × Point d => ⟪K z.1 z.2, L z.1 z.2⟫_ℂ)
      (volume.prod volume) := by
  have hiK := kernel_norm_sq_integrable hA a K ha hK hmK
  have hiL := kernel_norm_sq_integrable hB b L hb hL hmL
  apply (hiK.add hiL).mono'
  · exact (hmK.inner hmL).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun z => by
      change ‖⟪K z.1 z.2, L z.1 z.2⟫_ℂ‖ ≤ ‖K z.1 z.2‖ ^ 2 + ‖L z.1 z.2‖ ^ 2
      have hc := norm_inner_le_norm (𝕜 := ℂ) (K z.1 z.2) (L z.1 z.2)
      nlinarith only [hc, sq_nonneg (‖K z.1 z.2‖ - ‖L z.1 z.2‖),
        sq_nonneg ‖K z.1 z.2‖, sq_nonneg ‖L z.1 z.2‖]

theorem hilbertSchmidtProductTrace_eq_integral_kernel
    {A B : FreeL2 d →L[ℂ] FreeL2 d} (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B)
    (a b : Point d → FreeL2 d) (K L : Point d → Point d → ℂ)
    (ha : ∀ f, A f =ᵐ[volume] fun ξ => ⟪a ξ, f⟫_ℂ)
    (hb : ∀ f, B f =ᵐ[volume] fun ξ => ⟪b ξ, f⟫_ℂ)
    (hK : ∀ ξ, a ξ =ᵐ[volume] fun η => (starRingEnd ℂ) (K ξ η))
    (hL : ∀ ξ, b ξ =ᵐ[volume] fun η => (starRingEnd ℂ) (L ξ η))
    (hmK : Measurable (Function.uncurry K)) (hmL : Measurable (Function.uncurry L)) :
    hilbertSchmidtProductTrace A B =
      ∫ z : Point d × Point d, ⟪K z.1 z.2, L z.1 z.2⟫_ℂ ∂volume.prod volume := by
  have hi := kernel_pairing_integrable hA hB a b K L ha hb hK hL hmK hmL
  have he (w : ℂ) :
      (hilbertSchmidtSq (A + w • B)).toReal =
        ∫ z : Point d × Point d, ‖K z.1 z.2 + w * L z.1 z.2‖ ^ 2 ∂volume.prod volume := by
    obtain ⟨hr, hk⟩ := operatorAddScaled_rows_kernel A B a b K L ha hb hK hL w
    exact hilbertSchmidtSq_toReal_eq_integral_kernel (hA.add (hB.smul w))
      _ _ hr hk (hmK.add (measurable_const.mul hmL))
  have hiw (w : ℂ) :
      Integrable (fun z : Point d × Point d => ‖K z.1 z.2 + w * L z.1 z.2‖ ^ 2)
        (volume.prod volume) := by
    obtain ⟨hr, hk⟩ := operatorAddScaled_rows_kernel A B a b K L ha hb hK hL w
    exact kernel_norm_sq_integrable (hA.add (hB.smul w))
      _ _ hr hk (hmK.add (measurable_const.mul hmL))
  have he₁ : (hilbertSchmidtSq (A + B)).toReal =
      ∫ z : Point d × Point d, ‖K z.1 z.2 + L z.1 z.2‖ ^ 2 ∂volume.prod volume := by
    simpa only [one_smul, one_mul] using he 1
  have hn₁ : (-1 : ℂ) • B = -B := by
    apply ContinuousLinearMap.ext
    intro v
    change (-1 : ℂ) • B v = -B v
    exact neg_one_smul (R := ℂ) (B v)
  have hnI : (-Complex.I) • B = -(Complex.I • B) := by
    apply ContinuousLinearMap.ext
    intro v
    change (-Complex.I) • B v = -(Complex.I • B v)
    exact neg_smul Complex.I (B v)
  have he₂ : (hilbertSchmidtSq (A - B)).toReal =
      ∫ z : Point d × Point d, ‖K z.1 z.2 - L z.1 z.2‖ ^ 2 ∂volume.prod volume := by
    simpa only [hn₁, neg_one_mul, sub_eq_add_neg] using he (-1)
  have he₃ : (hilbertSchmidtSq (A - Complex.I • B)).toReal =
      ∫ z : Point d × Point d, ‖K z.1 z.2 - Complex.I * L z.1 z.2‖ ^ 2
        ∂volume.prod volume := by
    simpa only [hnI, neg_mul, sub_eq_add_neg] using he (-Complex.I)
  have he₄ := he Complex.I
  have hre : (∫ z : Point d × Point d, ⟪K z.1 z.2, L z.1 z.2⟫_ℂ
      ∂volume.prod volume).re =
      ∫ z : Point d × Point d, (⟪K z.1 z.2, L z.1 z.2⟫_ℂ).re ∂volume.prod volume := by
    simpa only [RCLike.re_eq_complex_re] using (integral_re hi).symm
  have him : (∫ z : Point d × Point d, ⟪K z.1 z.2, L z.1 z.2⟫_ℂ
      ∂volume.prod volume).im =
      ∫ z : Point d × Point d, (⟪K z.1 z.2, L z.1 z.2⟫_ℂ).im ∂volume.prod volume := by
    simpa only [RCLike.im_eq_complex_im] using (integral_im hi).symm
  apply Complex.ext
  · simp only [hilbertSchmidtProductTrace, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      sub_zero, add_zero, he₁, he₂]
    rw [hre, ← integral_sub (by simpa only [one_mul] using hiw 1)
      (by simpa only [neg_one_mul, sub_eq_add_neg] using hiw (-1)), ← integral_div]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro z
    simpa only [pow_two, RCLike.re_eq_complex_re] using
      (re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four
        (𝕜 := ℂ) (K z.1 z.2) (L z.1 z.2)).symm
  · simp only [hilbertSchmidtProductTrace, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      zero_add, add_zero, he₃, he₄]
    rw [him, ← integral_sub (by simpa only [neg_mul, sub_eq_add_neg] using hiw (-Complex.I))
      (by simpa using hiw Complex.I), ← integral_div]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro z
    simpa only [pow_two, RCLike.im_eq_complex_im, RCLike.I_to_complex, smul_eq_mul] using
      (im_inner_eq_norm_sub_i_smul_mul_self_sub_norm_add_i_smul_mul_self_div_four
        (𝕜 := ℂ) (K z.1 z.2) (L z.1 z.2)).symm

theorem operatorTrace_adjoint_mul_eq_integral_kernel
    {A B : FreeL2 d →L[ℂ] FreeL2 d} (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B)
    (a b : Point d → FreeL2 d) (K L : Point d → Point d → ℂ)
    (ha : ∀ f, A f =ᵐ[volume] fun ξ => ⟪a ξ, f⟫_ℂ)
    (hb : ∀ f, B f =ᵐ[volume] fun ξ => ⟪b ξ, f⟫_ℂ)
    (hK : ∀ ξ, a ξ =ᵐ[volume] fun η => (starRingEnd ℂ) (K ξ η))
    (hL : ∀ ξ, b ξ =ᵐ[volume] fun η => (starRingEnd ℂ) (L ξ η))
    (hmK : Measurable (Function.uncurry K)) (hmL : Measurable (Function.uncurry L)) :
    IsTraceClass (A.adjoint * B) ∧
    operatorTrace (A.adjoint * B) =
      ∫ ξ : Point d, ∫ η : Point d, ⟪K ξ η, L ξ η⟫_ℂ := by
  refine ⟨hilbertSchmidt_mul_isTraceClass hA.adjoint hB, ?_⟩
  change operatorTrace (A.adjoint.comp B) = _
  rw [operatorTrace_hilbertSchmidt_adjoint_comp hA hB,
    hilbertSchmidtProductTrace_eq_integral_kernel hA hB a b K L ha hb hK hL hmK hmL]
  exact integral_prod _ (kernel_pairing_integrable hA hB a b K L ha hb hK hL hmK hmL)

end HighDimensionalNeumannPolya
