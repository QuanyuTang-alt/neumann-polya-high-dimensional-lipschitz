module

public import HighDimensionalNeumannPolya.SingleSupportedPositionTrace

/-!
Hilbert--Schmidt factorization through actual spatial coefficients.
The trace of the resulting Fourier sandwich is the product of its
spatial and momentum scalar integrals. This also covers noncompact
integrable position densities.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace FourierTransform
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def mixedFourierFactor (a m : BoundedSymbol (Point d)) : FreeL2 d →L[ℂ] FreeL2 d :=
  (a.operator volume).comp ((fourierInvCLM ℂ (FreeL2 d)).comp (m.operator volume))

def mixedFourierKernel (a m : BoundedSymbol (Point d)) (x ξ : Point d) : ℂ :=
  a.symbol x * translationPhase ξ x * m.symbol ξ

theorem measurable_mixedFourierKernel (a m : BoundedSymbol (Point d)) :
    Measurable (Function.uncurry (mixedFourierKernel a m)) :=
  ((a.measurable.comp measurable_fst).mul
    ((continuous_translationPhase.comp continuous_swap).measurable)).mul
      (m.measurable.comp measurable_snd)

theorem mixedFourierKernel_memLp (a m : BoundedSymbol (Point d))
    (hm : MemLp m.symbol 2 volume) (x : Point d) :
    MemLp (fun ξ => (starRingEnd ℂ) (mixedFourierKernel a m x ξ)) 2 volume := by
  apply (hm.const_mul (a.symbol x)).congr_norm
  · exact (Complex.continuous_conj.measurable.comp
      ((measurable_mixedFourierKernel a m).comp
        (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ => by
      simp only [mixedFourierKernel, Complex.norm_conj, norm_mul,
        norm_translationPhase, mul_one]

def mixedFourierRow (a m : BoundedSymbol (Point d)) (hm : MemLp m.symbol 2 volume)
    (x : Point d) : FreeL2 d :=
  integralKernelRow (mixedFourierKernel a m x) (mixedFourierKernel_memLp a m hm x)

theorem mixedFourierRow_conj_kernel (a m : BoundedSymbol (Point d))
    (hm : MemLp m.symbol 2 volume) (x : Point d) :
    mixedFourierRow a m hm x =ᵐ[volume]
      fun ξ => (starRingEnd ℂ) (mixedFourierKernel a m x ξ) :=
  integralKernelRow_coeFn _ _

theorem mixedFourierFactor_rows (a m : BoundedSymbol (Point d))
    (hm : MemLp m.symbol 2 volume) (f : FreeL2 d) :
    mixedFourierFactor a m f =ᵐ[volume] fun x => ⟪mixedFourierRow a m hm x, f⟫_ℂ := by
  have hi := integrable_L2Symbol_product m hm f
  filter_upwards [a.operator_coeFn volume (𝓕⁻ (m.operator volume f)),
    inverseFourierL2_ae_eq_integral (m.operator volume f) hi] with x ha hF
  change a.operator volume (𝓕⁻ (m.operator volume f)) x = _
  rw [ha, hF, mixedFourierRow, inner_integralKernelRow, Real.fourierInv_eq,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [m.operator_coeFn volume f] with ξ hm'
  rw [hm']
  change a.symbol x * (translationPhase ξ x * (m.symbol ξ * f ξ)) =
    mixedFourierKernel a m x ξ * f ξ
  unfold mixedFourierKernel
  ring

theorem mixedFourierFactor_hilbertSchmidtSq_eq (a m : BoundedSymbol (Point d))
    (hm : MemLp m.symbol 2 volume) :
    hilbertSchmidtSq (mixedFourierFactor a m) =
      (∫⁻ x : Point d, ENNReal.ofReal (‖a.symbol x‖ ^ 2)) *
        ∫⁻ ξ : Point d, ENNReal.ofReal (‖m.symbol ξ‖ ^ 2) := by
  rw [hilbertSchmidtSq_of_rows_kernel _ (mixedFourierRow a m hm) _
    (mixedFourierFactor_rows a m hm) (mixedFourierRow_conj_kernel a m hm)]
  simp only [mixedFourierKernel, norm_mul, norm_translationPhase, mul_one, mul_pow,
    ENNReal.ofReal_mul (sq_nonneg _)]
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mul_const' _ _ (by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm)
        (Filter.Eventually.of_forall fun ξ => sq_nonneg ‖m.symbol ξ‖)]
    exact ENNReal.ofReal_ne_top)

theorem mixedFourierFactor_isHilbertSchmidt (a m : BoundedSymbol (Point d))
    (ha : MemLp a.symbol 2 volume) (hm : MemLp m.symbol 2 volume) :
    IsHilbertSchmidt (mixedFourierFactor a m) := by
  rw [IsHilbertSchmidt, mixedFourierFactor_hilbertSchmidtSq_eq a m hm]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha)
      (Filter.Eventually.of_forall fun x => sq_nonneg ‖a.symbol x‖),
    ← ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm)
      (Filter.Eventually.of_forall fun ξ => sq_nonneg ‖m.symbol ξ‖)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

theorem mixedFourier_kernel_inner (a b m n : BoundedSymbol (Point d)) (x ξ : Point d) :
    ⟪mixedFourierKernel a m x ξ, mixedFourierKernel b n x ξ⟫_ℂ =
      ((starRingEnd ℂ) (a.symbol x) * b.symbol x) *
        ((starRingEnd ℂ) (m.symbol ξ) * n.symbol ξ) := by
  have hp : (starRingEnd ℂ) (translationPhase ξ x) * translationPhase ξ x = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      norm_translationPhase]
    norm_num
  simp only [mixedFourierKernel, RCLike.inner_apply, map_mul]
  calc
    _ = ((starRingEnd ℂ) (a.symbol x) * b.symbol x) *
      ((starRingEnd ℂ) (m.symbol ξ) * n.symbol ξ) *
        ((starRingEnd ℂ) (translationPhase ξ x) * translationPhase ξ x) := by ring
    _ = _ := by rw [hp, mul_one]

theorem mixedFourierFactor_pairing_trace (a b m n : BoundedSymbol (Point d))
    (ha : MemLp a.symbol 2 volume) (hb : MemLp b.symbol 2 volume)
    (hm : MemLp m.symbol 2 volume) (hn : MemLp n.symbol 2 volume) :
    IsTraceClass ((mixedFourierFactor a m).adjoint * mixedFourierFactor b n) ∧
      operatorTrace ((mixedFourierFactor a m).adjoint * mixedFourierFactor b n) =
        (∫ x, (starRingEnd ℂ) (a.symbol x) * b.symbol x) *
          ∫ ξ, (starRingEnd ℂ) (m.symbol ξ) * n.symbol ξ := by
  have htrace := operatorTrace_adjoint_mul_eq_integral_kernel
    (mixedFourierFactor_isHilbertSchmidt a m ha hm)
    (mixedFourierFactor_isHilbertSchmidt b n hb hn)
    (mixedFourierRow a m hm) (mixedFourierRow b n hn)
    _ _ (mixedFourierFactor_rows a m hm) (mixedFourierFactor_rows b n hn)
    (mixedFourierRow_conj_kernel a m hm) (mixedFourierRow_conj_kernel b n hn)
    (measurable_mixedFourierKernel a m) (measurable_mixedFourierKernel b n)
  refine ⟨htrace.1, htrace.2.trans ?_⟩
  simp_rw [mixedFourier_kernel_inner, integral_const_mul]
  rw [integral_mul_const]

theorem adjoint_inverseFourierCLM :
    (fourierInvCLM ℂ (FreeL2 d)).adjoint = fourierCLM ℂ (FreeL2 d) := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪𝓕⁻ g, f⟫_ℂ = ⟪g, 𝓕 f⟫_ℂ
  rw [← Lp.inner_fourier_eq (𝓕⁻ g) f, fourier_fourierInv_eq]

/-- Associate the operator products before specializing to Fourier multipliers.
Keeping this identity on an abstract Hilbert space avoids expanding the
concrete L² maps when the exported proof is rechecked. -/
private theorem adjoint_factor_product {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B M N S T L Q : H →L[ℂ] H) (hS : S.adjoint = T) (hM : M.adjoint = L)
    (h : A.adjoint * B = Q) :
    (A.comp (S.comp M)).adjoint * (B.comp (S.comp N)) =
      L.comp ((T.comp (Q.comp S)).comp N) := by
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hS, hM, ← h]
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]

theorem mixedFourierFactor_adjoint_product (a b m n q : BoundedSymbol (Point d))
    (hprod : ∀ x, (starRingEnd ℂ) (a.symbol x) * b.symbol x = q.symbol x) :
    (mixedFourierFactor a m).adjoint * mixedFourierFactor b n =
      (m.conjugate.operator volume).comp
        ((fourierConjugateSymbol q).comp (n.operator volume)) := by
  have hab : (a.operator volume).adjoint * b.operator volume = q.operator volume := by
    apply ContinuousLinearMap.ext
    intro f
    rw [a.adjoint_operator]
    apply Lp.ext
    filter_upwards [a.conjugate.operator_coeFn volume (b.operator volume f),
      b.operator_coeFn volume f, q.operator_coeFn volume f] with x ha hb hq
    change a.conjugate.operator volume (b.operator volume f) x = q.operator volume f x
    rw [ha, hb, hq]
    change (starRingEnd ℂ) (a.symbol x) * (b.symbol x * f x) = q.symbol x * f x
    rw [← mul_assoc, hprod]
  exact adjoint_factor_product (a.operator volume) (b.operator volume)
    (m.operator volume) (n.operator volume) (fourierInvCLM ℂ (FreeL2 d))
    (fourierCLM ℂ (FreeL2 d)) (m.conjugate.operator volume) (q.operator volume)
    adjoint_inverseFourierCLM (m.adjoint_operator volume) hab

end HighDimensionalNeumannPolya
