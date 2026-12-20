module

public import HighDimensionalNeumannPolya.SupportedSquarePosition

/-!
Intrinsic Hilbert--Schmidt estimates for the actual supported q P
operator and its heat-damping error. The error square retains τ²,
uniformly in the domain.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem supportedSquarePositionOperator_hilbertSchmidtSq_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    {ε : ℝ≥0} {t C D : ℝ} {N M : ℕ} {f g : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfc : PhysicalPolynomialControl ε t N C f)
    (hgc : PhysicalPolynomialControl ε t M D g)
    (e : Point d) (he : ‖e‖ = 1) :
    hilbertSchmidtSq (supportedSquarePositionOperator Ω hf hg hsf hsg) ≤
      ENNReal.ofReal ((C * D) ^ 2) *
        frozenPositionKernelSq Ω ε (2 * (N + M)) 2 t e := by
  rw [hilbertSchmidtSq_of_rows_kernel _
    (supportedSquarePositionRow Ω hfinite hf hg hsf hsg) _
    (supportedSquarePositionOperator_rows Ω hfinite hf hg hsf hsg)
    (supportedSquarePositionRow_conj_kernel Ω hfinite hf hg hsf hsg)]
  have hpoint (ξ η : Point d) :
      ENNReal.ofReal (‖supportedSquarePositionKernel Ω f g ξ η‖ ^ 2) ≤
        ENNReal.ofReal ((C * D) ^ 2) * ENNReal.ofReal
          (frozenPolynomialOverlap ε (2 * (N + M)) t e (η - ξ) ξ *
            momentumLength (η - ξ) ^ (2 * 2) * ‖positionKernel Ω ξ η‖ ^ 2) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg (C * D))]
    apply ENNReal.ofReal_le_ofReal
    have hneg : momentumLength (ξ - η) = momentumLength (η - ξ) := by
      rw [show ξ - η = -(η - ξ) by abel, momentumLength_neg]
    unfold supportedSquarePositionKernel
    simp only [norm_mul, mul_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, hneg, abs_of_nonneg (momentumLength_nonneg _), ← pow_mul]
    convert (mul_le_mul_of_nonneg_right
      (hsf.endpoint_product_sq_le hsg hC hD hfc hgc e he ξ η)
      (mul_nonneg (pow_nonneg (momentumLength_nonneg (η - ξ)) (2 * 2))
        (sq_nonneg ‖positionKernel Ω ξ η‖))) using 1 <;> ring
  have hm := lintegral_mono (μ := volume) fun ξ => lintegral_mono (μ := volume) (hpoint ξ)
  refine hm.trans_eq ?_
  unfold frozenPositionKernelSq
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem supportedSquarePositionOperator_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d)
    {ε : ℝ≥0} {t T C D : ℝ} {N M : ℕ} {f g : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfc : PhysicalPolynomialControl ε t N C f)
    (hgc : PhysicalPolynomialControl ε t M D g)
    (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1) :
    hilbertSchmidtSq (supportedSquarePositionOperator Ω hf hg hsf hsg) ≤
      ENNReal.ofReal ((C * D) ^ 2 * frozenOverlapMassBound ε (2 * (N + M)) T *
        displacementGaussianHeatConstant (fullWeightExponent ε / 32) 2 *
          domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
            normalizedHeatLoss Ω hfinite (1 / 4)) := by
  have h := (supportedSquarePositionOperator_hilbertSchmidtSq_le Ω hfinite hf hg hsf hsg
    hC hD hfc hgc e he).trans (mul_le_mul' (le_refl (ENNReal.ofReal ((C * D) ^ 2)))
      (frozenPositionKernelSq_heat_le Ω hfinite hpos hd ε (2 * (N + M))
        (by norm_num : 1 ≤ 2) ht htT hp e he))
  rw [← ENNReal.ofReal_mul (sq_nonneg (C * D))] at h
  exact h.trans_eq (by congr 1; ring)

theorem supportedDampingError_hilbertSchmidtSq_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t C D : ℝ} {N M : ℕ} {f g : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfc : PhysicalPolynomialControl ε t N C f)
    (hgc : PhysicalPolynomialControl ε t M D g)
    (e : Point d) (he : ‖e‖ = 1) :
    hilbertSchmidtSq (supportedSquarePositionOperator Ω hf hg hsf hsg -
      supportedDampedOperator Ω hτ hf hg hsf hsg) ≤
      ENNReal.ofReal ((C * D) ^ 2) *
        frozenDampingErrorKernelSq Ω ε (2 * (N + M)) t τ e := by
  rw [operatorSub_hilbertSchmidtSq_eq _ _
    (supportedSquarePositionRow Ω hfinite hf hg hsf hsg)
    (supportedDampedRow Ω hfinite hτ hf hg hsf hsg) _ _
    (supportedSquarePositionOperator_rows Ω hfinite hf hg hsf hsg)
    (supportedDampedOperator_rows Ω hfinite hτ hf hg hsf hsg)
    (supportedSquarePositionRow_conj_kernel Ω hfinite hf hg hsf hsg)
    (supportedDampedRow_conj_kernel Ω hfinite hτ hf hg hsf hsg)]
  have hpoint (ξ η : Point d) :
      ENNReal.ofReal
        (‖supportedSquarePositionKernel Ω f g ξ η - supportedDampedKernel Ω τ f g ξ η‖ ^ 2) ≤
        ENNReal.ofReal ((C * D) ^ 2) * ENNReal.ofReal
          (frozenPolynomialOverlap ε (2 * (N + M)) t e (η - ξ) ξ *
            (momentumLength (η - ξ) ^ 2 -
              dampedDisplacement τ (momentumLength (η - ξ) ^ 2)) ^ 2 *
                ‖positionKernel Ω ξ η‖ ^ 2) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg (C * D))]
    apply ENNReal.ofReal_le_ofReal
    have hneg : momentumLength (ξ - η) = momentumLength (η - ξ) := by
      rw [show ξ - η = -(η - ξ) by abel, momentumLength_neg]
    have hk : supportedSquarePositionKernel Ω f g ξ η -
        supportedDampedKernel Ω τ f g ξ η =
        (physicalRealSymbol f ξ : ℂ) *
          (((momentumLength (ξ - η) ^ 2 -
            dampedDisplacement τ (momentumLength (ξ - η) ^ 2) : ℝ) : ℂ) *
              positionKernel Ω ξ η) * (physicalRealSymbol g η : ℂ) := by
      unfold supportedSquarePositionKernel supportedDampedKernel
      push_cast
      ring
    rw [hk]
    simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hneg]
    convert (mul_le_mul_of_nonneg_right
      (hsf.endpoint_product_sq_le hsg hC hD hfc hgc e he ξ η)
      (mul_nonneg (sq_nonneg (momentumLength (η - ξ) ^ 2 -
        dampedDisplacement τ (momentumLength (η - ξ) ^ 2)))
          (sq_nonneg ‖positionKernel Ω ξ η‖))) using 1 <;> ring
  have hm := lintegral_mono (μ := volume) fun ξ => lintegral_mono (μ := volume) (hpoint ξ)
  refine hm.trans_eq ?_
  unfold frozenDampingErrorKernelSq
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem supportedDampingError_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t T C D : ℝ} {N M : ℕ} {f g : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfc : PhysicalPolynomialControl ε t N C f)
    (hgc : PhysicalPolynomialControl ε t M D g)
    (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1) :
    hilbertSchmidtSq (supportedSquarePositionOperator Ω hf hg hsf hsg -
      supportedDampedOperator Ω hτ hf hg hsf hsg) ≤
      ENNReal.ofReal ((τ : ℝ) ^ 2 / 4 *
        ((C * D) ^ 2 * frozenOverlapMassBound ε (2 * (N + M)) T *
          displacementGaussianHeatConstant (fullWeightExponent ε / 32) 4 *
            domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
              normalizedHeatLoss Ω hfinite (1 / 4))) := by
  have h := (supportedDampingError_hilbertSchmidtSq_le Ω hfinite hτ hf hg hsf hsg
    hC hD hfc hgc e he).trans (mul_le_mul' (le_refl (ENNReal.ofReal ((C * D) ^ 2)))
      (frozenDampingErrorKernelSq_heat_le Ω hfinite hpos hd ε (2 * (N + M))
        ht htT hτ hp e he))
  rw [← ENNReal.ofReal_mul (sq_nonneg (C * D))] at h
  exact h.trans_eq (by congr 1; ac_rfl)

end HighDimensionalNeumannPolya
