module

public import HighDimensionalNeumannPolya.SymbolKernelRows
public import HighDimensionalNeumannPolya.SupportedFixedProducts
public import HighDimensionalNeumannPolya.KernelProductTrace
public import HighDimensionalNeumannPolya.WeightedDoubleTrace

/-!
Actual supported heat-damped position sandwiches. The polynomial
majorant is derived from the values of the endpoint symbols; the
Hilbert--Schmidt bound is relative to the domain heat loss.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace FourierTransform
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem PhysicalSupported.endpoint_product_sq_le
    {ε : ℝ≥0} {t C D : ℝ} {N M : ℕ} {f g : Point d → ℝ}
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfc : PhysicalPolynomialControl ε t N C f)
    (hgc : PhysicalPolynomialControl ε t M D g)
    (e : Point d) (he : ‖e‖ = 1) (ξ η : Point d) :
    physicalRealSymbol f ξ ^ 2 * physicalRealSymbol g η ^ 2 ≤
      (C * D) ^ 2 * frozenPolynomialOverlap ε (2 * (N + M)) t e (η - ξ) ξ := by
  have hsum : ξ + (η - ξ) = η := by abel
  by_cases hx : 0 ≤ frozenXSymbol ε ((d : ℝ) / 2) t ξ
  · by_cases hy : 0 ≤ frozenXSymbol ε ((d : ℝ) / 2) t η
    · have hmem : ξ ∈ frozenSupportIntersection ε t (η - ξ) := by
        change 0 ≤ frozenXSymbol ε ((d : ℝ) / 2) t ξ ∧
          0 ≤ frozenXSymbol ε ((d : ℝ) / 2) t (ξ + (η - ξ))
        exact ⟨hx, by rwa [hsum]⟩
      rw [frozenPolynomialOverlap, indicator_of_mem hmem, hsum]
      let B := endpointPolynomialBase ε e ξ + endpointPolynomialBase ε e η
      have hB : 0 ≤ B := add_nonneg (endpointPolynomialBase_nonneg ε e ξ)
        (endpointPolynomialBase_nonneg ε e η)
      have hf : |physicalRealSymbol f ξ| ≤ C * B ^ N :=
        (hfc e he ξ hx).1.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (endpointPolynomialBase_nonneg ε e ξ)
            (le_add_of_nonneg_right (endpointPolynomialBase_nonneg ε e η)) N) hC)
      have hg : |physicalRealSymbol g η| ≤ D * B ^ M :=
        (hgc e he η hy).1.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (endpointPolynomialBase_nonneg ε e η)
            (le_add_of_nonneg_left (endpointPolynomialBase_nonneg ε e ξ)) M) hD)
      have h := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (mul_le_mul hf hg (abs_nonneg _) (mul_nonneg hC (pow_nonneg hB N))) 2
      calc
        _ = (|physicalRealSymbol f ξ| * |physicalRealSymbol g η|) ^ 2 := by
          rw [mul_pow, sq_abs, sq_abs]
        _ ≤ (C * B ^ N * (D * B ^ M)) ^ 2 := h
        _ = (C * D) ^ 2 * B ^ (2 * (N + M)) := by
          rw [show C * B ^ N * (D * B ^ M) = C * D * B ^ (N + M) by
            rw [pow_add]; ring, mul_pow, ← pow_mul, Nat.mul_comm]
    · have hy' : physicalXSymbol ε ((d : ℝ) / 2) t (physicalMomentum η) < 0 := by
        rw [physicalXSymbol_physicalMomentum]
        exact lt_of_not_ge hy
      change f (physicalMomentum ξ) ^ 2 * g (physicalMomentum η) ^ 2 ≤ _
      rw [hsg _ hy', zero_pow (by decide : 2 ≠ 0), mul_zero]
      exact mul_nonneg (sq_nonneg _) (frozenPolynomialOverlap_nonneg ε _ t e (η - ξ) ξ)
  · have hx' : physicalXSymbol ε ((d : ℝ) / 2) t (physicalMomentum ξ) < 0 := by
      rw [physicalXSymbol_physicalMomentum]
      exact lt_of_not_ge hx
    rw [physicalRealSymbol, hsf _ hx', zero_pow (by decide : 2 ≠ 0), zero_mul]
    exact mul_nonneg (sq_nonneg _) (frozenPolynomialOverlap_nonneg ε _ t e (η - ξ) ξ)

def supportedDampedOperator (Ω : Opens (Point d)) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t : ℝ} {f g : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  ((supportedPolynomialBoundedSymbol hf hsf).operator volume).comp
    ((dampedPositionOperator Ω τ hτ).comp
      ((supportedPolynomialBoundedSymbol hg hsg).operator volume))

def supportedDampedKernel (Ω : Opens (Point d)) (τ : ℝ≥0) (f g : Point d → ℝ)
    (ξ η : Point d) : ℂ :=
  (physicalRealSymbol f ξ : ℂ) *
    ((dampedDisplacement τ (momentumLength (ξ - η) ^ 2) : ℂ) * positionKernel Ω ξ η) *
      (physicalRealSymbol g η : ℂ)

def supportedDampedRow (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t : ℝ} {f g : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g) :
    Point d → FreeL2 d :=
  multiplierSandwichRow (supportedPolynomialBoundedSymbol hf hsf)
    (supportedPolynomialBoundedSymbol hg hsg) (dampedPositionRow Ω hfinite τ hτ)

theorem supportedDampedOperator_rows (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t : ℝ} {f g : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g) (u : FreeL2 d) :
    supportedDampedOperator Ω hτ hf hg hsf hsg u =ᵐ[volume]
      fun ξ => ⟪supportedDampedRow Ω hfinite hτ hf hg hsf hsg ξ, u⟫_ℂ :=
  multiplierSandwich_rows _ _ _ _ (dampedPositionOperator_rows Ω hfinite hτ) u

theorem supportedDampedRow_conj_kernel (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t : ℝ} {f g : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g) (ξ : Point d) :
    supportedDampedRow Ω hfinite hτ hf hg hsf hsg ξ =ᵐ[volume]
      fun η => (starRingEnd ℂ) (supportedDampedKernel Ω τ f g ξ η) :=
  multiplierSandwichRow_coeFn _ _ _ _ (dampedPositionRow_conj_kernel Ω hfinite hτ) ξ

theorem measurable_supportedDampedKernel (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (τ : ℝ≥0) {f g : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    Measurable (Function.uncurry (supportedDampedKernel Ω τ f g)) := by
  have hq : Continuous (fun z : Point d × Point d =>
      dampedDisplacement τ (momentumLength (z.1 - z.2) ^ 2)) := by
    unfold dampedDisplacement
    exact (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul
      ((continuous_momentumLength.comp (continuous_fst.sub continuous_snd)).pow 2)))).div_const _
  exact ((Complex.measurable_ofReal.comp
    ((contDiff_physicalRealSymbol hf).continuous.measurable.comp measurable_fst)).mul
      ((Complex.measurable_ofReal.comp hq.measurable).mul
        (measurable_positionKernel_joint Ω hfinite))).mul
          (Complex.measurable_ofReal.comp
            ((contDiff_physicalRealSymbol hg).continuous.measurable.comp measurable_snd))

theorem supportedDampedOperator_hilbertSchmidtSq_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t C D : ℝ} {N M : ℕ} {f g : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfc : PhysicalPolynomialControl ε t N C f)
    (hgc : PhysicalPolynomialControl ε t M D g)
    (e : Point d) (he : ‖e‖ = 1) :
    hilbertSchmidtSq (supportedDampedOperator Ω hτ hf hg hsf hsg) ≤
      ENNReal.ofReal ((C * D) ^ 2) *
        frozenDampedPositionKernelSq Ω ε (2 * (N + M)) t τ e := by
  rw [supportedDampedOperator, dampedPositionSandwich_hilbertSchmidtSq_eq Ω hfinite hτ]
  have hpoint (ξ η : Point d) :
      ENNReal.ofReal
        (‖(supportedPolynomialBoundedSymbol hf hsf).symbol ξ *
          ((dampedDisplacement τ (momentumLength (ξ - η) ^ 2) : ℂ) *
            positionKernel Ω ξ η) *
              (supportedPolynomialBoundedSymbol hg hsg).symbol η‖ ^ 2) ≤
        ENNReal.ofReal ((C * D) ^ 2) * ENNReal.ofReal
          (frozenPolynomialOverlap ε (2 * (N + M)) t e (η - ξ) ξ *
            dampedDisplacement τ (momentumLength (η - ξ) ^ 2) ^ 2 *
              ‖positionKernel Ω ξ η‖ ^ 2) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg (C * D))]
    apply ENNReal.ofReal_le_ofReal
    have hneg : momentumLength (ξ - η) = momentumLength (η - ξ) := by
      rw [show ξ - η = -(η - ξ) by abel, momentumLength_neg]
    simp only [norm_mul, mul_pow]
    change ‖(physicalRealSymbol f ξ : ℂ)‖ ^ 2 *
      (‖(dampedDisplacement τ (momentumLength (ξ - η) ^ 2) : ℂ)‖ ^ 2 *
        ‖positionKernel Ω ξ η‖ ^ 2) * ‖(physicalRealSymbol g η : ℂ)‖ ^ 2 ≤ _
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, hneg]
    convert (mul_le_mul_of_nonneg_right
      (hsf.endpoint_product_sq_le hsg hC hD hfc hgc e he ξ η)
      (mul_nonneg (sq_nonneg (dampedDisplacement τ (momentumLength (η - ξ) ^ 2)))
        (sq_nonneg ‖positionKernel Ω ξ η‖))) using 1 <;> ring
  have hm := lintegral_mono (μ := volume) fun ξ => lintegral_mono (μ := volume) (hpoint ξ)
  refine hm.trans_eq ?_
  unfold frozenDampedPositionKernelSq
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem supportedDampedOperator_heat_le (Ω : Opens (Point d))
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
    hilbertSchmidtSq (supportedDampedOperator Ω hτ hf hg hsf hsg) ≤
      ENNReal.ofReal ((C * D) ^ 2 * frozenOverlapMassBound ε (2 * (N + M)) T *
        displacementGaussianHeatConstant (fullWeightExponent ε / 32) 2 *
          domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
            normalizedHeatLoss Ω hfinite (1 / 4)) := by
  have h := (supportedDampedOperator_hilbertSchmidtSq_le Ω hfinite hτ hf hg hsf hsg
    hC hD hfc hgc e he).trans (mul_le_mul' (le_refl (ENNReal.ofReal ((C * D) ^ 2)))
      (frozenDampedPositionKernelSq_heat_le Ω hfinite hpos hd ε (2 * (N + M))
        ht htT hτ hp e he))
  rw [← ENNReal.ofReal_mul (sq_nonneg (C * D))] at h
  exact h.trans_eq (by congr 1; ring)

theorem supportedDampedOperator_isHilbertSchmidt (Ω : Opens (Point d))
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
    IsHilbertSchmidt (supportedDampedOperator Ω hτ hf hg hsf hsg) :=
  (supportedDampedOperator_heat_le Ω hfinite hpos hd hτ hf hg hsf hsg
    hC hD hfc hgc ht htT hp e he).trans_lt ENNReal.ofReal_lt_top

end HighDimensionalNeumannPolya
