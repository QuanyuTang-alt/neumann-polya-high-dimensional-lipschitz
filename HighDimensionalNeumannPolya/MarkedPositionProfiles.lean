module

public import HighDimensionalNeumannPolya.MarkedKernelHeat
public import HighDimensionalNeumannPolya.SupportedPositionProfiles
public import HighDimensionalNeumannPolya.PhysicalTailSupport

/-!
Actual square, damped and replacement operators with a marked endpoint.
The Hilbert--Schmidt square retains the endpoint exponential, the relative
heat mass and the square of the replacement amplitude simultaneously.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem PhysicalSupported.endpoint_product_sq_marked_le
    {ε : ℝ≥0} {t C D : ℝ} {N M : ℕ} {f g : Point d → ℝ}
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfc : PhysicalPolynomialControl ε t N C f)
    (hgc : PhysicalPolynomialControl ε t M D g)
    (s : Set (Point d)) (hmark : ∀ ξ, ξ ∉ s → physicalRealSymbol f ξ = 0)
    (e : Point d) (he : ‖e‖ = 1) (ξ η : Point d) :
    physicalRealSymbol f ξ ^ 2 * physicalRealSymbol g η ^ 2 ≤
      (C * D) ^ 2 * markedPolynomialOverlap s ε (2 * (N + M)) t e (η - ξ) ξ := by
  by_cases hξ : ξ ∈ s
  · rw [markedPolynomialOverlap, indicator_of_mem hξ]
    exact hsf.endpoint_product_sq_le hsg hC hD hfc hgc e he ξ η
  · rw [hmark ξ hξ, zero_pow (by decide : 2 ≠ 0), zero_mul,
      markedPolynomialOverlap, indicator_of_notMem hξ, mul_zero]

theorem PhysicalSupported.endpoint_product_abs_marked_le
    {ε : ℝ≥0} {t C D : ℝ} {N M : ℕ} {f g : Point d → ℝ}
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfc : PhysicalPolynomialControl ε t N C f)
    (hgc : PhysicalPolynomialControl ε t M D g)
    (s : Set (Point d)) (hmark : ∀ ξ, ξ ∉ s → physicalRealSymbol f ξ = 0)
    (e : Point d) (he : ‖e‖ = 1) (ξ η : Point d) :
    |physicalRealSymbol f ξ| * |physicalRealSymbol g η| ≤
      C * D * markedPolynomialOverlap s ε (N + M) t e (η - ξ) ξ := by
  by_cases hξ : ξ ∈ s
  · rw [markedPolynomialOverlap, indicator_of_mem hξ]
    exact hsf.endpoint_product_abs_le hsg hC hD hfc hgc e he ξ η
  · rw [hmark ξ hξ, abs_zero, zero_mul,
      markedPolynomialOverlap, indicator_of_notMem hξ, mul_zero]

theorem supportedProfileKernel_sq_marked_le (Ω : Opens (Point d))
    {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t C D : ℝ} {N M : ℕ} {f g : Point d → ℝ}
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfc : PhysicalPolynomialControl ε t N C f)
    (hgc : PhysicalPolynomialControl ε t M D g)
    (s : Set (Point d)) (hmark : ∀ ξ, ξ ∉ s → physicalRealSymbol f ξ = 0)
    (e : Point d) (he : ‖e‖ = 1) (k : PositionKernelKind) (ξ η : Point d) :
    ‖supportedProfileKernel Ω τ f g k ξ η‖ ^ 2 ≤
      ((C * D) ^ 2 * k.amplitude τ ^ 2) *
        (markedPolynomialOverlap s ε (2 * (N + M)) t e (η - ξ) ξ *
          momentumLength (η - ξ) ^ (2 * (2 * k.degree)) * ‖positionKernel Ω ξ η‖ ^ 2) := by
  have hneg : ξ - η = -(η - ξ) := by abel
  have hq := pow_le_pow_left₀ (k.coefficient_nonneg hτ (η - ξ))
    (k.coefficient_le hτ (η - ξ)) 2
  rw [mul_pow, ← pow_mul,
    show (2 * k.degree) * 2 = 2 * (2 * k.degree) by omega] at hq
  have hp := hsf.endpoint_product_sq_marked_le hsg hC hD hfc hgc s hmark e he ξ η
  have h := mul_le_mul hp hq (sq_nonneg _)
    (mul_nonneg (sq_nonneg (C * D)) (markedPolynomialOverlap_nonneg s ε _ t e (η - ξ) ξ))
  have h := mul_le_mul_of_nonneg_right h (sq_nonneg ‖positionKernel Ω ξ η‖)
  simp only [supportedProfileKernel, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, hneg, k.coefficient_neg] at ⊢
  convert h using 1 <;> ring

theorem supportedProfile_pairing_norm_marked_le (Ω : Opens (Point d))
    {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t C D : ℝ} {N M : ℕ} {f g : Point d → ℝ}
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfc : PhysicalPolynomialControl ε t N C f)
    (hgc : PhysicalPolynomialControl ε t M D g)
    (s : Set (Point d)) (hmark : ∀ ξ, ξ ∉ s → physicalRealSymbol f ξ = 0)
    (e : Point d) (he : ‖e‖ = 1) (k : PositionKernelKind) (ξ η : Point d) :
    ‖⟪positionKernel Ω ξ η, supportedProfileKernel Ω τ f g k ξ η⟫_ℂ‖ ≤
      (C * D * k.amplitude τ) *
        (markedPolynomialOverlap s ε (N + M) t e (η - ξ) ξ *
          momentumLength (η - ξ) ^ (2 * k.degree) * ‖positionKernel Ω ξ η‖ ^ 2) := by
  have hneg : ξ - η = -(η - ξ) := by abel
  have hp := hsf.endpoint_product_abs_marked_le hsg hC hD hfc hgc s hmark e he ξ η
  have h := mul_le_mul hp (k.coefficient_le hτ (η - ξ))
    (k.coefficient_nonneg hτ (η - ξ))
    (mul_nonneg (mul_nonneg hC hD) (markedPolynomialOverlap_nonneg s ε _ t e (η - ξ) ξ))
  calc
    _ ≤ ‖positionKernel Ω ξ η‖ * ‖supportedProfileKernel Ω τ f g k ξ η‖ :=
      norm_inner_le_norm _ _
    _ = (|physicalRealSymbol f ξ| * |physicalRealSymbol g η|) *
        k.coefficient τ (η - ξ) * ‖positionKernel Ω ξ η‖ ^ 2 := by
      simp only [supportedProfileKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        hneg, k.coefficient_neg, abs_of_nonneg (k.coefficient_nonneg hτ (η - ξ))]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_eq (by ring)

theorem supportedProfileOperator_marked_hilbertSchmidtSq_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t C D : ℝ} {N M : ℕ} {f g : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfc : PhysicalPolynomialControl ε t N C f)
    (hgc : PhysicalPolynomialControl ε t M D g)
    (s : Set (Point d)) (hmark : ∀ ξ, ξ ∉ s → physicalRealSymbol f ξ = 0)
    (e : Point d) (he : ‖e‖ = 1) (k : PositionKernelKind) :
    hilbertSchmidtSq (supportedProfileOperator Ω hτ hf hg hsf hsg k) ≤
      ENNReal.ofReal ((C * D) ^ 2 * k.amplitude τ ^ 2) *
        displacementWeightedPositionKernelSq Ω
          (fun v => markedPolynomialOverlap s ε (2 * (N + M)) t e v) (2 * k.degree) := by
  rw [hilbertSchmidtSq_of_rows_kernel _
    (supportedProfileRow Ω hfinite hτ hf hg hsf hsg k) _
    (supportedProfileOperator_rows Ω hfinite hτ hf hg hsf hsg k)
    (supportedProfileRow_conj_kernel Ω hfinite hτ hf hg hsf hsg k)]
  have hpoint (ξ η : Point d) := (ENNReal.ofReal_le_ofReal
    (supportedProfileKernel_sq_marked_le Ω hτ hsf hsg hC hD hfc hgc s hmark e he k ξ η)).trans_eq
      (ENNReal.ofReal_mul (mul_nonneg (sq_nonneg (C * D)) (sq_nonneg (k.amplitude τ))))
  have h := lintegral_mono (μ := volume) fun ξ => lintegral_mono (μ := volume) (hpoint ξ)
  refine h.trans_eq ?_
  unfold displacementWeightedPositionKernelSq
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem supportedProfileOperator_highX_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t T C D H : ℝ} {N M : ℕ} {f g : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g)
    (hl : PhysicalLowerSupported (physicalXSymbol ε ((d : ℝ) / 2) t) H f)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfc : PhysicalPolynomialControl ε t N C f)
    (hgc : PhysicalPolynomialControl ε t M D g) (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1) (k : PositionKernelKind) :
    hilbertSchmidtSq (supportedProfileOperator Ω hτ hf hg hsf hsg k) ≤ ENNReal.ofReal
      (Real.exp (-fullWeightExponent ε * H / 4) *
        ((C * D) ^ 2 * k.amplitude τ ^ 2 * markedOverlapMassBound ε (2 * (N + M)) T *
          displacementGaussianHeatConstant (fullWeightExponent ε / 64) (2 * k.degree)) *
            domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
              normalizedHeatLoss Ω hfinite (1 / 4)) := by
  have hmark : ∀ ξ : Point d, ξ ∉ {ξ | H ≤ frozenXSymbol ε ((d : ℝ) / 2) t ξ} →
      physicalRealSymbol f ξ = 0 := by
    intro ξ hξ
    apply hl
    rw [physicalXSymbol_physicalMomentum]
    exact lt_of_not_ge hξ
  have h := (supportedProfileOperator_marked_hilbertSchmidtSq_le Ω hfinite hτ hf hg
    hsf hsg hC hD hfc hgc _ hmark e he k).trans (mul_le_mul'
      (le_refl (ENNReal.ofReal ((C * D) ^ 2 * k.amplitude τ ^ 2)))
      (highXPositionKernelSq_heat_le Ω hfinite hpos hd ε (2 * (N + M))
        (by have h := k.degree_pos; omega) ht htT hp e he H))
  rw [← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg (C * D)) (sq_nonneg (k.amplitude τ)))] at h
  exact h.trans_eq (by congr 1; ring)

theorem supportedProfileOperator_highG_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t T C D H : ℝ} {N M : ℕ} {f g : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g)
    (hl : PhysicalLowerSupported (physicalRegularization ε) H f) (hH : 0 ≤ H)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfc : PhysicalPolynomialControl ε t N C f)
    (hgc : PhysicalPolynomialControl ε t M D g) (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1) (k : PositionKernelKind) :
    hilbertSchmidtSq (supportedProfileOperator Ω hτ hf hg hsf hsg k) ≤ ENNReal.ofReal
      (Real.exp (-fullWeightExponent ε * H ^ 2 / 4) *
        ((C * D) ^ 2 * k.amplitude τ ^ 2 * markedOverlapMassBound ε (2 * (N + M)) T *
          displacementGaussianHeatConstant (fullWeightExponent ε / 64) (2 * k.degree)) *
            domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
              normalizedHeatLoss Ω hfinite (1 / 4)) := by
  have hmark : ∀ ξ : Point d, ξ ∉ {ξ | H ≤ regularization ε ξ} →
      physicalRealSymbol f ξ = 0 := by
    intro ξ hξ
    apply hl
    rw [physicalRegularization_physicalMomentum]
    exact lt_of_not_ge hξ
  have h := (supportedProfileOperator_marked_hilbertSchmidtSq_le Ω hfinite hτ hf hg
    hsf hsg hC hD hfc hgc _ hmark e he k).trans (mul_le_mul'
      (le_refl (ENNReal.ofReal ((C * D) ^ 2 * k.amplitude τ ^ 2)))
      (highGPositionKernelSq_heat_le Ω hfinite hpos hd ε (2 * (N + M))
        (by have h := k.degree_pos; omega) ht htT hH hp e he))
  rw [← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg (C * D)) (sq_nonneg (k.amplitude τ)))] at h
  exact h.trans_eq (by congr 1; ring)

end HighDimensionalNeumannPolya
