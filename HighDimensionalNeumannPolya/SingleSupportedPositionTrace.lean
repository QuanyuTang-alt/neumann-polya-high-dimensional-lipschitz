module

public import HighDimensionalNeumannPolya.SupportedPositionTrace
public import HighDimensionalNeumannPolya.FreeLocalizedTrace

/-!
The single damped position factor paired with the actual position
projection. A frequency ball supplies a Hilbert--Schmidt factor and
disappears on the supported endpoint. The relative trace bound uses
one displacement factor, rather than a product of two errors.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem PhysicalSupported.endpoint_product_abs_le
    {ε : ℝ≥0} {t C D : ℝ} {N M : ℕ} {f g : Point d → ℝ}
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfc : PhysicalPolynomialControl ε t N C f)
    (hgc : PhysicalPolynomialControl ε t M D g)
    (e : Point d) (he : ‖e‖ = 1) (ξ η : Point d) :
    |physicalRealSymbol f ξ| * |physicalRealSymbol g η| ≤
      C * D * frozenPolynomialOverlap ε (N + M) t e (η - ξ) ξ := by
  have hsum : ξ + (η - ξ) = η := by abel
  by_cases hx : 0 ≤ frozenXSymbol ε ((d : ℝ) / 2) t ξ
  · by_cases hy : 0 ≤ frozenXSymbol ε ((d : ℝ) / 2) t η
    · have hmem : ξ ∈ frozenSupportIntersection ε t (η - ξ) := by
        change 0 ≤ frozenXSymbol ε ((d : ℝ) / 2) t ξ ∧
          0 ≤ frozenXSymbol ε ((d : ℝ) / 2) t (ξ + (η - ξ))
        exact ⟨hx, by rwa [hsum]⟩
      rw [frozenPolynomialOverlap, indicator_of_mem hmem, hsum]
      let B := endpointPolynomialBase ε e ξ + endpointPolynomialBase ε e η
      have hf : |physicalRealSymbol f ξ| ≤ C * B ^ N :=
        (hfc e he ξ hx).1.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (endpointPolynomialBase_nonneg ε e ξ)
            (le_add_of_nonneg_right (endpointPolynomialBase_nonneg ε e η)) N) hC)
      have hg : |physicalRealSymbol g η| ≤ D * B ^ M :=
        (hgc e he η hy).1.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (endpointPolynomialBase_nonneg ε e η)
            (le_add_of_nonneg_left (endpointPolynomialBase_nonneg ε e ξ)) M) hD)
      exact (mul_le_mul hf hg (abs_nonneg _)
        (mul_nonneg hC (pow_nonneg (add_nonneg (endpointPolynomialBase_nonneg ε e ξ)
          (endpointPolynomialBase_nonneg ε e η)) N))).trans_eq (by
            rw [pow_add]; ring)
    · have hz : physicalRealSymbol g η = 0 := by
        apply hsg
        rw [physicalXSymbol_physicalMomentum]
        exact lt_of_not_ge hy
      rw [hz, abs_zero, mul_zero]
      exact mul_nonneg (mul_nonneg hC hD)
        (frozenPolynomialOverlap_nonneg ε _ t e (η - ξ) ξ)
  · have hz : physicalRealSymbol f ξ = 0 := by
      apply hsf
      rw [physicalXSymbol_physicalMomentum]
      exact lt_of_not_ge hx
    rw [hz, abs_zero, zero_mul]
    exact mul_nonneg (mul_nonneg hC hD)
      (frozenPolynomialOverlap_nonneg ε _ t e (η - ξ) ξ)

theorem supportedPolynomialBoundedSymbol_supported
    {ε : ℝ≥0} {t : ℝ} {f : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hs : PhysicalSupported ε t f) :
    ∀ ξ, (frozenFrequencyRadius ε ((d : ℝ) / 2) t : ℝ) < ‖ξ‖ →
      (supportedPolynomialBoundedSymbol hf hs).symbol ξ = 0 := by
  intro ξ hξ
  have hx := frozenXSymbol_neg_outside ε ((d : ℝ) / 2) t ξ hξ
  change (f (physicalMomentum ξ) : ℂ) = 0
  rw [hs _ (by rwa [physicalXSymbol_physicalMomentum]), Complex.ofReal_zero]

theorem singleSupportedDamped_pairing_norm_le (Ω : Opens (Point d))
    {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t C D : ℝ} {N M : ℕ} {f g : Point d → ℝ}
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfc : PhysicalPolynomialControl ε t N C f)
    (hgc : PhysicalPolynomialControl ε t M D g)
    (e : Point d) (he : ‖e‖ = 1) (ξ η : Point d) :
    ‖⟪positionKernel Ω ξ η, supportedDampedKernel Ω τ f g ξ η⟫_ℂ‖ ≤
      C * D * (frozenPolynomialOverlap ε (N + M) t e (η - ξ) ξ *
        momentumLength (η - ξ) ^ 2 * ‖positionKernel Ω ξ η‖ ^ 2) := by
  have hneg : momentumLength (ξ - η) = momentumLength (η - ξ) := by
    rw [show ξ - η = -(η - ξ) by abel, momentumLength_neg]
  have hq : 0 ≤ dampedDisplacement τ (momentumLength (η - ξ) ^ 2) :=
    dampedDisplacement_nonneg hτ (sq_nonneg _)
  have hqle := dampedDisplacement_le hτ (momentumLength (η - ξ) ^ 2)
  have hp := hsf.endpoint_product_abs_le hsg hC hD hfc hgc e he ξ η
  calc
    _ ≤ ‖positionKernel Ω ξ η‖ * ‖supportedDampedKernel Ω τ f g ξ η‖ :=
      norm_inner_le_norm _ _
    _ = (|physicalRealSymbol f ξ| * |physicalRealSymbol g η|) *
        dampedDisplacement τ (momentumLength (η - ξ) ^ 2) *
          ‖positionKernel Ω ξ η‖ ^ 2 := by
      simp only [supportedDampedKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        hneg, abs_of_nonneg hq]
      ring
    _ ≤ (C * D * frozenPolynomialOverlap ε (N + M) t e (η - ξ) ξ) *
        momentumLength (η - ξ) ^ 2 * ‖positionKernel Ω ξ η‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hp hqle hq
          (mul_nonneg (mul_nonneg hC hD)
            (frozenPolynomialOverlap_nonneg ε _ t e (η - ξ) ξ))) (sq_nonneg _)
    _ = _ := by ring

theorem singleSupportedDamped_pairing_lintegral_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t C D : ℝ} {N M : ℕ} {f g : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfc : PhysicalPolynomialControl ε t N C f)
    (hgc : PhysicalPolynomialControl ε t M D g)
    (e : Point d) (he : ‖e‖ = 1) :
    (∫⁻ z : Point d × Point d, ENNReal.ofReal
      ‖⟪positionKernel Ω z.1 z.2, supportedDampedKernel Ω τ f g z.1 z.2⟫_ℂ‖
        ∂volume.prod volume) ≤
      ENNReal.ofReal (C * D) * frozenPositionKernelSq Ω ε (N + M) 1 t e := by
  have hm : Measurable (fun z : Point d × Point d => ENNReal.ofReal
      ‖⟪positionKernel Ω z.1 z.2, supportedDampedKernel Ω τ f g z.1 z.2⟫_ℂ‖) :=
    ENNReal.measurable_ofReal.comp (((measurable_positionKernel_joint Ω hfinite).inner
      (measurable_supportedDampedKernel Ω hfinite τ hf hg)).norm)
  rw [lintegral_prod _ hm.aemeasurable]
  have hm := lintegral_mono (μ := volume) fun ξ => lintegral_mono (μ := volume) fun η =>
    (ENNReal.ofReal_le_ofReal
      (singleSupportedDamped_pairing_norm_le Ω hτ hsf hsg hC hD hfc hgc e he ξ η)).trans_eq
        (ENNReal.ofReal_mul (mul_nonneg hC hD))
  refine hm.trans_eq ?_
  unfold frozenPositionKernelSq
  simp only [show 2 * 1 = (2 : ℕ) by decide]
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem singleSupportedDamped_projection_trace (Ω : Opens (Point d))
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
    let S := supportedDampedOperator Ω hτ hf hg hsf hsg
    let K := C * D * frozenOverlapMassBound ε (N + M) T *
      displacementGaussianHeatConstant (fullWeightExponent ε / 32) 1
    IsTraceClass (positionProjection Ω * S) ∧
      operatorTrace (positionProjection Ω * S) =
        ∫ z : Point d × Point d,
          ⟪positionKernel Ω z.1 z.2, supportedDampedKernel Ω τ f g z.1 z.2⟫_ℂ
            ∂volume.prod volume ∧
      ‖operatorTrace (positionProjection Ω * S)‖ ≤ K * relativeHeatMass Ω hfinite := by
  dsimp only
  let R := frozenFrequencyRadius ε ((d : ℝ) / 2) t
  let m : BoundedSymbol (Point d) := frequencyBallSymbol R
  let S := supportedDampedOperator Ω hτ hf hg hsf hsg
  have hA := positionLocalizedMultiplier_isHilbertSchmidt Ω hfinite m
    (frequencyBallSymbol_norm_sq_integrable R)
  have hS := supportedDampedOperator_isHilbertSchmidt Ω hfinite hpos hd hτ hf hg hsf hsg
    hC hD hfc hgc ht htT hp e he
  have hK : Measurable (fun z : Point d × Point d =>
      m.symbol z.1 * positionKernel Ω z.1 z.2) :=
    (m.measurable.comp measurable_fst).mul (measurable_positionKernel_joint Ω hfinite)
  have htrace := operatorTrace_adjoint_mul_eq_integral_kernel hA hS
    (localizedMultiplierRow Ω hfinite m) (supportedDampedRow Ω hfinite hτ hf hg hsf hsg)
    _ _ (localizedMultiplier_rows Ω hfinite m)
    (supportedDampedOperator_rows Ω hfinite hτ hf hg hsf hsg)
    (localizedMultiplierRow_kernel Ω hfinite m)
    (supportedDampedRow_conj_kernel Ω hfinite hτ hf hg hsf hsg) hK
    (measurable_supportedDampedKernel Ω hfinite τ hf hg)
  have hpair := kernel_pairing_integrable hA hS
    (localizedMultiplierRow Ω hfinite m) (supportedDampedRow Ω hfinite hτ hf hg hsf hsg)
    _ _ (localizedMultiplier_rows Ω hfinite m)
    (supportedDampedOperator_rows Ω hfinite hτ hf hg hsf hsg)
    (localizedMultiplierRow_kernel Ω hfinite m)
    (supportedDampedRow_conj_kernel Ω hfinite hτ hf hg hsf hsg) hK
    (measurable_supportedDampedKernel Ω hfinite τ hf hg)
  have hmf (ξ : Point d) :
      (starRingEnd ℂ) (m.symbol ξ) * (physicalRealSymbol f ξ : ℂ) =
        (physicalRealSymbol f ξ : ℂ) :=
    frequencyBallSymbol_mul_supported R (supportedPolynomialBoundedSymbol hf hsf)
      (supportedPolynomialBoundedSymbol_supported hf hsf) ξ
  have hinner (ξ η : Point d) :
      ⟪m.symbol ξ * positionKernel Ω ξ η, supportedDampedKernel Ω τ f g ξ η⟫_ℂ =
        ⟪positionKernel Ω ξ η, supportedDampedKernel Ω τ f g ξ η⟫_ℂ := by
    simp only [RCLike.inner_apply, map_mul, supportedDampedKernel]
    calc
      _ = ((starRingEnd ℂ) (m.symbol ξ) * (physicalRealSymbol f ξ : ℂ)) *
        ((starRingEnd ℂ) (positionKernel Ω ξ η) *
          ((dampedDisplacement τ (momentumLength (ξ - η) ^ 2) : ℂ) *
            positionKernel Ω ξ η) * (physicalRealSymbol g η : ℂ)) := by ring
      _ = _ := by rw [hmf]; ring
  have hmS : m.operator volume * S = S := by
    dsimp only [S, supportedDampedOperator]
    change m.operator volume * ((supportedPolynomialBoundedSymbol hf hsf).operator volume *
      (dampedPositionOperator Ω τ hτ * (supportedPolynomialBoundedSymbol hg hsg).operator volume)) = _
    rw [← mul_assoc, frequencyBallMultiplier_mul_supported R _
      (supportedPolynomialBoundedSymbol_supported hf hsf)]
    rfl
  have hprod : (m.operator volume * positionProjection Ω).adjoint * S =
      positionProjection Ω * S :=
    localized_adjoint_product (frequencyBallSymbol_selfAdjoint R)
      (positionProjection_selfAdjoint Ω) hmS
  change IsTraceClass (positionProjection Ω * S) ∧ _ ∧ _
  rw [hprod] at htrace
  simp_rw [hinner] at htrace hpair
  have hscalar : operatorTrace (positionProjection Ω * S) =
      ∫ z : Point d × Point d,
        ⟪positionKernel Ω z.1 z.2, supportedDampedKernel Ω τ f g z.1 z.2⟫_ℂ
          ∂volume.prod volume :=
    htrace.2.trans (integral_prod _ hpair).symm
  refine ⟨htrace.1, hscalar, ?_⟩
  rw [hscalar]
  have hlin := (singleSupportedDamped_pairing_lintegral_le Ω hfinite hτ hf hg
    hsf hsg hC hD hfc hgc e he).trans
      (mul_le_mul' (le_refl (ENNReal.ofReal (C * D)))
        (frozenPositionKernelSq_heat_le Ω hfinite hpos hd ε (N + M)
          (by norm_num) ht htT hp e he))
  rw [← ENNReal.ofReal_mul (mul_nonneg hC hD)] at hlin
  apply (norm_integral_le_lintegral_norm _).trans
  apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin).trans_eq
  rw [ENNReal.toReal_ofReal (by
    exact mul_nonneg (mul_nonneg hC hD)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (frozenOverlapMassBound_nonneg ε _ T)
          (displacementGaussianHeatConstant_pos _ 1).le)
            (domainVolume_pos hpos hfinite).le)
              (weyl_pos d (by norm_num) (by positivity : (0 : ℝ) < d / 2)).le)
                (normalizedHeatLoss_nonneg Ω hfinite (1 / 4))))]
  unfold relativeHeatMass
  ring

end HighDimensionalNeumannPolya
