module

public import HighDimensionalNeumannPolya.MarkedPositionProfiles

/-!
Single actual Q, S and Q-S factors paired with the position projection.
The product trace is the literal kernel integral. Its bound uses one
displacement coefficient and retains the linear replacement amplitude.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem frequencyBall_mul_supportedProfileOperator (Ω : Opens (Point d))
    {τ : ℝ≥0} (hτ : 0 < τ) {ε : ℝ≥0} {t : ℝ} {f g : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g)
    (k : PositionKernelKind) :
    (frequencyBallSymbol (frozenFrequencyRadius ε ((d : ℝ) / 2) t)).operator volume *
      supportedProfileOperator Ω hτ hf hg hsf hsg k =
        supportedProfileOperator Ω hτ hf hg hsf hsg k := by
  let R := frozenFrequencyRadius ε ((d : ℝ) / 2) t
  have hQ : (frequencyBallSymbol R).operator volume *
      supportedSquarePositionOperator Ω hf hg hsf hsg =
        supportedSquarePositionOperator Ω hf hg hsf hsg := by
    change (frequencyBallSymbol R).operator volume *
      ((supportedPolynomialBoundedSymbol hf hsf).operator volume *
        (shellDoubleCommutator Ω (supportedMomentumShellTime ε t) *
          (supportedPolynomialBoundedSymbol hg hsg).operator volume)) = _
    rw [← mul_assoc, frequencyBallMultiplier_mul_supported R _
      (supportedPolynomialBoundedSymbol_supported hf hsf)]
    rfl
  have hS : (frequencyBallSymbol R).operator volume *
      supportedDampedOperator Ω hτ hf hg hsf hsg =
        supportedDampedOperator Ω hτ hf hg hsf hsg := by
    change (frequencyBallSymbol R).operator volume *
      ((supportedPolynomialBoundedSymbol hf hsf).operator volume *
        (dampedPositionOperator Ω τ hτ * (supportedPolynomialBoundedSymbol hg hsg).operator volume)) = _
    rw [← mul_assoc, frequencyBallMultiplier_mul_supported R _
      (supportedPolynomialBoundedSymbol_supported hf hsf)]
    rfl
  cases k
  · exact hQ
  · exact hS
  · change (frequencyBallSymbol R).operator volume *
      (supportedSquarePositionOperator Ω hf hg hsf hsg -
        supportedDampedOperator Ω hτ hf hg hsf hsg) = _
    rw [mul_sub, hQ, hS]
    rfl

theorem supportedProfile_projection_trace_kernel (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    {τ : ℝ≥0} (hτ : 0 < τ) {ε : ℝ≥0} {t : ℝ} {f g : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g)
    (k : PositionKernelKind)
    (hA : IsHilbertSchmidt (supportedProfileOperator Ω hτ hf hg hsf hsg k)) :
    IsTraceClass (positionProjection Ω * supportedProfileOperator Ω hτ hf hg hsf hsg k) ∧
      operatorTrace (positionProjection Ω * supportedProfileOperator Ω hτ hf hg hsf hsg k) =
        ∫ z : Point d × Point d,
          ⟪positionKernel Ω z.1 z.2, supportedProfileKernel Ω τ f g k z.1 z.2⟫_ℂ
            ∂volume.prod volume := by
  let R := frozenFrequencyRadius ε ((d : ℝ) / 2) t
  let m : BoundedSymbol (Point d) := frequencyBallSymbol R
  let A := supportedProfileOperator Ω hτ hf hg hsf hsg k
  have hB := positionLocalizedMultiplier_isHilbertSchmidt Ω hfinite m
    (frequencyBallSymbol_norm_sq_integrable R)
  have hK : Measurable (fun z : Point d × Point d =>
      m.symbol z.1 * positionKernel Ω z.1 z.2) :=
    (m.measurable.comp measurable_fst).mul (measurable_positionKernel_joint Ω hfinite)
  have htrace := operatorTrace_adjoint_mul_eq_integral_kernel hB hA
    (localizedMultiplierRow Ω hfinite m) (supportedProfileRow Ω hfinite hτ hf hg hsf hsg k)
    _ _ (localizedMultiplier_rows Ω hfinite m)
    (supportedProfileOperator_rows Ω hfinite hτ hf hg hsf hsg k)
    (localizedMultiplierRow_kernel Ω hfinite m)
    (supportedProfileRow_conj_kernel Ω hfinite hτ hf hg hsf hsg k) hK
    (measurable_supportedProfileKernel Ω hfinite τ hf hg k)
  have hpair := kernel_pairing_integrable hB hA
    (localizedMultiplierRow Ω hfinite m) (supportedProfileRow Ω hfinite hτ hf hg hsf hsg k)
    _ _ (localizedMultiplier_rows Ω hfinite m)
    (supportedProfileOperator_rows Ω hfinite hτ hf hg hsf hsg k)
    (localizedMultiplierRow_kernel Ω hfinite m)
    (supportedProfileRow_conj_kernel Ω hfinite hτ hf hg hsf hsg k) hK
    (measurable_supportedProfileKernel Ω hfinite τ hf hg k)
  have hmf (ξ : Point d) :
      (starRingEnd ℂ) (m.symbol ξ) * (physicalRealSymbol f ξ : ℂ) =
        (physicalRealSymbol f ξ : ℂ) :=
    frequencyBallSymbol_mul_supported R (supportedPolynomialBoundedSymbol hf hsf)
      (supportedPolynomialBoundedSymbol_supported hf hsf) ξ
  have hinner (ξ η : Point d) :
      ⟪m.symbol ξ * positionKernel Ω ξ η, supportedProfileKernel Ω τ f g k ξ η⟫_ℂ =
        ⟪positionKernel Ω ξ η, supportedProfileKernel Ω τ f g k ξ η⟫_ℂ := by
    simp only [RCLike.inner_apply, map_mul, supportedProfileKernel]
    calc
      _ = ((starRingEnd ℂ) (m.symbol ξ) * (physicalRealSymbol f ξ : ℂ)) *
        ((starRingEnd ℂ) (positionKernel Ω ξ η) *
          ((k.coefficient τ (ξ - η) : ℂ) *
            positionKernel Ω ξ η) * (physicalRealSymbol g η : ℂ)) := by ring
      _ = _ := by rw [hmf]; ring
  have hprod : (m.operator volume * positionProjection Ω).adjoint * A =
      positionProjection Ω * A :=
    localized_adjoint_product (frequencyBallSymbol_selfAdjoint R)
      (positionProjection_selfAdjoint Ω) (frequencyBall_mul_supportedProfileOperator Ω hτ hf hg hsf hsg k)
  rw [hprod] at htrace
  simp_rw [hinner] at htrace hpair
  exact ⟨htrace.1, htrace.2.trans (integral_prod _ hpair).symm⟩

theorem supportedProfile_pairing_lintegral_marked_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t C D : ℝ} {N M : ℕ} {f g : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfc : PhysicalPolynomialControl ε t N C f)
    (hgc : PhysicalPolynomialControl ε t M D g)
    (s : Set (Point d)) (hmark : ∀ ξ, ξ ∉ s → physicalRealSymbol f ξ = 0)
    (e : Point d) (he : ‖e‖ = 1) (k : PositionKernelKind) :
    (∫⁻ z : Point d × Point d, ENNReal.ofReal
      ‖⟪positionKernel Ω z.1 z.2, supportedProfileKernel Ω τ f g k z.1 z.2⟫_ℂ‖
        ∂volume.prod volume) ≤ ENNReal.ofReal (C * D * k.amplitude τ) *
      displacementWeightedPositionKernelSq Ω
        (fun v => markedPolynomialOverlap s ε (N + M) t e v) k.degree := by
  have hm : Measurable (fun z : Point d × Point d => ENNReal.ofReal
      ‖⟪positionKernel Ω z.1 z.2, supportedProfileKernel Ω τ f g k z.1 z.2⟫_ℂ‖) :=
    ENNReal.measurable_ofReal.comp (((measurable_positionKernel_joint Ω hfinite).inner
      (measurable_supportedProfileKernel Ω hfinite τ hf hg k)).norm)
  rw [lintegral_prod _ hm.aemeasurable]
  have hpoint (ξ η : Point d) := (ENNReal.ofReal_le_ofReal
    (supportedProfile_pairing_norm_marked_le Ω hτ hsf hsg hC hD hfc hgc s hmark e he k ξ η)).trans_eq
      (ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hC hD) (k.amplitude_nonneg τ)))
  have h := lintegral_mono (μ := volume) fun ξ => lintegral_mono (μ := volume) (hpoint ξ)
  refine h.trans_eq ?_
  unfold displacementWeightedPositionKernelSq
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem supportedProfile_projection_trace_le_of_pairing (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t L : ℝ} {f g : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g)
    (k : PositionKernelKind)
    (hA : IsHilbertSchmidt (supportedProfileOperator Ω hτ hf hg hsf hsg k))
    (hL : 0 ≤ L)
    (hlin : (∫⁻ z : Point d × Point d, ENNReal.ofReal
      ‖⟪positionKernel Ω z.1 z.2, supportedProfileKernel Ω τ f g k z.1 z.2⟫_ℂ‖
        ∂volume.prod volume) ≤ ENNReal.ofReal L) :
    ‖operatorTrace (positionProjection Ω * supportedProfileOperator Ω hτ hf hg hsf hsg k)‖ ≤ L := by
  rw [(supportedProfile_projection_trace_kernel Ω hfinite hτ hf hg hsf hsg k hA).2]
  apply (norm_integral_le_lintegral_norm _).trans
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin).trans_eq (ENNReal.toReal_ofReal hL)

theorem supportedProfile_projection_trace_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t T C D : ℝ} {N M : ℕ} {f g : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfc : PhysicalPolynomialControl ε t N C f)
    (hgc : PhysicalPolynomialControl ε t M D g) (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1) (k : PositionKernelKind) :
    IsTraceClass (positionProjection Ω * supportedProfileOperator Ω hτ hf hg hsf hsg k) ∧
      ‖operatorTrace (positionProjection Ω * supportedProfileOperator Ω hτ hf hg hsf hsg k)‖ ≤
        (C * D * k.amplitude τ * frozenOverlapMassBound ε (N + M) T *
          displacementGaussianHeatConstant (fullWeightExponent ε / 32) k.degree) *
            relativeHeatMass Ω hfinite := by
  have hA := supportedProfileOperator_isHilbertSchmidt Ω hfinite hpos hd hτ hf hg hsf hsg
    hC hD hfc hgc ht htT hp e he k
  refine ⟨(supportedProfile_projection_trace_kernel Ω hfinite hτ hf hg hsf hsg k hA).1, ?_⟩
  have hlin := supportedProfile_pairing_lintegral_marked_le Ω hfinite hτ hf hg hsf hsg
    hC hD hfc hgc univ (by intro ξ hξ; exact (hξ (mem_univ ξ)).elim) e he k
  have heq : displacementWeightedPositionKernelSq Ω
      (fun v => markedPolynomialOverlap univ ε (N + M) t e v) k.degree =
        frozenPositionKernelSq Ω ε (N + M) k.degree t e := by
    simp only [displacementWeightedPositionKernelSq, markedPolynomialOverlap,
      indicator_univ, frozenPositionKernelSq]
  rw [heq] at hlin
  have hlin := hlin.trans (mul_le_mul' (le_refl (ENNReal.ofReal (C * D * k.amplitude τ)))
    (frozenPositionKernelSq_heat_le Ω hfinite hpos hd ε (N + M)
      k.degree_pos ht htT hp e he))
  rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hC hD) (k.amplitude_nonneg τ))] at hlin
  have hnon : 0 ≤ (C * D * k.amplitude τ * frozenOverlapMassBound ε (N + M) T *
      displacementGaussianHeatConstant (fullWeightExponent ε / 32) k.degree) *
        relativeHeatMass Ω hfinite := by
    unfold relativeHeatMass
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC hD)
      (k.amplitude_nonneg τ)) (frozenOverlapMassBound_nonneg ε _ T))
      (displacementGaussianHeatConstant_pos _ _).le)
      (mul_nonneg (mul_nonneg (domainVolume_pos hpos hfinite).le
        (weyl_pos d (by norm_num) (by positivity : (0 : ℝ) < d / 2)).le)
          (normalizedHeatLoss_nonneg Ω hfinite (1 / 4)))
  apply supportedProfile_projection_trace_le_of_pairing Ω hfinite hτ hf hg hsf hsg k hA hnon
  exact hlin.trans_eq (by congr 1; unfold relativeHeatMass; ring)

end HighDimensionalNeumannPolya
