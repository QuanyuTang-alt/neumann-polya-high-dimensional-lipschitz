module

public import HighDimensionalNeumannPolya.SinglePositionProfileTrace
public import HighDimensionalNeumannPolya.BoundedSymbolProducts

/-!
A bounded frequency multiplier in the single-position trace. The
kernel identity requires no derivative of this exterior multiplier,
and retains the original relative heat estimate.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem supportedProfile_weighted_projection_trace_kernel (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (m : BoundedSymbol (Point d))
    {τ : ℝ≥0} (hτ : 0 < τ) {ε : ℝ≥0} {t : ℝ} {f g : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g)
    (k : PositionKernelKind)
    (hA : IsHilbertSchmidt (supportedProfileOperator Ω hτ hf hg hsf hsg k)) :
    IsTraceClass (positionProjection Ω * m.operator volume *
      supportedProfileOperator Ω hτ hf hg hsf hsg k) ∧
      operatorTrace (positionProjection Ω * m.operator volume *
        supportedProfileOperator Ω hτ hf hg hsf hsg k) =
          ∫ z : Point d × Point d, m.symbol z.1 *
            ⟪positionKernel Ω z.1 z.2, supportedProfileKernel Ω τ f g k z.1 z.2⟫_ℂ
              ∂volume.prod volume := by
  let R := frozenFrequencyRadius ε ((d : ℝ) / 2) t
  let n := boundedSymbolMul m.conjugate (frequencyBallSymbol R)
  let A := supportedProfileOperator Ω hτ hf hg hsf hsg k
  have hB := positionLocalizedMultiplier_isHilbertSchmidt Ω hfinite n
    (boundedSymbol_norm_sq_integrable_of_support n R (by
      intro ξ hξ
      simp only [n, boundedSymbolMul, frequencyBallSymbol, truncateSymbol,
        indicator_of_notMem hξ, mul_zero]))
  have hK : Measurable (fun z : Point d × Point d =>
      n.symbol z.1 * positionKernel Ω z.1 z.2) :=
    (n.measurable.comp measurable_fst).mul (measurable_positionKernel_joint Ω hfinite)
  have htrace := operatorTrace_adjoint_mul_eq_integral_kernel hB hA
    (localizedMultiplierRow Ω hfinite n) (supportedProfileRow Ω hfinite hτ hf hg hsf hsg k)
    _ _ (localizedMultiplier_rows Ω hfinite n)
    (supportedProfileOperator_rows Ω hfinite hτ hf hg hsf hsg k)
    (localizedMultiplierRow_kernel Ω hfinite n)
    (supportedProfileRow_conj_kernel Ω hfinite hτ hf hg hsf hsg k) hK
    (measurable_supportedProfileKernel Ω hfinite τ hf hg k)
  have hpair := kernel_pairing_integrable hB hA
    (localizedMultiplierRow Ω hfinite n) (supportedProfileRow Ω hfinite hτ hf hg hsf hsg k)
    _ _ (localizedMultiplier_rows Ω hfinite n)
    (supportedProfileOperator_rows Ω hfinite hτ hf hg hsf hsg k)
    (localizedMultiplierRow_kernel Ω hfinite n)
    (supportedProfileRow_conj_kernel Ω hfinite hτ hf hg hsf hsg k) hK
    (measurable_supportedProfileKernel Ω hfinite τ hf hg k)
  have hmf (ξ : Point d) :
      (starRingEnd ℂ) ((frequencyBallSymbol R).symbol ξ) *
        (physicalRealSymbol f ξ : ℂ) = (physicalRealSymbol f ξ : ℂ) :=
    frequencyBallSymbol_mul_supported R (supportedPolynomialBoundedSymbol hf hsf)
      (supportedPolynomialBoundedSymbol_supported hf hsf) ξ
  have hinner (ξ η : Point d) :
      ⟪n.symbol ξ * positionKernel Ω ξ η, supportedProfileKernel Ω τ f g k ξ η⟫_ℂ =
        m.symbol ξ * ⟪positionKernel Ω ξ η, supportedProfileKernel Ω τ f g k ξ η⟫_ℂ := by
    simp only [RCLike.inner_apply, n, boundedSymbolMul, BoundedSymbol.conjugate,
      map_mul, starRingEnd_self_apply, supportedProfileKernel]
    calc
      _ = m.symbol ξ *
        (((starRingEnd ℂ) ((frequencyBallSymbol R).symbol ξ) *
          (physicalRealSymbol f ξ : ℂ)) *
            ((starRingEnd ℂ) (positionKernel Ω ξ η) *
              ((k.coefficient τ (ξ - η) : ℂ) * positionKernel Ω ξ η) *
                (physicalRealSymbol g η : ℂ))) := by ring
      _ = _ := by rw [hmf]; ring
  have hconj : (m.conjugate.operator volume).adjoint = m.operator volume := by
    rw [BoundedSymbol.adjoint_operator]
    exact BoundedSymbol.operator_eq_of_symbol_eq _ volume _ (fun ξ => by
      simp only [BoundedSymbol.conjugate, starRingEnd_self_apply])
  have hprod : (n.operator volume * positionProjection Ω).adjoint * A =
      positionProjection Ω * m.operator volume * A := by
    rw [show n.operator volume = m.conjugate.operator volume *
      (frequencyBallSymbol R).operator volume from boundedSymbolMul_operator _ _ _]
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      (positionProjection_selfAdjoint Ω).adjoint_eq,
      (frequencyBallSymbol_selfAdjoint R).adjoint_eq, hconj]
    change positionProjection Ω *
      ((frequencyBallSymbol R).operator volume * m.operator volume) * A = _
    rw [boundedSymbol_operator_mul_comm, mul_assoc, mul_assoc,
      frequencyBall_mul_supportedProfileOperator Ω hτ hf hg hsf hsg k]
    rfl
  rw [hprod] at htrace
  simp_rw [hinner] at htrace hpair
  exact ⟨htrace.1, htrace.2.trans (integral_prod _ hpair).symm⟩

theorem supportedProfile_weighted_projection_trace_le_of_pairing (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (m : BoundedSymbol (Point d))
    {τ : ℝ≥0} (hτ : 0 < τ) {ε : ℝ≥0} {t L : ℝ} {f g : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g)
    (k : PositionKernelKind)
    (hA : IsHilbertSchmidt (supportedProfileOperator Ω hτ hf hg hsf hsg k))
    (hL : 0 ≤ L)
    (hlin : (∫⁻ z : Point d × Point d, ENNReal.ofReal
      ‖⟪positionKernel Ω z.1 z.2, supportedProfileKernel Ω τ f g k z.1 z.2⟫_ℂ‖
        ∂volume.prod volume) ≤ ENNReal.ofReal L) :
    ‖operatorTrace (positionProjection Ω * m.operator volume *
      supportedProfileOperator Ω hτ hf hg hsf hsg k)‖ ≤ (m.bound : ℝ) * L := by
  rw [(supportedProfile_weighted_projection_trace_kernel Ω hfinite m hτ hf hg hsf hsg k hA).2]
  apply (norm_integral_le_lintegral_norm _).trans
  have hpoint (z : Point d × Point d) :
      ENNReal.ofReal ‖m.symbol z.1 *
        ⟪positionKernel Ω z.1 z.2, supportedProfileKernel Ω τ f g k z.1 z.2⟫_ℂ‖ ≤
      ENNReal.ofReal (m.bound : ℝ) * ENNReal.ofReal
        ‖⟪positionKernel Ω z.1 z.2, supportedProfileKernel Ω τ f g k z.1 z.2⟫_ℂ‖ := by
    rw [norm_mul, ← ENNReal.ofReal_mul m.bound.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (m.norm_le _) (norm_nonneg _))
  have hn := (lintegral_mono (μ := volume.prod volume) hpoint).trans_eq
    (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
  have hn := hn.trans (mul_le_mul' le_rfl hlin)
  rw [← ENNReal.ofReal_mul m.bound.coe_nonneg] at hn
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hn).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg m.bound.coe_nonneg hL))

theorem supportedProfile_weighted_projection_trace_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (m : BoundedSymbol (Point d)) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t T C D : ℝ} {N M : ℕ} {f g : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfc : PhysicalPolynomialControl ε t N C f)
    (hgc : PhysicalPolynomialControl ε t M D g) (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1) (k : PositionKernelKind) :
    IsTraceClass (positionProjection Ω * m.operator volume *
      supportedProfileOperator Ω hτ hf hg hsf hsg k) ∧
      ‖operatorTrace (positionProjection Ω * m.operator volume *
        supportedProfileOperator Ω hτ hf hg hsf hsg k)‖ ≤
          ((m.bound : ℝ) * C * D * k.amplitude τ * frozenOverlapMassBound ε (N + M) T *
            displacementGaussianHeatConstant (fullWeightExponent ε / 32) k.degree) *
              relativeHeatMass Ω hfinite := by
  have hA := supportedProfileOperator_isHilbertSchmidt Ω hfinite hpos hd hτ hf hg hsf hsg
    hC hD hfc hgc ht htT hp e he k
  refine ⟨(supportedProfile_weighted_projection_trace_kernel Ω hfinite m hτ hf hg hsf hsg k hA).1,
    ?_⟩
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
        relativeHeatMass Ω hfinite :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC hD)
      (k.amplitude_nonneg τ)) (frozenOverlapMassBound_nonneg ε _ T))
      (displacementGaussianHeatConstant_pos _ _).le)
        (relativeHeatMass_nonneg Ω hfinite hpos hd)
  have h := supportedProfile_weighted_projection_trace_le_of_pairing Ω hfinite m hτ
    hf hg hsf hsg k hA hnon (hlin.trans_eq (by congr 1; unfold relativeHeatMass; ring))
  exact h.trans_eq (by ring)

end HighDimensionalNeumannPolya
