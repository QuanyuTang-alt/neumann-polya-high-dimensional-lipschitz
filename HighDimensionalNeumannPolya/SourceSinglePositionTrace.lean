module

public import HighDimensionalNeumannPolya.SourceAbsoluteKernelHeat
public import HighDimensionalNeumannPolya.SourcePositionOperatorHeat

/-!
Single-position traces of the actual complex layer operators. A
frequency ball provides a genuine Hilbert--Schmidt factor and is then
removed using the actual source support. The absolute kernel estimate
gives relative heat-loss bounds with simultaneous layer and band gains.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem complexSourceBoundedSymbol_supported
    {ε : ℝ≥0} {t : ℝ} {f : Point d → ℂ}
    (hf : ContDiff ℝ 1 f) (hs : ComplexPhysicalSourceSupported ε t f)
    (ξ : Point d)
    (hξ : (frozenFrequencyRadius ε ((d : ℝ) / 2) (t + 1) : ℝ) < ‖ξ‖) :
    (complexSourceBoundedSymbol hf hs).symbol ξ = 0 :=
  complexSourceBoundedSymbol_frozenSupported hf hs ξ
    (frozenXSymbol_neg_outside ε ((d : ℝ) / 2) (t + 1) ξ hξ)

theorem complexSourcePositionOperator_localize (Ω : Opens (Point d))
    {τ : ℝ≥0} (hτ : 0 < τ) {ε : ℝ≥0} {t : ℝ} {f g : Point d → ℂ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : ComplexPhysicalSourceSupported ε t f)
    (hsg : ComplexPhysicalSourceSupported ε t g) (k : PositionKernelKind) :
    (frequencyBallSymbol (frozenFrequencyRadius ε ((d : ℝ) / 2) (t + 1))).operator volume *
      complexSourcePositionOperator Ω hτ hf hg hsf hsg k =
        complexSourcePositionOperator Ω hτ hf hg hsf hsg k := by
  cases k <;> simp only [complexSourcePositionOperator, mul_sub, ← mul_assoc,
    frequencyBallMultiplier_mul_supported _ _ (complexSourceBoundedSymbol_supported hf hsf)]

theorem complexSourcePosition_projection_trace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t : ℝ} {f g : Point d → ℂ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : ComplexPhysicalSourceSupported ε t f)
    (hsg : ComplexPhysicalSourceSupported ε t g) (k : PositionKernelKind)
    (hS : IsHilbertSchmidt (complexSourcePositionOperator Ω hτ hf hg hsf hsg k)) :
    IsTraceClass (positionProjection Ω * complexSourcePositionOperator Ω hτ hf hg hsf hsg k) ∧
      Integrable (fun z : Point d × Point d =>
        ⟪positionKernel Ω z.1 z.2, complexSourcePositionKernel Ω τ f g k z.1 z.2⟫_ℂ)
          (volume.prod volume) ∧
      operatorTrace (positionProjection Ω * complexSourcePositionOperator Ω hτ hf hg hsf hsg k) =
        ∫ z : Point d × Point d,
          ⟪positionKernel Ω z.1 z.2, complexSourcePositionKernel Ω τ f g k z.1 z.2⟫_ℂ
            ∂volume.prod volume := by
  let R := frozenFrequencyRadius ε ((d : ℝ) / 2) (t + 1)
  let m : BoundedSymbol (Point d) := frequencyBallSymbol R
  let S := complexSourcePositionOperator Ω hτ hf hg hsf hsg k
  have hA := positionLocalizedMultiplier_isHilbertSchmidt Ω hfinite m
    (frequencyBallSymbol_norm_sq_integrable R)
  have hm : Measurable (fun z : Point d × Point d =>
      m.symbol z.1 * positionKernel Ω z.1 z.2) :=
    (m.measurable.comp measurable_fst).mul (measurable_positionKernel_joint Ω hfinite)
  have hK := measurable_complexSourcePositionKernel Ω hfinite τ hf.continuous hg.continuous k
  have htrace := operatorTrace_adjoint_mul_eq_integral_kernel hA hS
    (localizedMultiplierRow Ω hfinite m)
    (complexSourcePositionRow Ω hfinite hτ hf hg hsf hsg k) _ _
    (localizedMultiplier_rows Ω hfinite m)
    (complexSourcePositionOperator_rows Ω hfinite hτ hf hg hsf hsg k)
    (localizedMultiplierRow_kernel Ω hfinite m)
    (complexSourcePositionRow_conj_kernel Ω hfinite hτ hf hg hsf hsg k) hm hK
  have hpair := kernel_pairing_integrable hA hS
    (localizedMultiplierRow Ω hfinite m)
    (complexSourcePositionRow Ω hfinite hτ hf hg hsf hsg k) _ _
    (localizedMultiplier_rows Ω hfinite m)
    (complexSourcePositionOperator_rows Ω hfinite hτ hf hg hsf hsg k)
    (localizedMultiplierRow_kernel Ω hfinite m)
    (complexSourcePositionRow_conj_kernel Ω hfinite hτ hf hg hsf hsg k) hm hK
  have hmf (ξ : Point d) :
      (starRingEnd ℂ) (m.symbol ξ) * f (physicalMomentum ξ) = f (physicalMomentum ξ) :=
    frequencyBallSymbol_mul_supported R (complexSourceBoundedSymbol hf hsf)
      (complexSourceBoundedSymbol_supported hf hsf) ξ
  have hinner (ξ η : Point d) :
      ⟪m.symbol ξ * positionKernel Ω ξ η, complexSourcePositionKernel Ω τ f g k ξ η⟫_ℂ =
        ⟪positionKernel Ω ξ η, complexSourcePositionKernel Ω τ f g k ξ η⟫_ℂ := by
    simp only [RCLike.inner_apply, map_mul, complexSourcePositionKernel]
    calc
      _ = ((starRingEnd ℂ) (m.symbol ξ) * f (physicalMomentum ξ)) *
        ((starRingEnd ℂ) (positionKernel Ω ξ η) *
          ((k.coefficient τ (ξ - η) : ℂ) * positionKernel Ω ξ η) *
            g (physicalMomentum η)) := by ring
      _ = _ := by rw [hmf]; ring
  have hmS : m.operator volume * S = S :=
    complexSourcePositionOperator_localize Ω hτ hf hg hsf hsg k
  have hprod : (m.operator volume * positionProjection Ω).adjoint * S =
      positionProjection Ω * S :=
    localized_adjoint_product (frequencyBallSymbol_selfAdjoint R)
      (positionProjection_selfAdjoint Ω) hmS
  rw [hprod] at htrace
  simp_rw [hinner] at htrace hpair
  exact ⟨htrace.1, hpair, htrace.2.trans (integral_prod _ hpair).symm⟩

theorem uniform_complex_source_layer_single_position_trace (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N M : ℕ) (k : PositionKernelKind) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ C D : ℝ, 0 ≤ C → 0 ≤ D → ∀ f g : Point d → ℂ,
            ∀ hsf : ComplexPhysicalSourceSupported ε t f,
              ∀ hsg : ComplexPhysicalSourceSupported ε t g,
                ∀ hf : ContDiff ℝ 1 f, ∀ hg : ContDiff ℝ 1 g,
                  ComplexSourcePolynomialControl ε t N C f →
                    ComplexSourcePolynomialControl ε t M D g →
                      ∀ s u : Finset (Fin d),
                        ComplexPhysicalBandSupported s f → ComplexPhysicalBandSupported u g →
                          ∀ n m : ℕ, ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                            let A := complexSourcePositionOperator Ω hτ
                              (contDiff_physicalComplexSourceLayerPiece t n hf)
                              (contDiff_physicalComplexSourceLayerPiece t m hg)
                              (hsf.layerPiece n) (hsg.layerPiece m) k
                            IsTraceClass (positionProjection Ω * A) ∧
                              ‖operatorTrace (positionProjection Ω * A)‖ ≤
                                k.amplitude τ * C * D * ((n : ℝ) + 3) ^ N *
                                  ((m : ℝ) + 3) ^ M * K *
                                    Real.exp (-fullWeightExponent ε * (max n m : ℕ) / 8 -
                                      (max s.card u.card : ℕ) / 128) * relativeHeatMass Ω hfinite := by
  obtain ⟨K₀, hK₀, D₀, hD₀, h₀⟩ := uniform_complex_source_layer_position_operators ε hT N M k
  obtain ⟨K₁, hK₁, D₁, hD₁, h₁⟩ := uniform_complex_source_layer_position_pairing ε hT N M k
  refine ⟨K₁, hK₁, max D₀ D₁, hD₀.trans (le_max_left _ _), ?_⟩
  intro d hd Ω hfinite hpos t ht htT C D hC hD f g hsf hsg hf hg hc hd' s u hs hu n m τ hτ
  dsimp only
  have hhs := (h₀ d ((le_max_left _ _).trans hd) Ω hfinite hpos t ht htT C D hC hD
    f g hsf hsg hf hg hc hd' s u hs hu n m τ hτ).1
  have htrace := complexSourcePosition_projection_trace Ω hfinite hτ
    (contDiff_physicalComplexSourceLayerPiece t n hf)
    (contDiff_physicalComplexSourceLayerPiece t m hg) (hsf.layerPiece n) (hsg.layerPiece m) k hhs
  have hpair := h₁ d ((le_max_right _ _).trans hd) Ω hfinite hpos t ht htT C D hC hD
    f g hsf hsg hf hg hc hd' s u hs hu n m τ hτ
  refine ⟨htrace.1, ?_⟩
  rw [htrace.2.2]
  apply (norm_integral_le_lintegral_norm _).trans
  apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top hpair).trans_eq
  rw [ENNReal.toReal_ofReal (mul_nonneg (by
    have h := k.amplitude_nonneg τ
    positivity) (relativeHeatMass_nonneg Ω hfinite hpos
      (hD₀.trans ((le_max_left _ _).trans hd))))]

end HighDimensionalNeumannPolya
