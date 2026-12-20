module

public import HighDimensionalNeumannPolya.WeightedSinglePositionProfileTrace
public import HighDimensionalNeumannPolya.MarkedPositionProfileTrace

/-!
The two-kernel trace with an arbitrary bounded exterior multiplier
and an actual supported high mark in the left profile. The exterior
factor requires no derivatives and the marked overlap gain is retained.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem supportedProfile_weighted_projection_trace_marked_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (m : BoundedSymbol (Point d))
    {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t C D K : ℝ} {N M : ℕ} {f g : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfc : PhysicalPolynomialControl ε t N C f)
    (hgc : PhysicalPolynomialControl ε t M D g)
    (s : Set (Point d)) (hmark : ∀ ξ, ξ ∉ s → physicalRealSymbol f ξ = 0)
    (e : Point d) (he : ‖e‖ = 1) (k : PositionKernelKind)
    (hA : IsHilbertSchmidt (supportedProfileOperator Ω hτ hf hg hsf hsg k))
    (hK : 0 ≤ K)
    (hkernel : displacementWeightedPositionKernelSq Ω
      (fun v => markedPolynomialOverlap s ε (N + M) t e v) k.degree ≤
        ENNReal.ofReal (K * relativeHeatMass Ω hfinite)) :
    ‖operatorTrace (positionProjection Ω * m.operator volume *
      supportedProfileOperator Ω hτ hf hg hsf hsg k)‖ ≤
        (m.bound : ℝ) * C * D * k.amplitude τ * K * relativeHeatMass Ω hfinite := by
  have hlin := (supportedProfile_pairing_lintegral_marked_le Ω hfinite hτ hf hg hsf hsg
    hC hD hfc hgc s hmark e he k).trans (mul_le_mul'
      (le_refl (ENNReal.ofReal (C * D * k.amplitude τ))) hkernel)
  rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hC hD) (k.amplitude_nonneg τ))] at hlin
  have h := supportedProfile_weighted_projection_trace_le_of_pairing Ω hfinite m hτ hf hg hsf hsg k hA
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC hD) (k.amplitude_nonneg τ)) hK)
      (relativeHeatMass_nonneg_all_dimensions Ω hfinite))
    (hlin.trans_eq (by congr 1; ring))
  exact h.trans_eq (by ring)

theorem supportedProfile_weighted_projection_trace_highX_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (m : BoundedSymbol (Point d)) {τ : ℝ≥0} (hτ : 0 < τ)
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
    IsTraceClass (positionProjection Ω * m.operator volume *
      supportedProfileOperator Ω hτ hf hg hsf hsg k) ∧
      ‖operatorTrace (positionProjection Ω * m.operator volume *
        supportedProfileOperator Ω hτ hf hg hsf hsg k)‖ ≤
          Real.exp (-fullWeightExponent ε * H / 4) *
            ((m.bound : ℝ) * C * D * k.amplitude τ * markedOverlapMassBound ε (N + M) T *
              displacementGaussianHeatConstant (fullWeightExponent ε / 64) k.degree) *
                relativeHeatMass Ω hfinite := by
  have hmark : ∀ ξ : Point d, ξ ∉ {ξ | H ≤ frozenXSymbol ε ((d : ℝ) / 2) t ξ} →
      physicalRealSymbol f ξ = 0 := by
    intro ξ hξ
    apply hl
    rw [physicalXSymbol_physicalMomentum]
    exact lt_of_not_ge hξ
  have hkernel := highXPositionKernelSq_heat_le Ω hfinite hpos hd ε (N + M)
    k.degree_pos ht htT hp e he H
  have hK : 0 ≤ Real.exp (-fullWeightExponent ε * H / 4) * markedOverlapMassBound ε (N + M) T *
      displacementGaussianHeatConstant (fullWeightExponent ε / 64) k.degree :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (markedOverlapMassBound_nonneg ε _ T))
      (displacementGaussianHeatConstant_pos _ _).le
  have hA := supportedProfileOperator_isHilbertSchmidt Ω hfinite hpos hd hτ hf hg hsf hsg
    hC hD hfc hgc ht htT hp e he k
  have h := supportedProfile_weighted_projection_trace_marked_le Ω hfinite m hτ hf hg hsf hsg
    hC hD hfc hgc _ hmark e he k hA hK (hkernel.trans_eq (by
      congr 1; unfold relativeHeatMass; ring))
  exact ⟨(supportedProfile_weighted_projection_trace_kernel Ω hfinite m hτ hf hg hsf hsg k hA).1,
    h.trans_eq (by ring)⟩

theorem supportedProfile_weighted_projection_trace_highG_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (m : BoundedSymbol (Point d)) {τ : ℝ≥0} (hτ : 0 < τ)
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
    IsTraceClass (positionProjection Ω * m.operator volume *
      supportedProfileOperator Ω hτ hf hg hsf hsg k) ∧
      ‖operatorTrace (positionProjection Ω * m.operator volume *
        supportedProfileOperator Ω hτ hf hg hsf hsg k)‖ ≤
          Real.exp (-fullWeightExponent ε * H ^ 2 / 4) *
            ((m.bound : ℝ) * C * D * k.amplitude τ * markedOverlapMassBound ε (N + M) T *
              displacementGaussianHeatConstant (fullWeightExponent ε / 64) k.degree) *
                relativeHeatMass Ω hfinite := by
  have hmark : ∀ ξ : Point d, ξ ∉ {ξ | H ≤ regularization ε ξ} →
      physicalRealSymbol f ξ = 0 := by
    intro ξ hξ
    apply hl
    rw [physicalRegularization_physicalMomentum]
    exact lt_of_not_ge hξ
  have hkernel := highGPositionKernelSq_heat_le Ω hfinite hpos hd ε (N + M)
    k.degree_pos ht htT hH hp e he
  have hK : 0 ≤ Real.exp (-fullWeightExponent ε * H ^ 2 / 4) * markedOverlapMassBound ε (N + M) T *
      displacementGaussianHeatConstant (fullWeightExponent ε / 64) k.degree :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (markedOverlapMassBound_nonneg ε _ T))
      (displacementGaussianHeatConstant_pos _ _).le
  have hA := supportedProfileOperator_isHilbertSchmidt Ω hfinite hpos hd hτ hf hg hsf hsg
    hC hD hfc hgc ht htT hp e he k
  have h := supportedProfile_weighted_projection_trace_marked_le Ω hfinite m hτ hf hg hsf hsg
    hC hD hfc hgc _ hmark e he k hA hK (hkernel.trans_eq (by
      congr 1; unfold relativeHeatMass; ring))
  exact ⟨(supportedProfile_weighted_projection_trace_kernel Ω hfinite m hτ hf hg hsf hsg k hA).1,
    h.trans_eq (by ring)⟩

end HighDimensionalNeumannPolya
