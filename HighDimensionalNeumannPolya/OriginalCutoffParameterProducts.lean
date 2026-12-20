module

public import HighDimensionalNeumannPolya.CutoffSourceParameterBounds
public import HighDimensionalNeumannPolya.OriginalCutoffScalarTrace
public import HighDimensionalNeumannPolya.SourceThreeWeightFiniteProducts

/-!
The three literal cutoff products share one dimension threshold and
one angular exponential rate. Their constants precede every domain,
cutoff and continuation parameter. The source-model bounds are scalar
polynomial bounds, not operator estimates.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def cutoffOrdinaryCoefficient (L : ℝ) : ℝ :=
  7 * L + 2 * Real.sqrt L + 2 * (L ^ 3 + L ^ 2)

theorem cutoffOrdinaryCoefficient_nonneg {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ cutoffOrdinaryCoefficient L := by
  unfold cutoffOrdinaryCoefficient
  positivity

set_option maxHeartbeats 800000 in
theorem uniform_original_cutoff_parameter_products (ε : ℝ≥0) {a T : ℝ}
    (ha : 0 < a) (hT : 0 ≤ T) (N P : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ L : ℝ, ∀ hL : 0 ≤ L, ∀ f : Point d → ℝ,
          ∀ hf : SpatialCutoffAdmissible Ω L (normalizedHeatLoss Ω hfinite (1 / 4)) f,
            ∀ t : ℝ, ∀ ht : 0 < t, t ≤ T → ∀ M C D u : ℝ,
              ∀ _hM : 0 ≤ M, 0 ≤ C → 0 ≤ D → 0 < u →
                ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b, ∀ hv : ∀ y, |b y| ≤ 1,
                  ∀ _hdb : ∀ y, ‖fderiv ℝ b y‖ ≤ M,
                    ∀ J : ComplexSourceFactor ε t d, J.degree ≤ N → J.bound ≤ C →
                      ∀ q : BoundedSymbol (Point d),
                        (∀ ξ, J.value (physicalMomentum ξ) = q.symbol ξ) →
                          ∀ v : SupportedComplexSourceFactor ε t d,
                            v.factor.degree ≤ P →
                              v.factor.bound ≤ D * (1 + M) ^ 2 * u⁻¹ ^ 2 →
                                ∀ s : Finset (Fin d), PhysicalBandSupported s b →
                                  ∀ n : ℕ, n ≤ s.card →
                                    let w := originalCutoffAngularInverseSymbol b hb hv q
                                    let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
                                    let U := w.operator volume * originalCutoffDisplacementChange hf ε ha ht *
                                      w.operator volume
                                    let Y := w.operator volume * originalCutoffOrdinaryChange hf hL ε ha ht *
                                      w.operator volume
                                    let e := Real.exp (-sourceColumnWordRate ε * (n : ℝ))
                                    IsTraceClass U ∧ operatorTrace U = 0 ∧
                                      IsHilbertSchmidt (F * U * F) ∧
                                      hilbertSchmidtNorm (F * U * F) ≤
                                        Real.sqrt L * C ^ 2 * Q * (1 + M) ^ 2 * e *
                                          Real.sqrt (relativeHeatMass Ω hfinite) ∧
                                      IsTraceClass (F * Y * F) ∧
                                      traceNorm (F * Y * F) ≤
                                        cutoffOrdinaryCoefficient L *
                                          (1 + weightedCutoffSourceBudget ε ha 0 C) ^ 4 *
                                            Q * (1 + M) ^ 4 * e * relativeHeatMass Ω hfinite ∧
                                      IsTraceClass (positionProjection Ω * v.symbol.operator volume * U) ∧
                                      ‖operatorTrace (positionProjection Ω * v.symbol.operator volume * U)‖ ≤
                                        Real.sqrt L * C ^ 2 * D * Q * (1 + M) ^ 4 * u⁻¹ ^ 2 *
                                          e * relativeHeatMass Ω hfinite := by
  obtain ⟨QU, hQU, dU, hdU, hU⟩ := uniform_original_weighted_cutoff_displacement ε ha hT N
  obtain ⟨QY, hQY, dY, _hdY, hY⟩ := uniform_original_weighted_cutoff_ordinary ε ha hT N
  obtain ⟨QL, hQL, dL, _hdL, hlin⟩ := uniform_original_cutoff_scalar_trace ε ha hT N P
  let Q := QU + QY + QL
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hQUQ : QU ≤ Q := by dsimp only [Q]; linarith only [hQY, hQL]
  have hQYQ : QY ≤ Q := by dsimp only [Q]; linarith only [hQU, hQL]
  have hQLQ : QL ≤ Q := by dsimp only [Q]; linarith only [hQU, hQY]
  refine ⟨Q, hQ, max dU (max dY dL), hdU.trans (le_max_left _ _), ?_⟩
  intro d hd Ω hfinite hpos L hL f hf t ht htT M C D u hM hC hD hu b hb hv hdb
    J hN hJC q hq v hP hvD s hs n hns
  have hdU' : dU ≤ d := by omega
  have hdY' : dY ≤ d := by omega
  have hdL' : dL ≤ d := by omega
  have hB := relativeHeatMass_nonneg Ω hfinite hpos (hdU.trans hdU')
  have hcoef := cutoffOrdinaryCoefficient_nonneg hL
  have he := source_decay_mono (sourceColumnWordRate_pos ε).le
    (sourceColumnWordRate_le_sourcePositionWordRate ε) hns
  let w := originalCutoffAngularInverseSymbol b hb hv q
  let W := originalCutoffWeightedSymbol ε t b hb hv q
  have hW : W.operator volume =
      (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume * w.operator volume := by
    dsimp only [W, w, originalCutoffAngularInverseSymbol]
    rw [originalCutoffWeightedSymbol_operator, boundedSymbolMul_operator]
  have hu₀ := originalCutoffDisplacementChange_localized_kernel_and_trace hf hL hfinite ε ha ht w
  have hu₁ := hU d hdU' Ω hfinite hpos L hL f hf t ht htT M C hM hC b hb hv hdb
    J hN hJC q hq s hs
  have hy₁ := hY d hdY' Ω hfinite hpos L hL f hf t ht htT M C hM hC b hb hv hdb
    J hN hJC q hq s hs
  have hl₁ := hlin d hdL' Ω hfinite hpos L hL f hf t ht htT M C
    (D * (1 + M) ^ 2 * u⁻¹ ^ 2) hM hC (by positivity) b hb hv hdb
      J hN hJC q hq v hP hvD s hs
  have hcomm : w.operator volume *
      (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume =
      (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume * w.operator volume :=
    boundedSymbol_operator_mul_comm volume _ _
  have hUF : (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume *
      (w.operator volume * originalCutoffDisplacementChange hf ε ha ht * w.operator volume) *
        (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume =
      W.operator volume * originalCutoffDisplacementChange hf ε ha ht * W.operator volume := by
    rw [hW]
    simp only [mul_assoc, hcomm]
  have hYF : (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume *
      (w.operator volume * originalCutoffOrdinaryChange hf hL ε ha ht * w.operator volume) *
        (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume =
      W.operator volume * originalCutoffOrdinaryChange hf hL ε ha ht * W.operator volume := by
    rw [hW]
    simp only [mul_assoc, hcomm]
  dsimp only at hu₁ hy₁ hl₁ ⊢
  rw [hUF, hYF]
  refine ⟨hu₀.1, hu₀.2.1, hu₁.2.2.1, ?_, hy₁.1, ?_, hl₁.1, ?_⟩
  · apply hu₁.2.2.2.1.trans
    calc
      _ = Real.sqrt L * (1 + M) ^ 2 * C ^ 2 * QU *
          Real.exp (-sourcePositionWordRate ε * (s.card : ℝ)) *
            Real.sqrt (relativeHeatMass Ω hfinite) := by ring
      _ ≤ Real.sqrt L * (1 + M) ^ 2 * C ^ 2 * Q *
          Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
            Real.sqrt (relativeHeatMass Ω hfinite) := by
        gcongr
      _ = _ := by ring
  · have hb := weightedCutoffSourceBudget_fourth_power ε ha hM hC
    apply hy₁.2.trans
    calc
      _ ≤ cutoffOrdinaryCoefficient L *
          ((1 + weightedCutoffSourceBudget ε ha 0 C) ^ 4 * (1 + M) ^ 4) * Q *
            Real.exp (-sourceColumnWordRate ε * (n : ℝ)) * relativeHeatMass Ω hfinite := by
        change cutoffOrdinaryCoefficient L * _ * QY * _ * _ ≤ _
        gcongr
      _ = _ := by ring
  · apply hl₁.2.trans
    calc
      _ ≤ Real.sqrt L * (1 + M) ^ 2 * C ^ 2 * (D * (1 + M) ^ 2 * u⁻¹ ^ 2) * Q *
          Real.exp (-sourceColumnWordRate ε * (n : ℝ)) * relativeHeatMass Ω hfinite := by
        gcongr
      _ = _ := by ring

end HighDimensionalNeumannPolya
