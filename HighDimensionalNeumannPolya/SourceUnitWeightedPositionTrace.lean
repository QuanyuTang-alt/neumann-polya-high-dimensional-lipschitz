module

public import HighDimensionalNeumannPolya.SourceThreeWeightOrdinaryLinear

/-!
The complete cyclic position term with two unit weights. The entire
complementary word is retained in each of its four expanded terms.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem source_unit_position_word_algebra
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P S V : H →L[ℂ] H) (hPP : P * P = P) :
    S * P * (1 + V) * P * (1 + V) * P =
      (S * P + S * (P * V * P)) +
        (S * (P * V * P) + S * (P * V * P * V * P)) := by
  have hSPP : S * P * P = S * P := by rw [mul_assoc, hPP]
  have hSVPP : S * P * V * P * P = S * P * V * P := by rw [mul_assoc, hPP]
  simp only [mul_add, add_mul, mul_one, ← mul_assoc, hSPP, hSVPP]

theorem source_unit_position_cyclic_trace
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P S V : H →L[ℂ] H) (hS : IsTraceClass S) :
    IsTraceClass ((1 + V) * P * S * P * (1 + V) * P) ∧
      operatorTrace ((1 + V) * P * S * P * (1 + V) * P) =
        operatorTrace (S * P * (1 + V) * P * (1 + V) * P) := by
  have hA := ((hS.comp_right P).comp_right (1 + V)).comp_right P
  have hc := operatorTrace_cyclic hA ((1 + V) * P)
  simpa only [← ContinuousLinearMap.mul_def, mul_assoc] using
    (show IsTraceClass (((1 + V) * P) * (S * P * (1 + V) * P)) ∧
      operatorTrace (((1 + V) * P) * (S * P * (1 + V) * P)) =
        operatorTrace ((S * P * (1 + V) * P) * ((1 + V) * P)) from
      ⟨hA.comp_left _, hc⟩)

theorem uniform_complex_source_unit_weighted_position_trace (ε : ℝ≥0) {T C : ℝ}
    (hT : 0 ≤ T) (hC : 1 ≤ C) (N : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ a b v : SupportedComplexSourceFactor ε t d,
            a.factor.degree ≤ N → b.factor.degree ≤ N → v.factor.degree ≤ N →
              a.factor.bound ≤ C → b.factor.bound ≤ C → v.factor.bound ≤ C →
                ∀ s : Finset (Fin d), ComplexPhysicalBandSupported s a.factor.value →
                  ∀ j : ℕ, j ≤ s.card → ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                    let S := complexSourcePositionOperator Ω hτ
                      a.factor.smooth b.factor.smooth a.source b.source .square
                    let P := positionProjection Ω
                    let H := 1 + v.symbol.operator volume
                    let A := H * P * S * P * H * P
                    IsTraceClass A ∧ ‖operatorTrace A‖ ≤
                      Q * Real.exp (-sourcePositionWordRate ε * (j : ℝ)) *
                        relativeHeatMass Ω hfinite := by
  obtain ⟨Q, hQ, D, hD, h₀⟩ :=
    uniform_complex_source_position_mixed_exponential ε hT hC (2 * (N + 1)) 5 .square
  refine ⟨4 * Q, by positivity, D, hD, ?_⟩
  intro d hd Ω hfinite hpos t ht htT a b v ha hb hv haC hbC hvC s hsa j hj τ hτ
  have hbound (ws : List (SourceWordPathFactor ε t d))
      (hw : ∀ c, SourceWordPathFactor.multiplier c ∈ ws → c = v) :
      ∀ c, SourceWordPathFactor.multiplier c ∈ ws → c.factor.bound ≤ C := by
    intro c hc
    rw [hw c hc]
    exact hvC
  have h₁ := h₀ d hd Ω hfinite hpos t ht htT a b (by omega) (by omega) haC hbC
    [.projection] (by simp) (by simp only [sourceWordLayerDegree]; omega)
    (hbound _ (by intro c hc; simp at hc)) (by simp) j s hj (Or.inl hsa) τ hτ
  have h₂ := h₀ d hd Ω hfinite hpos t ht htT a b (by omega) (by omega) haC hbC
    [.projection, .multiplier v, .projection] (by simp)
    (by simp only [sourceWordLayerDegree]; omega)
    (hbound _ (by intro c hc; simpa using hc)) (by simp) j s hj (Or.inl hsa) τ hτ
  have h₃ := h₀ d hd Ω hfinite hpos t ht htT a b (by omega) (by omega) haC hbC
    [.projection, .multiplier v, .projection, .multiplier v, .projection] (by simp)
    (by simp only [sourceWordLayerDegree]; omega)
    (hbound _ (by intro c hc; simpa using hc)) (by simp) j s hj (Or.inl hsa) τ hτ
  dsimp only at h₁ h₂ h₃ ⊢
  simp only [sourceOriginalWord, mul_one, PositionKernelKind.amplitude, one_mul, mul_assoc]
    at h₁ h₂ h₃
  have hS := (complexSourcePositionOperator_trace_zero Ω hfinite hτ
    a.factor.smooth b.factor.smooth a.source b.source .square).1
  have htrace := source_unit_position_cyclic_trace (positionProjection Ω)
    (complexSourcePositionOperator Ω hτ a.factor.smooth b.factor.smooth a.source b.source .square)
    (v.symbol.operator volume) hS
  refine ⟨htrace.1, ?_⟩
  rw [htrace.2, source_unit_position_word_algebra _ _ _ (positionProjection_idempotent Ω)]
  have h₂' : IsTraceClass
      (complexSourcePositionOperator Ω hτ a.factor.smooth b.factor.smooth a.source b.source .square *
        (positionProjection Ω * v.symbol.operator volume * positionProjection Ω)) := by
    simpa only [mul_assoc] using h₂.1
  have h₃' : IsTraceClass
      (complexSourcePositionOperator Ω hτ a.factor.smooth b.factor.smooth a.source b.source .square *
        (positionProjection Ω * v.symbol.operator volume * positionProjection Ω *
          v.symbol.operator volume * positionProjection Ω)) := by
    simpa only [mul_assoc] using h₃.1
  rw [operatorTrace_add (h₁.1.add h₂') (h₂'.add h₃'),
    operatorTrace_add h₁.1 h₂', operatorTrace_add h₂' h₃']
  simp only [mul_assoc]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))).trans
    ((add_le_add (add_le_add h₁.2 h₂.2) (add_le_add h₂.2 h₃.2)).trans_eq (by ring))

end HighDimensionalNeumannPolya
