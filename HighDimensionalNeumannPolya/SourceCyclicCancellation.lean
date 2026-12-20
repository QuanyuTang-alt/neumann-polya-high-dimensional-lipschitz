module

public import HighDimensionalNeumannPolya.SourceThreeWeightComplement

/-!
Exact scalar cancellation in complete cyclic source words. Every
operator is proved trace class before its trace is subtracted.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def SupportedComplexSourceFactor.mul {ε : ℝ≥0} {t : ℝ}
    (a b : SupportedComplexSourceFactor ε t d) : SupportedComplexSourceFactor ε t d where
  factor := {
    value := fun y => a.factor.value y * b.factor.value y
    degree := a.factor.degree + b.factor.degree
    bound := 2 * a.factor.bound * b.factor.bound
    bound_nonneg := by have ha := a.factor.bound_nonneg; have hb := b.factor.bound_nonneg; positivity
    smooth := a.factor.smooth.mul b.factor.smooth
    control := a.factor.control.mul (a.factor.smooth.differentiable (by norm_num))
      (b.factor.smooth.differentiable (by norm_num))
      a.factor.bound_nonneg b.factor.bound_nonneg b.factor.control }
  source := by
    intro y hy
    change a.factor.value y * b.factor.value y = 0
    rw [a.source y hy, zero_mul]

theorem SupportedComplexSourceFactor.mul_band_left {ε : ℝ≥0} {t : ℝ}
    (a b : SupportedComplexSourceFactor ε t d) {s : Finset (Fin d)}
    (ha : ComplexPhysicalBandSupported s a.factor.value) :
    ComplexPhysicalBandSupported s (a.mul b).factor.value := by
  intro y hy
  change a.factor.value y * b.factor.value y = 0
  rw [ha y hy, zero_mul]

theorem SupportedComplexSourceFactor.mul_operator {ε : ℝ≥0} {t : ℝ}
    (a b : SupportedComplexSourceFactor ε t d) :
    (a.mul b).symbol.operator volume = a.symbol.operator volume * b.symbol.operator volume := by
  rw [← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  rfl

theorem sourceProjectionWord_left {ε : ℝ≥0} {t : ℝ} (Ω : Opens (Point d))
    (as : List (SupportedComplexSourceFactor ε t d)) :
    positionProjection Ω * sourceProjectionWord Ω as = sourceProjectionWord Ω as :=
  projectionWord_left _ (positionProjection_idempotent Ω) _

theorem sourceProjectionWord_right {ε : ℝ≥0} {t : ℝ} (Ω : Opens (Point d))
    (as : List (SupportedComplexSourceFactor ε t d)) :
    sourceProjectionWord Ω as * positionProjection Ω = sourceProjectionWord Ω as :=
  projectionWord_right _ (positionProjection_idempotent Ω) _

theorem sourceProjectionWord_append_singleton {ε : ℝ≥0} {t : ℝ}
    (Ω : Opens (Point d)) (as : List (SupportedComplexSourceFactor ε t d))
    (v : SupportedComplexSourceFactor ε t d) :
    sourceProjectionWord Ω (as ++ [v]) =
      sourceProjectionWord Ω as * v.symbol.operator volume * positionProjection Ω := by
  unfold sourceProjectionWord
  rw [sourceProjectionLetters_append,
    projectionWord_append _ (positionProjection_idempotent Ω)]
  change sourceProjectionWord Ω as * (positionProjection Ω * v.symbol.operator volume *
    positionProjection Ω) = _
  rw [← mul_assoc, ← mul_assoc, sourceProjectionWord_right]
  rfl

theorem sourceScalarWord_append {ε : ℝ≥0} {t : ℝ}
    (as bs : List (SupportedComplexSourceFactor ε t d)) (ξ : Point d) :
    sourceScalarWord (as ++ bs) ξ = sourceScalarWord as ξ * sourceScalarWord bs ξ := by
  simp only [sourceScalarWord, List.map_append, complexSourceWordValue_append]

theorem sourceProjectionWord_isTraceClass {ε : ℝ≥0} {t : ℝ}
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (as : List (SupportedComplexSourceFactor ε t d)) (hne : as ≠ []) :
    IsTraceClass (sourceProjectionWord Ω as) := by
  cases as with
  | nil => exact False.elim (hne rfl)
  | cons a as =>
    have he : sourceProjectionWord Ω (a :: as) =
        (positionProjection Ω * a.symbol.operator volume * positionProjection Ω) *
          sourceProjectionWord Ω as := by
      simp only [mul_assoc, sourceProjectionWord_left]
      rfl
    rw [he]
    exact (sourceProjectionCorner_isTraceClass Ω hfinite a).comp_right _

theorem operatorTrace_sourceProjectionWord_left_multiplier {ε : ℝ≥0} {t : ℝ}
    (Ω : Opens (Point d)) (as : List (SupportedComplexSourceFactor ε t d))
    (hA : IsTraceClass (sourceProjectionWord Ω as))
    (v : SupportedComplexSourceFactor ε t d) :
    operatorTrace (v.symbol.operator volume * sourceProjectionWord Ω as) =
      operatorTrace (sourceProjectionWord Ω (v :: as)) := by
  have h := operatorTrace_cyclic (hA.comp_left (v.symbol.operator volume)) (positionProjection Ω)
  change operatorTrace (positionProjection Ω * (v.symbol.operator volume * sourceProjectionWord Ω as)) =
    operatorTrace (v.symbol.operator volume * sourceProjectionWord Ω as * positionProjection Ω) at h
  rw [mul_assoc, sourceProjectionWord_right] at h
  exact h.symm

theorem sourceProjectionHeatBudget_eq_relativeHeatMass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) :
    sourceProjectionHeatBudget Ω hfinite = relativeHeatMass Ω hfinite := by
  unfold sourceProjectionHeatBudget relativeHeatMass
  ring

theorem uniform_source_cyclic_word_difference (ε : ℝ≥0) {T C : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (N L : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ as bs : List (SupportedComplexSourceFactor ε t d),
            as.length ≤ L → bs.length ≤ L →
              sourceCyclicLayerDegree as ≤ N → sourceCyclicLayerDegree bs ≤ N →
                (∀ a ∈ as, a.factor.bound ≤ C) → (∀ a ∈ bs, a.factor.bound ≤ C) →
                  (∀ ξ, sourceScalarWord as ξ = sourceScalarWord bs ξ) →
                    ∀ j : ℕ, ∀ s : Finset (Fin d),
                      (∃ a ∈ as, ComplexPhysicalBandSupported s a.factor.value ∧ j ≤ s.card) →
                      (∃ a ∈ bs, ComplexPhysicalBandSupported s a.factor.value ∧ j ≤ s.card) →
                        let A := sourceProjectionWord Ω as - sourceProjectionWord Ω bs
                        IsTraceClass A ∧ ‖operatorTrace A‖ ≤
                          Q * Real.exp (-sourceLayerWordRate ε * (j : ℝ)) *
                            relativeHeatMass Ω hfinite := by
  obtain ⟨Q, hQ, D, h₀⟩ := uniform_source_original_cyclic_exponential ε hT hC N L
  refine ⟨2 * Q, by positivity, D, ?_⟩
  intro d hd Ω hfinite hpos t ht htT as bs hal hbl had hbd hab hbb hscalar j s haa hba
  have hA := h₀ d hd Ω hfinite hpos t ht htT as hal had hab j s haa
  have hB := h₀ d hd Ω hfinite hpos t ht htT bs hbl hbd hbb j s hba
  have hfree : (∫ ξ, sourceScalarWord as ξ) = ∫ ξ, sourceScalarWord bs ξ :=
    integral_congr_ae (Filter.Eventually.of_forall hscalar)
  have he : operatorTrace (sourceProjectionWord Ω as - sourceProjectionWord Ω bs) =
      sourceCyclicTraceError Ω as - sourceCyclicTraceError Ω bs := by
    rw [operatorTrace_sub_traceClass hA.1 hB.1]
    change _ = (operatorTrace (sourceProjectionWord Ω as) -
      (domainVolume (Ω : Set (Point d)) : ℂ) * ∫ ξ, sourceScalarWord as ξ) -
        (operatorTrace (sourceProjectionWord Ω bs) -
          (domainVolume (Ω : Set (Point d)) : ℂ) * ∫ ξ, sourceScalarWord bs ξ)
    rw [hfree]
    abel
  dsimp only
  refine ⟨hA.1.sub hB.1, ?_⟩
  rw [he]
  exact ((norm_sub_le _ _).trans (add_le_add hA.2 hB.2)).trans_eq (by
    rw [sourceProjectionHeatBudget_eq_relativeHeatMass]
    ring)

end HighDimensionalNeumannPolya
