module

public import HighDimensionalNeumannPolya.SourceLayerProjectionWords
public import HighDimensionalNeumannPolya.CyclicProjectionWords

/-!
Cyclic projection words of the actual source factors. A selected
factor may occur anywhere in the original word. Its corner is proved
trace class before rotating the trace; the uniform finite-prefix
estimate then applies to the rotated word without individual
commutator premises.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def sourceProjectionLetters {ε : ℝ≥0} {t : ℝ}
    (as : List (SupportedComplexSourceFactor ε t d)) : List (ProjectionLetter (FreeL2 d)) :=
  as.map (fun a => symbolProjectionLetter a.symbol 0)

def sourceProjectionWord {ε : ℝ≥0} {t : ℝ} (Ω : Opens (Point d))
    (as : List (SupportedComplexSourceFactor ε t d)) : FreeL2 d →L[ℂ] FreeL2 d :=
  projectionWord (positionProjection Ω) (sourceProjectionLetters as)

theorem sourceProjectionLetters_append {ε : ℝ≥0} {t : ℝ}
    (as bs : List (SupportedComplexSourceFactor ε t d)) :
    sourceProjectionLetters (as ++ bs) = sourceProjectionLetters as ++
      sourceProjectionLetters bs := by
  exact List.map_append

theorem sourceProjectionWord_budgeted {ε : ℝ≥0} {t : ℝ} (Ω : Opens (Point d))
    (as : List (SourceProjectionFactor ε t d)) :
    sourceProjectionWord Ω (as.map SourceProjectionFactor.source) =
      projectionWord (positionProjection Ω) (as.map (fun u => u.budgeted.letter)) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    change positionProjection Ω * a.source.symbol.operator volume *
      sourceProjectionWord Ω (as.map SourceProjectionFactor.source) = _
    rw [ih]
    rfl

theorem sourceProjectionCorner_isTraceClass {ε : ℝ≥0} {t : ℝ}
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (a : SupportedComplexSourceFactor ε t d) :
    IsTraceClass (positionProjection Ω * a.symbol.operator volume * positionProjection Ω) := by
  have h := (sourcePrefixSymbol_position_trace Ω hfinite a [] 0).1
  rw [sourcePrefixSymbol_zero] at h
  exact h

theorem sourceProjectionWord_rotate {ε : ℝ≥0} {t : ℝ}
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (a : SupportedComplexSourceFactor ε t d)
    (before after : List (SupportedComplexSourceFactor ε t d)) :
    IsTraceClass (sourceProjectionWord Ω (before ++ a :: after)) ∧
      IsTraceClass (sourceProjectionWord Ω (a :: (after ++ before))) ∧
      operatorTrace (sourceProjectionWord Ω (before ++ a :: after)) =
        operatorTrace (sourceProjectionWord Ω (a :: (after ++ before))) := by
  let P := positionProjection Ω
  let A := a.symbol.operator volume
  let U := sourceProjectionLetters before
  let V := sourceProjectionLetters after
  have hP : P * P = P := positionProjection_idempotent Ω
  have he₁ : sourceProjectionWord Ω (before ++ a :: after) =
      P * (1 : FreeL2 d →L[ℂ] FreeL2 d) * projectionWord P U * A *
        projectionWord P V := by
    unfold sourceProjectionWord
    rw [sourceProjectionLetters_append, projectionWord_append _ hP]
    change projectionWord P U * (P * A * projectionWord P V) = _
    rw [mul_one, ← mul_assoc, ← mul_assoc, projectionWord_right P hP,
      projectionWord_left P hP]
  have he₂ : sourceProjectionWord Ω (a :: (after ++ before)) =
      P * A * projectionWord P V * (1 : FreeL2 d →L[ℂ] FreeL2 d) *
        projectionWord P U := by
    change P * A * projectionWord P (sourceProjectionLetters (after ++ before)) = _
    rw [sourceProjectionLetters_append, projectionWord_append _ hP, mul_one, mul_assoc]
    simp only [U, V, mul_assoc]
  rw [he₁, he₂]
  exact projectionWord_insert_trace_cyclic P A 1 hP
    (sourceProjectionCorner_isTraceClass Ω hfinite a) U V

theorem complexSourceWordValue_rotate {ε : ℝ≥0} {t : ℝ}
    (a : ComplexSourceFactor ε t d) (before after : List (ComplexSourceFactor ε t d))
    (y : Point d) :
    complexSourceWordValue (before ++ a :: after) y =
      complexSourceWordValue (a :: (after ++ before)) y := by
  simp only [complexSourceWordValue_append, complexSourceWordValue]
  ring

def SourceCyclicProjectionEstimate {ε : ℝ≥0} {t : ℝ}
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (a : SupportedComplexSourceFactor ε t d)
    (before after : List (SourceProjectionFactor ε t d)) (η : ℝ) : Prop :=
  let original := before.map SourceProjectionFactor.source ++
    a :: after.map SourceProjectionFactor.source
  let rotated := after ++ before
  let C := fun n => complexSourceWordBound
    (sourcePrefixFactors a (rotated.map SourceProjectionFactor.source) n)
  let letter := fun u : SourceProjectionFactor ε t d => u.budgeted.letter
  IsTraceClass (sourceProjectionWord Ω original) ∧
    ‖operatorTrace (sourceProjectionWord Ω original) -
      (domainVolume (Ω : Set (Point d)) : ℂ) *
        ∫ ξ, complexSourceWordValue (original.map SupportedComplexSourceFactor.factor)
          (physicalMomentum ξ)‖ ≤
      η * prefixTraceBudget (fun n _ => n + 1) C letter 0 rotated *
        sourceProjectionHeatBudget Ω hfinite

theorem SourcePrefixProjectionEstimate.cyclic {ε : ℝ≥0} {t η : ℝ}
    {Ω : Opens (Point d)} {hfinite : volume (Ω : Set (Point d)) < ∞}
    {a : SupportedComplexSourceFactor ε t d}
    {before after : List (SourceProjectionFactor ε t d)}
    (h : SourcePrefixProjectionEstimate Ω hfinite a (after ++ before) η) :
    SourceCyclicProjectionEstimate Ω hfinite a before after η := by
  obtain ⟨_, _, _, _, hclass, htrace⟩ := h
  have hrotate := sourceProjectionWord_rotate Ω hfinite a
    (before.map SourceProjectionFactor.source) (after.map SourceProjectionFactor.source)
  have he : sourceProjectionWord Ω
      (a :: ((after ++ before).map SourceProjectionFactor.source)) =
      positionProjection Ω * (sourcePrefixSymbol a
        ((after ++ before).map SourceProjectionFactor.source) 0).operator volume *
          projectionWord (positionProjection Ω)
            ((after ++ before).map (fun u => u.budgeted.letter)) := by
    rw [sourcePrefixSymbol_zero, ← sourceProjectionWord_budgeted]
    rfl
  have hscalar : ∀ ξ : Point d,
      complexSourceWordValue
        ((before.map SourceProjectionFactor.source ++
          a :: after.map SourceProjectionFactor.source).map
            SupportedComplexSourceFactor.factor) (physicalMomentum ξ) =
        complexSourceWordValue (sourcePrefixFactors a
          ((after ++ before).map SourceProjectionFactor.source) (after ++ before).length)
            (physicalMomentum ξ) := by
    intro ξ
    have ht : (((after ++ before).map SourceProjectionFactor.source).take
        (after ++ before).length) = (after ++ before).map SourceProjectionFactor.source := by
      simpa only [List.length_map] using
        (List.take_length (l := (after ++ before).map SourceProjectionFactor.source))
    unfold sourcePrefixFactors
    rw [ht]
    simp only [List.map_append,
      List.map_cons, List.map_map, Function.comp_def]
    exact complexSourceWordValue_rotate _ _ _ _
  change IsTraceClass (sourceProjectionWord Ω _) ∧ _
  refine ⟨hrotate.1, ?_⟩
  simp_rw [hscalar]
  rw [hrotate.2.2, ← List.map_append, he]
  exact htrace

theorem uniform_source_layer_cyclic_words (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N : ℕ) :
    ∃ K : ℝ≥0, ∃ Kmarked : ℝ≥0, ∃ d₀ : ℕ, ∃ h₀ : 2 ≤ d₀,
      ∀ d : ℕ, ∀ hd : d₀ ≤ d,
        ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
          0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
            ∀ a : SupportedComplexSourceFactor ε t d,
              ∀ before after : List (SupportedComplexSourceFactor ε t d × ℕ),
                let bs := sourceLayerProjectionFactors ε K (h₀.trans hd) before
                let cs := sourceLayerProjectionFactors ε K (h₀.trans hd) after
                a.factor.degree + complexSourceWordDegree
                  (((cs ++ bs).map SourceProjectionFactor.source).map
                    SupportedComplexSourceFactor.factor) ≤ N →
                  ∀ s : Finset (Fin d), ComplexPhysicalBandSupported s a.factor.value →
                    ∀ H : ℝ, ComplexPhysicalLowerSupported (physicalLayerCoordinate ε t) H
                      a.factor.value →
                        SourceCyclicProjectionEstimate Ω hfinite a bs cs
                          (Real.sqrt ((Kmarked : ℝ) *
                            Real.exp (-(fullWeightExponent ε) * H - (s.card : ℝ) / 32))) := by
  obtain ⟨K, Kmarked, D, h₂, hD⟩ := uniform_source_layer_projection_words ε hT N
  refine ⟨K, Kmarked, D, h₂, ?_⟩
  intro d hd Ω hfinite hpos t ht htT a before after
  dsimp only
  intro hN s hb H hl
  have h := hD d hd Ω hfinite hpos t ht htT a (after ++ before)
  rw [sourceLayerProjectionFactors_append] at h
  exact (h hN s hb H hl).cyclic

end HighDimensionalNeumannPolya
