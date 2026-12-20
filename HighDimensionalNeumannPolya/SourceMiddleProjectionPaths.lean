module

public import HighDimensionalNeumannPolya.SourceProjectionPaths

/-!
Selected-middle reduction for the actual source symbols. The constants
precede every domain, path and selected support. All commutator
hypotheses of the abstract open-path theorem are discharged by the
proved source estimates. The left path is listed from the selected
factor outwards; its actual operator product has the reversed order.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def sourcePathMergedFactor {ε : ℝ≥0} {t : ℝ}
    (a : SupportedComplexSourceFactor ε t d)
    (us : List (SourceProjectionPathFactor ε t d)) :
    SupportedComplexSourceFactor ε t d where
  factor :=
    { value := complexSourceWordValue (sourcePathPrefixFactors a us us.length)
      degree := complexSourceWordDegree (sourcePathPrefixFactors a us us.length)
      bound := complexSourceWordBound (sourcePathPrefixFactors a us us.length)
      bound_nonneg := complexSourceWordBound_nonneg _
      smooth := contDiff_complexSourceWordValue _
      control := complexSourcePolynomialControl_word _ }
  source := sourcePrefixFactors_source a _ _

theorem sourcePathMergedFactor_degree {ε : ℝ≥0} {t : ℝ}
    (a : SupportedComplexSourceFactor ε t d)
    (us : List (SourceProjectionPathFactor ε t d)) :
    (sourcePathMergedFactor a us).factor.degree =
      a.factor.degree +
        complexSourceWordDegree ((sourcePathSources us).map SupportedComplexSourceFactor.factor) := by
  simp only [sourcePathMergedFactor, sourcePathPrefixFactors_eq, List.take_length,
    complexSourceWordDegree]

theorem sourcePathMergedFactor_operator {ε : ℝ≥0} {t : ℝ}
    (a : SupportedComplexSourceFactor ε t d)
    (us : List (SourceProjectionPathFactor ε t d)) :
    (sourcePathMergedFactor a us).symbol.operator volume =
      (sourcePathPrefixSymbol a us us.length).operator volume := by
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  rfl

theorem sourcePathMergedFactor_band {ε : ℝ≥0} {t : ℝ}
    (a : SupportedComplexSourceFactor ε t d)
    (us : List (SourceProjectionPathFactor ε t d)) (s : Finset (Fin d))
    (hb : ComplexPhysicalBandSupported s a.factor.value) :
    ComplexPhysicalBandSupported s (sourcePathMergedFactor a us).factor.value :=
  sourcePrefixFactors_band a _ _ s hb

theorem sourcePathMergedFactor_lower {ε : ℝ≥0} {t H : ℝ}
    (a : SupportedComplexSourceFactor ε t d)
    (us : List (SourceProjectionPathFactor ε t d))
    (hl : ComplexPhysicalLowerSupported (physicalLayerCoordinate ε t) H a.factor.value) :
    ComplexPhysicalLowerSupported (physicalLayerCoordinate ε t) H
      (sourcePathMergedFactor a us).factor.value :=
  sourcePrefixFactors_lower a _ _ hl

def sourcePathContinuation {ε : ℝ≥0} {t : ℝ}
    (before after : List (SourceProjectionPathFactor ε t d)) :
    List (SourceProjectionPathFactor ε t d) :=
  if projectionPathHasProjection (sourcePathLetters before) then .projection :: after else after

theorem sourcePathContinuation_letters {ε : ℝ≥0} {t : ℝ}
    (before after : List (SourceProjectionPathFactor ε t d)) :
    sourcePathLetters (sourcePathContinuation before after) =
      selectedPathContinuation (sourcePathLetters before) (sourcePathLetters after) := by
  cases hp : projectionPathHasProjection (sourcePathLetters before) <;>
    simp only [sourcePathContinuation, selectedPathContinuation, hp, Bool.false_eq_true,
      ↓reduceIte]; rfl

theorem sourcePathContinuation_sources {ε : ℝ≥0} {t : ℝ}
    (before after : List (SourceProjectionPathFactor ε t d)) :
    sourcePathSources (sourcePathContinuation before after) = sourcePathSources after := by
  cases hp : projectionPathHasProjection (sourcePathLetters before) <;>
    simp only [sourcePathContinuation, hp, Bool.false_eq_true, ↓reduceIte,
      sourcePathSources, List.filterMap_cons, SourceProjectionPathFactor.source]

theorem sourcePathPrefixSymbol_right_merge {ε : ℝ≥0} {t : ℝ}
    (a : SupportedComplexSourceFactor ε t d)
    (us : List (SourceProjectionPathFactor ε t d)) (n : ℕ)
    (hn : n < (sourcePathLetters us).length) :
    (sourcePathPrefixSymbol a us (n + 1)).operator volume =
      match (sourcePathLetters us)[n] with
        | .letter u => (sourcePathPrefixSymbol a us n).operator volume * u.operator
        | .projection => (sourcePathPrefixSymbol a us n).operator volume := by
  have hn' : n < us.length := by simpa only [sourcePathLetters, List.length_map] using hn
  have h := sourcePathPrefixSymbol_succ a us n hn'
  simp only [sourcePathLetters, List.getElem_map]
  cases hu : us[n] <;>
    simpa only [hu, SourceProjectionPathFactor.letter, SourceProjectionFactor.budgeted,
      BudgetedSymbol.letter] using h

theorem sourcePathPrefixSymbol_left_merge {ε : ℝ≥0} {t : ℝ}
    (a : SupportedComplexSourceFactor ε t d)
    (us : List (SourceProjectionPathFactor ε t d)) (n : ℕ)
    (hn : n < (sourcePathLetters us).length) :
    (sourcePathPrefixSymbol a us (n + 1)).operator volume =
      match (sourcePathLetters us)[n] with
        | .letter u => u.operator * (sourcePathPrefixSymbol a us n).operator volume
        | .projection => (sourcePathPrefixSymbol a us n).operator volume := by
  have hn' : n < us.length := by simpa only [sourcePathLetters, List.length_map] using hn
  have h := sourcePathPrefixSymbol_succ a us n hn'
  simp only [sourcePathLetters, List.getElem_map]
  cases hu : us[n] with
  | multiplier u =>
    rw [hu] at h
    dsimp only at h
    rw [boundedSymbol_operator_mul_comm volume (sourcePathPrefixSymbol a us n)
      u.source.symbol] at h
    simpa only [SourceProjectionPathFactor.letter, SourceProjectionFactor.budgeted,
      BudgetedSymbol.letter] using h
  | projection => simpa only [hu, SourceProjectionPathFactor.letter] using h

def SourceMiddlePathEstimate {ε : ℝ≥0} {t : ℝ}
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (a : SupportedComplexSourceFactor ε t d)
    (before after : List (SourceProjectionPathFactor ε t d)) (η : ℝ) : Prop :=
  let P := positionProjection Ω
  let us := sourcePathLetters before
  let vs := sourcePathLetters after
  let R := sourcePathContinuation before after
  let merged := sourcePathMergedFactor a before
  let Cleft := fun n => complexSourceWordBound (sourcePathPrefixFactors a before n)
  let Cright := fun n => complexSourceWordBound (sourcePathPrefixFactors merged R n)
  let actual := projectionPathWord P us.reverse * a.symbol.operator volume *
    projectionPathWord P vs
  let free := projectionPathFreeProduct us.reverse * a.symbol.operator volume *
    projectionPathFreeProduct vs
  IsHilbertSchmidt
      (actual - free * projectionPathTerminal P (selectedPathContinuation us vs)) ∧
    hilbertSchmidtNorm
      (actual - free * projectionPathTerminal P (selectedPathContinuation us vs)) ≤
      η * selectedMiddlePathBudget Cleft Cright us vs *
        Real.sqrt (sourceProjectionHeatBudget Ω hfinite)

theorem SourceMiddlePathEstimate.rightProjection {ε : ℝ≥0} {t η : ℝ}
    {Ω : Opens (Point d)} {hfinite : volume (Ω : Set (Point d)) < ∞}
    {a : SupportedComplexSourceFactor ε t d}
    {before after : List (SourceProjectionPathFactor ε t d)}
    (h : SourceMiddlePathEstimate Ω hfinite a before after η)
    (hp : projectionPathHasProjection (sourcePathLetters before) = true ∨
      projectionPathHasProjection (sourcePathLetters after) = true) :
    let P := positionProjection Ω
    let us := sourcePathLetters before
    let vs := sourcePathLetters after
    let merged := sourcePathMergedFactor a before
    let R := sourcePathContinuation before after
    let Cleft := fun n => complexSourceWordBound (sourcePathPrefixFactors a before n)
    let Cright := fun n => complexSourceWordBound (sourcePathPrefixFactors merged R n)
    let actual := projectionPathWord P us.reverse * a.symbol.operator volume *
      projectionPathWord P vs
    let free := projectionPathFreeProduct us.reverse * a.symbol.operator volume *
      projectionPathFreeProduct vs
    IsHilbertSchmidt (actual - free * P) ∧
      hilbertSchmidtNorm (actual - free * P) ≤
        η * selectedMiddlePathBudget Cleft Cright us vs *
          Real.sqrt (sourceProjectionHeatBudget Ω hfinite) := by
  dsimp only [SourceMiddlePathEstimate] at h ⊢
  rw [selectedPathContinuation_terminal (positionProjection Ω) _ _ hp] at h
  exact h

theorem uniform_source_middle_projection_paths (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N : ℕ) :
    ∃ K : ℝ≥0, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ a : SupportedComplexSourceFactor ε t d,
            ∀ before after : List (SourceProjectionPathFactor ε t d),
              a.factor.degree +
                complexSourceWordDegree ((sourcePathSources before).map
                  SupportedComplexSourceFactor.factor) +
                complexSourceWordDegree ((sourcePathSources after).map
                  SupportedComplexSourceFactor.factor) ≤ N →
                ∀ s : Finset (Fin d), ComplexPhysicalBandSupported s a.factor.value →
                  ∀ H : ℝ, ComplexPhysicalLowerSupported (physicalLayerCoordinate ε t) H
                    a.factor.value →
                    SourceMiddlePathEstimate Ω hfinite a before after
                      (Real.sqrt ((K : ℝ) * Real.exp (-(fullWeightExponent ε) * H -
                        (s.card : ℝ) / 32))) := by
  obtain ⟨K, D, hD⟩ := uniform_source_path_marked_commutators ε hT N
  refine ⟨K, D, ?_⟩
  intro d hd Ω hfinite hpos t ht htT a before after hN s hb H hl
  let R := sourcePathContinuation before after
  let merged := sourcePathMergedFactor a before
  let Mleft : ℕ → FreeL2 d →L[ℂ] FreeL2 d :=
    fun n => (sourcePathPrefixSymbol a before n).operator volume
  let Mright : ℕ → FreeL2 d →L[ℂ] FreeL2 d :=
    fun n => (sourcePathPrefixSymbol merged R n).operator volume
  let Cleft := fun n => complexSourceWordBound (sourcePathPrefixFactors a before n)
  let Cright := fun n => complexSourceWordBound (sourcePathPrefixFactors merged R n)
  let η := Real.sqrt ((K : ℝ) * Real.exp (-(fullWeightExponent ε) * H - (s.card : ℝ) / 32))
  have hleftN : a.factor.degree + complexSourceWordDegree
      ((sourcePathSources before).map SupportedComplexSourceFactor.factor) ≤ N := by omega
  have hrightN : merged.factor.degree + complexSourceWordDegree
      ((sourcePathSources R).map SupportedComplexSourceFactor.factor) ≤ N := by
    rw [sourcePathMergedFactor_degree, sourcePathContinuation_sources]
    exact hN
  have hleftMarked : ∀ n, n ≤ (sourcePathLetters before).length →
      IsHilbertSchmidt (Mleft n * positionProjection Ω - positionProjection Ω * Mleft n) ∧
        hilbertSchmidtNorm (Mleft n * positionProjection Ω - positionProjection Ω * Mleft n) ≤
          η * Cleft n * Real.sqrt (sourceProjectionHeatBudget Ω hfinite) := by
    intro n _
    exact hD d hd Ω hfinite hpos t ht htT a before hleftN s hb H hl n
  have hrightMarked : ∀ n,
      n ≤ (selectedPathContinuation (sourcePathLetters before) (sourcePathLetters after)).length →
        IsHilbertSchmidt (Mright n * positionProjection Ω - positionProjection Ω * Mright n) ∧
          hilbertSchmidtNorm
            (Mright n * positionProjection Ω - positionProjection Ω * Mright n) ≤
            η * Cright n * Real.sqrt (sourceProjectionHeatBudget Ω hfinite) := by
    intro n _
    exact hD d hd Ω hfinite hpos t ht htT merged R hrightN s
      (sourcePathMergedFactor_band a before s hb) H
      (sourcePathMergedFactor_lower a before hl) n
  have hstart : Mright 0 = Mleft (sourcePathLetters before).length := by
    rw [sourcePathLetters, List.length_map]
    exact (sourcePathPrefixSymbol_zero merged R).trans (sourcePathMergedFactor_operator a before)
  have h := selectedMiddleProjectionPath_reduction (H := FreeL2 d) (positionProjection Ω)
    (positionProjection_idempotent Ω) (norm_positionProjection_le Ω)
    Mleft Mright Cleft Cright (sourcePathLetters before) (sourcePathLetters after)
    (by
      intro n hn
      dsimp only [Mleft]
      have hh := sourcePathPrefixSymbol_left_merge a before n hn
      cases hu : (sourcePathLetters before)[n] <;> simpa only [hu] using hh) hleftMarked
    (by
      intro n hn
      have hn' : n < (sourcePathLetters R).length := by
        simpa only [R, sourcePathContinuation_letters] using hn
      have hh := sourcePathPrefixSymbol_right_merge merged R n hn'
      cases hu :
          (selectedPathContinuation (sourcePathLetters before) (sourcePathLetters after))[n] <;>
        simpa only [R, sourcePathContinuation_letters, hu, Mright] using hh) hrightMarked hstart
    (sourcePathLetters_norm_controlled before) (sourcePathLetters_norm_controlled after)
  simpa only [SourceMiddlePathEstimate, Mleft, sourcePathPrefixSymbol_zero,
    Mright, Cleft, Cright, R, merged, η] using h

end HighDimensionalNeumannPolya
