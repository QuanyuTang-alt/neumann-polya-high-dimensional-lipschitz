module

public import HighDimensionalNeumannPolya.SourceLayerProjectionWords
public import HighDimensionalNeumannPolya.SelectedMiddleProjectionPaths

/-!
Literal paths of actual supported source multipliers and projections.
Every finite partial product contains the selected source factor.
Its lower and angular support therefore supplies one uniform
commutator gain for the entire path.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

inductive SourceProjectionPathFactor (ε : ℝ≥0) (t : ℝ) (d : ℕ)
  | multiplier (a : SourceProjectionFactor ε t d)
  | projection

def SourceProjectionPathFactor.letter {ε : ℝ≥0} {t : ℝ} :
    SourceProjectionPathFactor ε t d → ProjectionPathFactor (FreeL2 d)
  | .multiplier a => .letter a.budgeted.letter
  | .projection => .projection

def SourceProjectionPathFactor.source {ε : ℝ≥0} {t : ℝ} :
    SourceProjectionPathFactor ε t d → Option (SupportedComplexSourceFactor ε t d)
  | .multiplier a => some a.source
  | .projection => none

def sourcePathLetters {ε : ℝ≥0} {t : ℝ}
    (us : List (SourceProjectionPathFactor ε t d)) :
    List (ProjectionPathFactor (FreeL2 d)) :=
  us.map SourceProjectionPathFactor.letter

def sourcePathSources {ε : ℝ≥0} {t : ℝ}
    (us : List (SourceProjectionPathFactor ε t d)) :
    List (SupportedComplexSourceFactor ε t d) :=
  us.filterMap SourceProjectionPathFactor.source

theorem sourcePathSources_append {ε : ℝ≥0} {t : ℝ}
    (us vs : List (SourceProjectionPathFactor ε t d)) :
    sourcePathSources (us ++ vs) = sourcePathSources us ++ sourcePathSources vs :=
  List.filterMap_append

def sourcePathPrefixFactors {ε : ℝ≥0} {t : ℝ}
    (a : SupportedComplexSourceFactor ε t d)
    (us : List (SourceProjectionPathFactor ε t d)) (n : ℕ) :
    List (ComplexSourceFactor ε t d) :=
  sourcePrefixFactors a (sourcePathSources (us.take n)) (sourcePathSources (us.take n)).length

theorem sourcePathPrefixFactors_eq {ε : ℝ≥0} {t : ℝ}
    (a : SupportedComplexSourceFactor ε t d)
    (us : List (SourceProjectionPathFactor ε t d)) (n : ℕ) :
    sourcePathPrefixFactors a us n =
      a.factor :: (sourcePathSources (us.take n)).map SupportedComplexSourceFactor.factor := by
  simp only [sourcePathPrefixFactors, sourcePrefixFactors, List.take_length]

def sourcePathPrefixSymbol {ε : ℝ≥0} {t : ℝ}
    (a : SupportedComplexSourceFactor ε t d)
    (us : List (SourceProjectionPathFactor ε t d)) (n : ℕ) : BoundedSymbol (Point d) :=
  sourcePrefixSymbol a (sourcePathSources (us.take n)) (sourcePathSources (us.take n)).length

theorem sourcePathPrefixSymbol_zero {ε : ℝ≥0} {t : ℝ}
    (a : SupportedComplexSourceFactor ε t d)
    (us : List (SourceProjectionPathFactor ε t d)) :
    (sourcePathPrefixSymbol a us 0).operator volume = a.symbol.operator volume := by
  exact sourcePrefixSymbol_zero a []

theorem sourcePathPrefixSymbol_succ {ε : ℝ≥0} {t : ℝ}
    (a : SupportedComplexSourceFactor ε t d)
    (us : List (SourceProjectionPathFactor ε t d)) (n : ℕ) (hn : n < us.length) :
    (sourcePathPrefixSymbol a us (n + 1)).operator volume =
      match us[n] with
        | .multiplier u => (sourcePathPrefixSymbol a us n).operator volume *
            u.source.symbol.operator volume
        | .projection => (sourcePathPrefixSymbol a us n).operator volume := by
  have he := List.take_succ_eq_append_getElem hn
  cases hu : us[n] with
  | multiplier u =>
    dsimp only
    rw [← boundedSymbolMul_operator]
    apply BoundedSymbol.operator_eq_of_symbol_eq
    intro ξ
    change complexSourceWordValue (sourcePathPrefixFactors a us (n + 1)) _ =
      complexSourceWordValue (sourcePathPrefixFactors a us n) _ * u.source.factor.value _
    simp only [sourcePathPrefixFactors_eq, he, hu,
      sourcePathSources, List.filterMap_append, List.filterMap_cons, SourceProjectionPathFactor.source,
      List.filterMap_nil, List.map_append, List.map_cons, List.map_nil,
      complexSourceWordValue_append, complexSourceWordValue, mul_one, mul_assoc]
  | projection =>
    dsimp only
    apply BoundedSymbol.operator_eq_of_symbol_eq
    intro ξ
    change complexSourceWordValue (sourcePathPrefixFactors a us (n + 1)) _ =
      complexSourceWordValue (sourcePathPrefixFactors a us n) _
    simp only [sourcePathPrefixFactors_eq, he, hu,
      sourcePathSources, List.filterMap_append, List.filterMap_cons, SourceProjectionPathFactor.source,
      List.filterMap_nil, List.append_nil]

theorem sourcePathPrefix_degree_le {ε : ℝ≥0} {t : ℝ}
    (a : SupportedComplexSourceFactor ε t d)
    (us : List (SourceProjectionPathFactor ε t d)) (n : ℕ) :
    a.factor.degree +
        complexSourceWordDegree ((sourcePathSources (us.take n)).map
          SupportedComplexSourceFactor.factor) ≤
      a.factor.degree +
        complexSourceWordDegree ((sourcePathSources us).map SupportedComplexSourceFactor.factor) := by
  have h := complexSourceWordDegree_append
    ((sourcePathSources (us.take n)).map SupportedComplexSourceFactor.factor)
    ((sourcePathSources (us.drop n)).map SupportedComplexSourceFactor.factor)
  rw [← List.map_append, ← sourcePathSources_append, List.take_append_drop] at h
  omega

theorem sourcePathLetters_norm_controlled {ε : ℝ≥0} {t : ℝ}
    (us : List (SourceProjectionPathFactor ε t d)) :
    ∀ u ∈ sourcePathLetters us, ProjectionPathNormControlled u := by
  intro u hu
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
  cases v with
  | multiplier a => exact a.budgeted.norm_operator_le
  | projection => trivial

theorem uniform_source_path_marked_commutators (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N : ℕ) :
    ∃ K : ℝ≥0, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ a : SupportedComplexSourceFactor ε t d,
            ∀ us : List (SourceProjectionPathFactor ε t d),
              a.factor.degree + complexSourceWordDegree
                ((sourcePathSources us).map SupportedComplexSourceFactor.factor) ≤ N →
                  ∀ s : Finset (Fin d), ComplexPhysicalBandSupported s a.factor.value →
                    ∀ H : ℝ, ComplexPhysicalLowerSupported (physicalLayerCoordinate ε t) H
                      a.factor.value → ∀ n : ℕ,
                        IsHilbertSchmidt
                          (positionCommutator Ω (sourcePathPrefixSymbol a us n)) ∧
                          hilbertSchmidtNorm
                            (positionCommutator Ω (sourcePathPrefixSymbol a us n)) ≤
                            Real.sqrt ((K : ℝ) * Real.exp (-(fullWeightExponent ε) * H -
                              (s.card : ℝ) / 32)) *
                              complexSourceWordBound (sourcePathPrefixFactors a us n) *
                                Real.sqrt (sourceProjectionHeatBudget Ω hfinite) := by
  obtain ⟨K, hK, D, hD⟩ := uniform_source_prefix_marked_commutators ε hT N
  refine ⟨⟨K, hK⟩, D, ?_⟩
  intro d hd Ω hfinite hpos t ht htT a us hN s hb H hl n
  exact hD d hd Ω hfinite hpos t ht htT a (sourcePathSources (us.take n))
    ((sourcePathPrefix_degree_le a us n).trans hN) s hb H hl
    (sourcePathSources (us.take n)).length

end HighDimensionalNeumannPolya
