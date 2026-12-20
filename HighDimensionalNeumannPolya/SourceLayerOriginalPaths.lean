module

public import HighDimensionalNeumannPolya.SourceLayerSelection
public import HighDimensionalNeumannPolya.ProjectionPathConcatenation

/-!
Original-order words of actual smooth source layers. Automatic
selection is combined with the selected-middle estimate, with all
degree, value and projection premises obtained from the original path.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def sourceLayerPathDegree {ε : ℝ≥0} {t : ℝ} :
    List (SourceLayerPathFactor ε t d) → ℕ
  | [] => 0
  | .multiplier a _ :: us => a.factor.degree + 1 + sourceLayerPathDegree us
  | .projection :: us => sourceLayerPathDegree us

def sourceLayerWord {ε : ℝ≥0} {t : ℝ} (P : FreeL2 d →L[ℂ] FreeL2 d) :
    List (SourceLayerPathFactor ε t d) → FreeL2 d →L[ℂ] FreeL2 d
  | [] => 1
  | .multiplier a n :: us => (a.layer n).symbol.operator volume * sourceLayerWord P us
  | .projection :: us => P * sourceLayerWord P us

def sourceLayerFreeProduct {ε : ℝ≥0} {t : ℝ} :
    List (SourceLayerPathFactor ε t d) → FreeL2 d →L[ℂ] FreeL2 d
  | [] => 1
  | .multiplier a n :: us => (a.layer n).symbol.operator volume * sourceLayerFreeProduct us
  | .projection :: us => sourceLayerFreeProduct us

def sourceLayerRightDefect {ε : ℝ≥0} {t : ℝ}
    (Ω : Opens (Point d)) (us : List (SourceLayerPathFactor ε t d)) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  sourceLayerWord (positionProjection Ω) us -
    sourceLayerFreeProduct us * positionProjection Ω

theorem sourceLayerPathDegree_append {ε : ℝ≥0} {t : ℝ}
    (us vs : List (SourceLayerPathFactor ε t d)) :
    sourceLayerPathDegree (us ++ vs) = sourceLayerPathDegree us + sourceLayerPathDegree vs := by
  induction us with
  | nil => exact (Nat.zero_add _).symm
  | cons u us ih =>
    cases u <;> simp only [List.cons_append, sourceLayerPathDegree, ih, Nat.add_assoc]

theorem sourceLayerPathDegree_reverse {ε : ℝ≥0} {t : ℝ}
    (us : List (SourceLayerPathFactor ε t d)) :
    sourceLayerPathDegree us.reverse = sourceLayerPathDegree us := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [List.reverse_cons, sourceLayerPathDegree_append, ih]
    cases u <;> simp only [sourceLayerPathDegree] <;> omega

theorem sourceLayerPath_degree {ε : ℝ≥0} {t : ℝ} (hd : 2 ≤ d)
    (us : List (SourceLayerPathFactor ε t d)) :
    complexSourceWordDegree ((sourcePathSources (sourceLayerPath hd us)).map
      SupportedComplexSourceFactor.factor) = sourceLayerPathDegree us := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    cases u with
    | multiplier a n =>
      change a.factor.degree + 1 + complexSourceWordDegree
        ((sourcePathSources (sourceLayerPath hd us)).map
          SupportedComplexSourceFactor.factor) = _
      rw [ih]
      rfl
    | projection => exact ih

theorem sourceLayerPath_member_degree_le {ε : ℝ≥0} {t : ℝ}
    (us : List (SourceLayerPathFactor ε t d))
    {a : SupportedComplexSourceFactor ε t d} {n : ℕ}
    (ha : SourceLayerPathFactor.multiplier a n ∈ us) :
    a.factor.degree ≤ sourceLayerPathDegree us := by
  induction us with
  | nil => exact False.elim (List.not_mem_nil ha)
  | cons u us ih =>
    cases u with
    | projection =>
      apply ih
      rcases List.mem_cons.mp ha with he | ht
      · cases he
      · exact ht
    | multiplier b m =>
      rcases List.mem_cons.mp ha with he | ht
      · cases he
        change a.factor.degree ≤ a.factor.degree + 1 + _
        omega
      · exact (ih ht).trans (Nat.le_add_left _ _)

theorem sourceLayerPath_hasProjection_iff {ε : ℝ≥0} {t : ℝ} (hd : 2 ≤ d)
    (us : List (SourceLayerPathFactor ε t d)) :
    projectionPathHasProjection (sourcePathLetters (sourceLayerPath hd us)) = true ↔
      SourceLayerPathFactor.projection ∈ us := by
  induction us with
  | nil => simp only [sourceLayerPath, sourcePathLetters, List.map_nil,
      projectionPathHasProjection, Bool.false_eq_true, List.not_mem_nil]
  | cons u us ih =>
    cases u with
    | projection => simp only [sourceLayerPath, sourcePathLetters, List.map_cons,
        SourceLayerPathFactor.path, SourceProjectionPathFactor.letter,
        projectionPathHasProjection, List.mem_cons_self]
    | multiplier a n =>
      change (projectionPathHasProjection (sourcePathLetters (sourceLayerPath hd us)) = true) ↔
        SourceLayerPathFactor.projection ∈ SourceLayerPathFactor.multiplier a n :: us
      rw [ih, List.mem_cons]
      constructor
      · exact Or.inr
      · intro h
        rcases h with he | ht
        · cases he
        · exact ht

theorem sourceLayerPath_word {ε : ℝ≥0} {t : ℝ} (hd : 2 ≤ d)
    (P : FreeL2 d →L[ℂ] FreeL2 d) (us : List (SourceLayerPathFactor ε t d)) :
    projectionPathWord P (sourcePathLetters (sourceLayerPath hd us)) = sourceLayerWord P us := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    cases u with
    | multiplier a n =>
      change (a.layer n).symbol.operator volume * projectionPathWord P
        (sourcePathLetters (sourceLayerPath hd us)) = _
      rw [ih]
      rfl
    | projection =>
      change P * projectionPathWord P (sourcePathLetters (sourceLayerPath hd us)) = _
      rw [ih]
      rfl

theorem sourceLayerPath_freeProduct {ε : ℝ≥0} {t : ℝ} (hd : 2 ≤ d)
    (us : List (SourceLayerPathFactor ε t d)) :
    projectionPathFreeProduct (sourcePathLetters (sourceLayerPath hd us)) =
      sourceLayerFreeProduct us := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    cases u with
    | multiplier a n =>
      change (a.layer n).symbol.operator volume * projectionPathFreeProduct
        (sourcePathLetters (sourceLayerPath hd us)) = _
      rw [ih]
      rfl
    | projection => exact ih

theorem sourceLayerWord_append {ε : ℝ≥0} {t : ℝ}
    (P : FreeL2 d →L[ℂ] FreeL2 d) (us vs : List (SourceLayerPathFactor ε t d)) :
    sourceLayerWord P (us ++ vs) = sourceLayerWord P us * sourceLayerWord P vs := by
  induction us with
  | nil => exact (one_mul _).symm
  | cons u us ih =>
    cases u <;> simp only [List.cons_append, sourceLayerWord, ih, mul_assoc]

theorem sourceLayerFreeProduct_append {ε : ℝ≥0} {t : ℝ}
    (us vs : List (SourceLayerPathFactor ε t d)) :
    sourceLayerFreeProduct (us ++ vs) = sourceLayerFreeProduct us * sourceLayerFreeProduct vs := by
  induction us with
  | nil => exact (one_mul _).symm
  | cons u us ih =>
    cases u <;> simp only [List.cons_append, sourceLayerFreeProduct, ih, mul_assoc]

theorem sourceMiddleRightDefect_original {ε : ℝ≥0} {t : ℝ} (hd : 2 ≤ d)
    (Ω : Opens (Point d)) (a : SupportedComplexSourceFactor ε t d) (n : ℕ)
    (before after : List (SourceLayerPathFactor ε t d)) :
    sourceMiddleRightDefect Ω (a.layer n)
      (sourceLayerPath hd before.reverse) (sourceLayerPath hd after) =
        sourceLayerRightDefect Ω (before ++ .multiplier a n :: after) := by
  unfold sourceMiddleRightDefect sourceLayerRightDefect
  simp only [sourceLayerPath, sourcePathLetters, List.map_reverse, List.reverse_reverse]
  change projectionPathWord (positionProjection Ω)
      (sourcePathLetters (sourceLayerPath hd before)) * (a.layer n).symbol.operator volume *
        projectionPathWord (positionProjection Ω) (sourcePathLetters (sourceLayerPath hd after)) -
      (projectionPathFreeProduct (sourcePathLetters (sourceLayerPath hd before)) *
        (a.layer n).symbol.operator volume *
          projectionPathFreeProduct (sourcePathLetters (sourceLayerPath hd after))) *
            positionProjection Ω = _
  rw [sourceLayerPath_word, sourceLayerPath_word, sourceLayerPath_freeProduct,
    sourceLayerPath_freeProduct, sourceLayerWord_append, sourceLayerFreeProduct_append]
  simp only [sourceLayerWord, sourceLayerFreeProduct, mul_assoc]

theorem sourceLayerPath_bounded_at_maximum {ε : ℝ≥0} {t C : ℝ}
    (us : List (SourceLayerPathFactor ε t d)) (N : ℕ)
    (hdegree : sourceLayerPathDegree us ≤ N)
    (hb : ∀ a n, SourceLayerPathFactor.multiplier a n ∈ us → a.factor.bound ≤ C) :
    ∀ u ∈ us, u.bounded C N (sourceLayerPathMaximum us) := by
  intro u hu
  cases u with
  | projection => trivial
  | multiplier a n =>
    exact ⟨hb a n hu, (sourceLayerPath_member_degree_le us hu).trans hdegree,
      sourceLayerPath_index_le_maximum us hu⟩

theorem uniform_source_layer_original_paths (ε : ℝ≥0) {T C : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (N L : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ us : List (SourceLayerPathFactor ε t d), us.length ≤ L →
            sourceLayerPathDegree us ≤ N →
              (∀ a n, SourceLayerPathFactor.multiplier a n ∈ us → a.factor.bound ≤ C) →
                SourceLayerPathFactor.projection ∈ us → ∀ j : ℕ, ∀ s : Finset (Fin d),
                  (∃ a n, SourceLayerPathFactor.multiplier a n ∈ us ∧
                    ComplexPhysicalBandSupported s a.factor.value ∧ j ≤ s.card) →
                      IsHilbertSchmidt (sourceLayerRightDefect Ω us) ∧
                        hilbertSchmidtNorm (sourceLayerRightDefect Ω us) ≤
                          Q * Real.exp (-sourceLayerWordRate ε *
                            ((sourceLayerPathMaximum us : ℝ) + (j : ℝ))) *
                              Real.sqrt (sourceProjectionHeatBudget Ω hfinite) := by
  obtain ⟨Q, hQ, D, h₂, hD⟩ := uniform_source_layer_middle_exponential ε hT hC N L
  refine ⟨Q, hQ, D, ?_⟩
  intro d hd Ω hfinite hpos t ht htT us hlen hdegree hb hp j s hang
  obtain ⟨a, n, q, before, after, he, hband, _, hselect⟩ :=
    sourceLayerPath_select_and_split us j s hang
  have ha : SourceLayerPathFactor.multiplier a n ∈ us := by
    rw [he]
    exact List.mem_append_right _ List.mem_cons_self
  have hbefore : before.length ≤ L := by
    rw [he, List.length_append, List.length_cons] at hlen
    omega
  have hafter : after.length ≤ L := by
    rw [he, List.length_append, List.length_cons] at hlen
    omega
  have hbounded := sourceLayerPath_bounded_at_maximum us N hdegree hb
  have hbb : ∀ u ∈ before.reverse, u.bounded C N (sourceLayerPathMaximum us) := by
    intro u hu
    apply hbounded u
    rw [he]
    exact List.mem_append_left _ (List.mem_reverse.mp hu)
  have hba : ∀ u ∈ after, u.bounded C N (sourceLayerPathMaximum us) := by
    intro u hu
    apply hbounded u
    rw [he]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hu)
  have hN : (a.layer n).factor.degree +
      complexSourceWordDegree ((sourcePathSources (sourceLayerPath (h₂.trans hd)
        before.reverse)).map SupportedComplexSourceFactor.factor) +
      complexSourceWordDegree ((sourcePathSources (sourceLayerPath (h₂.trans hd)
        after)).map SupportedComplexSourceFactor.factor) ≤ N := by
    rw [sourceLayerPath_degree, sourceLayerPath_degree, sourceLayerPathDegree_reverse]
    rw [he, sourceLayerPathDegree_append] at hdegree
    change a.factor.degree + 1 + sourceLayerPathDegree before + sourceLayerPathDegree after ≤ N
    change sourceLayerPathDegree before +
      (a.factor.degree + 1 + sourceLayerPathDegree after) ≤ N at hdegree
    omega
  have hP : projectionPathHasProjection (sourcePathLetters
      (sourceLayerPath (h₂.trans hd) before.reverse)) = true ∨
        projectionPathHasProjection (sourcePathLetters
          (sourceLayerPath (h₂.trans hd) after)) = true := by
    rw [sourceLayerPath_hasProjection_iff, sourceLayerPath_hasProjection_iff]
    rw [he, List.mem_append, List.mem_cons] at hp
    rcases hp with hp | hp
    · exact Or.inl (List.mem_reverse.mpr hp)
    · rcases hp with he | hp
      · cases he
      · exact Or.inr hp
  have h := hD d hd Ω hfinite hpos t ht htT a (hb a n ha) n
    (sourceLayerPathMaximum us) j before.reverse after
      (by simpa only [List.length_reverse] using hbefore) hafter hbb hba hN hP q hband hselect
  rw [sourceMiddleRightDefect_original, ← he] at h
  exact h

end HighDimensionalNeumannPolya
