module

public import HighDimensionalNeumannPolya.SourceLayerPaths

/-!
Actual selection in a source-layer path. When the largest layer
index dominates, a factor attaining it is selected. Otherwise an
angularly supported factor is selected. Both choices are members
of the original path, which can be split at the selected position.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def sourceLayerPathMaximum {ε : ℝ≥0} {t : ℝ} :
    List (SourceLayerPathFactor ε t d) → ℕ
  | [] => 0
  | .multiplier _ n :: us => max n (sourceLayerPathMaximum us)
  | .projection :: us => sourceLayerPathMaximum us

theorem sourceLayerPath_index_le_maximum {ε : ℝ≥0} {t : ℝ}
    (us : List (SourceLayerPathFactor ε t d))
    {a : SupportedComplexSourceFactor ε t d} {n : ℕ}
    (ha : SourceLayerPathFactor.multiplier a n ∈ us) :
    n ≤ sourceLayerPathMaximum us := by
  induction us with
  | nil => exact False.elim (List.not_mem_nil ha)
  | cons u us ih =>
    cases u with
    | projection =>
      have ht : SourceLayerPathFactor.multiplier a n ∈ us := by
        rcases List.mem_cons.mp ha with he | ht
        · cases he
        · exact ht
      exact ih ht
    | multiplier b m =>
      rcases List.mem_cons.mp ha with he | ht
      · cases he
        exact le_max_left _ _
      · exact (ih ht).trans (le_max_right _ _)

theorem sourceLayerPath_exists_at_maximum {ε : ℝ≥0} {t : ℝ}
    (us : List (SourceLayerPathFactor ε t d))
    (hne : ∃ a n, SourceLayerPathFactor.multiplier a n ∈ us) :
    ∃ a, SourceLayerPathFactor.multiplier a (sourceLayerPathMaximum us) ∈ us := by
  induction us with
  | nil =>
    obtain ⟨a, n, hn⟩ := hne
    exact False.elim (List.not_mem_nil hn)
  | cons u us ih =>
    cases u with
    | projection =>
      have ht : ∃ a n, SourceLayerPathFactor.multiplier a n ∈ us := by
        obtain ⟨a, n, hn⟩ := hne
        exact ⟨a, n, by
          rcases List.mem_cons.mp hn with he | ht
          · cases he
          · exact ht⟩
      obtain ⟨a, ha⟩ := ih ht
      exact ⟨a, List.mem_cons_of_mem _ ha⟩
    | multiplier a n =>
      by_cases hmax : sourceLayerPathMaximum us ≤ n
      · refine ⟨a, ?_⟩
        simp only [sourceLayerPathMaximum, max_eq_left hmax]
        exact List.mem_cons_self
      · have hpos : 0 < sourceLayerPathMaximum us := by omega
        have ht : ∃ a n, SourceLayerPathFactor.multiplier a n ∈ us := by
          by_contra hn
          have hz : sourceLayerPathMaximum us = 0 := by
            clear ih hne hmax hpos
            induction us with
            | nil => rfl
            | cons u us ih =>
              cases u with
              | projection =>
                exact ih (by
                  intro he
                  obtain ⟨a, n, ha⟩ := he
                  exact hn ⟨a, n, List.mem_cons_of_mem _ ha⟩)
              | multiplier a n =>
                exact False.elim (hn ⟨a, n, List.mem_cons_self⟩)
          omega
        obtain ⟨b, hb⟩ := ih ht
        refine ⟨b, ?_⟩
        simp only [sourceLayerPathMaximum, max_eq_right (le_of_not_ge hmax)]
        exact List.mem_cons_of_mem _ hb

theorem complexPhysicalBandSupported_empty (f : Point d → ℂ) :
    ComplexPhysicalBandSupported ∅ f := by
  intro y hy
  exact False.elim (hy (by intro i hi; exact False.elim (Finset.notMem_empty i hi)))

theorem sourceLayerPath_select_and_split {ε : ℝ≥0} {t : ℝ}
    (us : List (SourceLayerPathFactor ε t d)) (j : ℕ)
    (s : Finset (Fin d))
    (hang : ∃ a n, SourceLayerPathFactor.multiplier a n ∈ us ∧
      ComplexPhysicalBandSupported s a.factor.value ∧ j ≤ s.card) :
    ∃ a : SupportedComplexSourceFactor ε t d, ∃ n : ℕ, ∃ q : Finset (Fin d),
      ∃ before after : List (SourceLayerPathFactor ε t d),
        us = before ++ .multiplier a n :: after ∧
          ComplexPhysicalBandSupported q a.factor.value ∧
            n ≤ sourceLayerPathMaximum us ∧
              ((n = sourceLayerPathMaximum us ∧ j ≤ sourceLayerPathMaximum us) ∨
                (sourceLayerPathMaximum us ≤ j ∧ j ≤ q.card)) := by
  obtain ⟨b, m, hb, hbs, hsj⟩ := hang
  by_cases hj : j ≤ sourceLayerPathMaximum us
  · obtain ⟨a, ha⟩ := sourceLayerPath_exists_at_maximum us ⟨b, m, hb⟩
    obtain ⟨before, after, he⟩ := List.mem_iff_append.mp ha
    exact ⟨a, sourceLayerPathMaximum us, ∅, before, after, he,
      complexPhysicalBandSupported_empty _, le_rfl, Or.inl ⟨rfl, hj⟩⟩
  · obtain ⟨before, after, he⟩ := List.mem_iff_append.mp hb
    exact ⟨b, m, s, before, after, he, hbs,
      sourceLayerPath_index_le_maximum us hb, Or.inr ⟨le_of_not_ge hj, hsj⟩⟩

end HighDimensionalNeumannPolya
