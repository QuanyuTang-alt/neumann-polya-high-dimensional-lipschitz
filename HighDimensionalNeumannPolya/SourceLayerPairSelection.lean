module

public import HighDimensionalNeumannPolya.SourceSelectedCyclicExponential
public import HighDimensionalNeumannPolya.SourceLayerOriginalPaths

/-!
Automatic highest-layer or angular selection in actual cyclic layer
words. Selection and rotation refer to members of the original word.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def sourceLayerPairPath {ε : ℝ≥0} {t : ℝ}
    (as : List (SupportedComplexSourceFactor ε t d × ℕ)) :
    List (SourceLayerPathFactor ε t d) :=
  as.map (fun u => .multiplier u.1 u.2)

def sourceLayerPairs {ε : ℝ≥0} {t : ℝ} :
    List (SourceLayerPathFactor ε t d) → List (SupportedComplexSourceFactor ε t d × ℕ)
  | [] => []
  | .multiplier a n :: us => (a, n) :: sourceLayerPairs us
  | .projection :: us => sourceLayerPairs us

def sourceLayerPairDegree {ε : ℝ≥0} {t : ℝ} :
    List (SupportedComplexSourceFactor ε t d × ℕ) → ℕ
  | [] => 0
  | u :: us => u.1.factor.degree + 1 + sourceLayerPairDegree us

def sourceLayerPairSources {ε : ℝ≥0} {t : ℝ}
    (as : List (SupportedComplexSourceFactor ε t d × ℕ)) :
    List (SupportedComplexSourceFactor ε t d) :=
  as.map (fun u => u.1.layer u.2)

def sourceLayerPairMaximum {ε : ℝ≥0} {t : ℝ}
    (as : List (SupportedComplexSourceFactor ε t d × ℕ)) : ℕ :=
  sourceLayerPathMaximum (sourceLayerPairPath as)

theorem sourceLayerPairs_append {ε : ℝ≥0} {t : ℝ}
    (us vs : List (SourceLayerPathFactor ε t d)) :
    sourceLayerPairs (us ++ vs) = sourceLayerPairs us ++ sourceLayerPairs vs := by
  induction us with
  | nil => rfl
  | cons u us ih => cases u <;> simp only [List.cons_append, sourceLayerPairs, ih]

theorem sourceLayerPairs_path {ε : ℝ≥0} {t : ℝ}
    (as : List (SupportedComplexSourceFactor ε t d × ℕ)) :
    sourceLayerPairs (sourceLayerPairPath as) = as := by
  induction as with
  | nil => rfl
  | cons a as ih => exact congrArg (List.cons a) ih

theorem sourceLayerPairDegree_append {ε : ℝ≥0} {t : ℝ}
    (as bs : List (SupportedComplexSourceFactor ε t d × ℕ)) :
    sourceLayerPairDegree (as ++ bs) = sourceLayerPairDegree as + sourceLayerPairDegree bs := by
  induction as with
  | nil => exact (Nat.zero_add _).symm
  | cons a as ih =>
    simp only [List.cons_append, sourceLayerPairDegree, ih, Nat.add_assoc]

theorem sourceLayerPairPath_degree {ε : ℝ≥0} {t : ℝ}
    (as : List (SupportedComplexSourceFactor ε t d × ℕ)) :
    sourceLayerPathDegree (sourceLayerPairPath as) = sourceLayerPairDegree as := by
  induction as with
  | nil => rfl
  | cons a as ih => exact congrArg (fun k => a.1.factor.degree + 1 + k) ih

theorem sourceLayerProjectionFactors_sources (ε K : ℝ≥0) {t : ℝ} (hd : 2 ≤ d)
    (as : List (SupportedComplexSourceFactor ε t d × ℕ)) :
    (sourceLayerProjectionFactors ε K hd as).map SourceProjectionFactor.source =
      sourceLayerPairSources as := by
  induction as with
  | nil => rfl
  | cons a as ih => exact congrArg (List.cons (a.1.layer a.2)) ih

theorem sourceLayerProjectionFactors_degree (ε K : ℝ≥0) {t : ℝ} (hd : 2 ≤ d)
    (as : List (SupportedComplexSourceFactor ε t d × ℕ)) :
    complexSourceWordDegree (((sourceLayerProjectionFactors ε K hd as).map
      SourceProjectionFactor.source).map SupportedComplexSourceFactor.factor) =
        sourceLayerPairDegree as := by
  induction as with
  | nil => rfl
  | cons a as ih => exact congrArg (fun k => a.1.factor.degree + 1 + k) ih

theorem sourceLayerPair_member_bounded {ε : ℝ≥0} {t C : ℝ}
    (as : List (SupportedComplexSourceFactor ε t d × ℕ)) (N : ℕ)
    (hdegree : sourceLayerPairDegree as ≤ N) (hb : ∀ u ∈ as, u.1.factor.bound ≤ C) :
    ∀ u ∈ as, sourceLayerPairBounded C N (sourceLayerPairMaximum as) u := by
  intro u hu
  have hmem : SourceLayerPathFactor.multiplier u.1 u.2 ∈ sourceLayerPairPath as :=
    List.mem_map.mpr ⟨u, hu, rfl⟩
  refine ⟨hb u hu, ?_, sourceLayerPath_index_le_maximum _ hmem⟩
  exact (sourceLayerPath_member_degree_le _ hmem).trans
    (by simpa only [sourceLayerPairPath_degree] using hdegree)

theorem sourceLayerPair_select_and_split {ε : ℝ≥0} {t : ℝ}
    (as : List (SupportedComplexSourceFactor ε t d × ℕ)) (j : ℕ) (s : Finset (Fin d))
    (hang : ∃ u ∈ as, ComplexPhysicalBandSupported s u.1.factor.value ∧ j ≤ s.card) :
    ∃ a : SupportedComplexSourceFactor ε t d, ∃ n : ℕ, ∃ q : Finset (Fin d),
      ∃ before after : List (SupportedComplexSourceFactor ε t d × ℕ),
        as = before ++ (a, n) :: after ∧
          ComplexPhysicalBandSupported q a.factor.value ∧
            ((n = sourceLayerPairMaximum as ∧ j ≤ sourceLayerPairMaximum as) ∨
              (sourceLayerPairMaximum as ≤ j ∧ j ≤ q.card)) := by
  have hang' : ∃ a n, SourceLayerPathFactor.multiplier a n ∈ sourceLayerPairPath as ∧
      ComplexPhysicalBandSupported s a.factor.value ∧ j ≤ s.card := by
    obtain ⟨u, hu, hs, hj⟩ := hang
    exact ⟨u.1, u.2, List.mem_map.mpr ⟨u, hu, rfl⟩, hs, hj⟩
  obtain ⟨a, n, q, before, after, he, hs, _, hselect⟩ :=
    sourceLayerPath_select_and_split (sourceLayerPairPath as) j s hang'
  refine ⟨a, n, q, sourceLayerPairs before, sourceLayerPairs after, ?_, hs, hselect⟩
  have h := congrArg sourceLayerPairs he
  rw [sourceLayerPairs_path, sourceLayerPairs_append] at h
  exact h

theorem uniform_source_cyclic_layer_exponential (ε : ℝ≥0) {T C : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (N L : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ as : List (SupportedComplexSourceFactor ε t d × ℕ), as.length ≤ L →
            sourceLayerPairDegree as ≤ N → (∀ u ∈ as, u.1.factor.bound ≤ C) →
              ∀ j : ℕ, ∀ s : Finset (Fin d),
                (∃ u ∈ as, ComplexPhysicalBandSupported s u.1.factor.value ∧ j ≤ s.card) →
                  IsTraceClass (sourceProjectionWord Ω (sourceLayerPairSources as)) ∧
                    ‖sourceCyclicTraceError Ω (sourceLayerPairSources as)‖ ≤
                      Q * Real.exp (-sourceLayerWordRate ε *
                        ((sourceLayerPairMaximum as : ℝ) + (j : ℝ))) *
                          sourceProjectionHeatBudget Ω hfinite := by
  obtain ⟨Q, hQ, K, D, h₂, hD⟩ := uniform_source_selected_cyclic_exponential ε hT hC N L
  refine ⟨Q, hQ, D, ?_⟩
  intro d hd Ω hfinite hpos t ht htT as hlen hdegree hb j s hang
  obtain ⟨a, n, q, before, after, he, hs, hselect⟩ :=
    sourceLayerPair_select_and_split as j s hang
  have ha : (a, n) ∈ as := by rw [he]; exact List.mem_append_right _ List.mem_cons_self
  have hbounded := sourceLayerPair_member_bounded as N hdegree hb
  have hlen' : before.length + after.length ≤ L := by
    rw [he, List.length_append, List.length_cons] at hlen
    omega
  have hbb : ∀ u ∈ before, sourceLayerPairBounded C N (sourceLayerPairMaximum as) u := by
    intro u hu
    apply hbounded u
    rw [he]
    exact List.mem_append_left _ hu
  have hba : ∀ u ∈ after, sourceLayerPairBounded C N (sourceLayerPairMaximum as) u := by
    intro u hu
    apply hbounded u
    rw [he]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hu)
  have hN : (a.layer n).factor.degree + complexSourceWordDegree
      (((sourceLayerProjectionFactors ε K (h₂.trans hd) after ++
        sourceLayerProjectionFactors ε K (h₂.trans hd) before).map
          SourceProjectionFactor.source).map SupportedComplexSourceFactor.factor) ≤ N := by
    rw [← sourceLayerProjectionFactors_append, sourceLayerProjectionFactors_degree,
      sourceLayerPairDegree_append]
    rw [he, sourceLayerPairDegree_append] at hdegree
    change a.factor.degree + 1 + (sourceLayerPairDegree after + sourceLayerPairDegree before) ≤ N
    change sourceLayerPairDegree before +
      (a.factor.degree + 1 + sourceLayerPairDegree after) ≤ N at hdegree
    omega
  have h := hD d hd Ω hfinite hpos t ht htT a (hb (a, n) ha) n
    (sourceLayerPairMaximum as) j before after hlen' hbb hba hN q hs hselect
  dsimp only at h
  rw [sourceLayerProjectionFactors_sources, sourceLayerProjectionFactors_sources] at h
  have ho : sourceLayerPairSources before ++ a.layer n :: sourceLayerPairSources after =
      sourceLayerPairSources as := by
    rw [he]
    simp only [sourceLayerPairSources, List.map_append, List.map_cons]
  rw [ho] at h
  exact h

end HighDimensionalNeumannPolya
