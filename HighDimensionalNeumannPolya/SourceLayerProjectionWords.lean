module

public import HighDimensionalNeumannPolya.SourceLayerProjectionBudgets

/-!
Concrete finite words of source-layer letters. All individual
commutator hypotheses in the prefix projection estimate are discharged
by the uniform estimates for the actual layer symbols. The two
constants and the dimension threshold precede all domains, words,
layer indices and distinguished support conditions.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem complexSourceWordDegree_member_le {ε : ℝ≥0} {t : ℝ}
    {as : List (ComplexSourceFactor ε t d)} {a : ComplexSourceFactor ε t d}
    (ha : a ∈ as) : a.degree ≤ complexSourceWordDegree as := by
  induction as with
  | nil => simp only [List.not_mem_nil] at ha
  | cons b bs ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Nat.le_add_right _ _
    · exact (ih ha).trans (Nat.le_add_left _ _)

def sourceLayerProjectionFactors (ε K : ℝ≥0) {t : ℝ} (hd : 2 ≤ d)
    (as : List (SupportedComplexSourceFactor ε t d × ℕ)) :
    List (SourceProjectionFactor ε t d) :=
  as.map (fun u => budgetedSourceLayer ε K hd u.1 ∅ u.2)

theorem sourceLayerProjectionFactors_append (ε K : ℝ≥0) {t : ℝ} (hd : 2 ≤ d)
    (as bs : List (SupportedComplexSourceFactor ε t d × ℕ)) :
    sourceLayerProjectionFactors ε K hd (as ++ bs) =
      sourceLayerProjectionFactors ε K hd as ++ sourceLayerProjectionFactors ε K hd bs :=
  List.map_append

def SourcePrefixProjectionEstimate {ε : ℝ≥0} {t : ℝ}
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (a : SupportedComplexSourceFactor ε t d)
    (as : List (SourceProjectionFactor ε t d)) (η : ℝ) : Prop :=
  let B := sourceProjectionHeatBudget Ω hfinite
  let M := fun n => (sourcePrefixSymbol a (as.map SourceProjectionFactor.source) n).operator volume
  let C := fun n => complexSourceWordBound
    (sourcePrefixFactors a (as.map SourceProjectionFactor.source) n)
  let letter := fun u : SourceProjectionFactor ε t d => u.budgeted.letter
  IsHilbertSchmidt (projectionPrefixDefect (positionProjection Ω) (M 0) (as.map letter)) ∧
    hilbertSchmidtNorm (projectionPrefixDefect (positionProjection Ω) (M 0) (as.map letter)) ≤
      η * prefixHilbertSchmidtBudget (fun n _ => n + 1) C letter 0 as * Real.sqrt B ∧
    IsTraceClass (projectionPrefixDefect (positionProjection Ω) (M 0) (as.map letter)) ∧
    traceNorm (projectionPrefixDefect (positionProjection Ω) (M 0) (as.map letter)) ≤
      η * prefixTraceBudget (fun n _ => n + 1) C letter 0 as * B ∧
    IsTraceClass (positionProjection Ω * M 0 * projectionWord (positionProjection Ω)
      (as.map letter)) ∧
    ‖operatorTrace (positionProjection Ω * M 0 * projectionWord (positionProjection Ω)
      (as.map letter)) -
      (domainVolume (Ω : Set (Point d)) : ℂ) *
        ∫ ξ, complexSourceWordValue
          (sourcePrefixFactors a (as.map SourceProjectionFactor.source) as.length)
            (physicalMomentum ξ)‖ ≤
      η * prefixTraceBudget (fun n _ => n + 1) C letter 0 as * B

theorem uniform_source_layer_projection_words (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N : ℕ) :
    ∃ K : ℝ≥0, ∃ Kmarked : ℝ≥0, ∃ d₀ : ℕ, ∃ h₀ : 2 ≤ d₀,
      ∀ d : ℕ, ∀ hd : d₀ ≤ d,
        ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
          0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
            ∀ a : SupportedComplexSourceFactor ε t d,
              ∀ as : List (SupportedComplexSourceFactor ε t d × ℕ),
                let us := sourceLayerProjectionFactors ε K (h₀.trans hd) as
                a.factor.degree + complexSourceWordDegree
                  ((us.map SourceProjectionFactor.source).map
                    SupportedComplexSourceFactor.factor) ≤ N →
                  ∀ s : Finset (Fin d), ComplexPhysicalBandSupported s a.factor.value →
                    ∀ H : ℝ, ComplexPhysicalLowerSupported (physicalLayerCoordinate ε t) H
                      a.factor.value →
                        SourcePrefixProjectionEstimate Ω hfinite a us
                          (Real.sqrt ((Kmarked : ℝ) *
                            Real.exp (-(fullWeightExponent ε) * H - (s.card : ℝ) / 32))) := by
  obtain ⟨K, D, h₂, hD⟩ := uniform_source_layer_projection_budgets ε hT N
  obtain ⟨Kmarked, hKmarked, Dmarked, hDmarked⟩ :=
    uniform_source_prefix_projection_bounds ε hT N
  refine ⟨K, ⟨Kmarked, hKmarked⟩, max D Dmarked,
    h₂.trans (le_max_left _ _), ?_⟩
  intro d hd Ω hfinite hpos t ht htT a as
  dsimp only
  let hd₂ : 2 ≤ d := (h₂.trans (le_max_left D Dmarked)).trans hd
  let us := sourceLayerProjectionFactors ε K hd₂ as
  intro hN s hb H hl
  change a.factor.degree + complexSourceWordDegree
    ((us.map SourceProjectionFactor.source).map SupportedComplexSourceFactor.factor) ≤ N at hN
  have hcontrol : ∀ u ∈ us, IsHilbertSchmidt (positionCommutator Ω u.source.symbol) ∧
      hilbertSchmidtNorm (positionCommutator Ω u.source.symbol) ≤
        u.commutatorBudget * Real.sqrt (sourceProjectionHeatBudget Ω hfinite) := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    have hmem : (budgetedSourceLayer ε K hd₂ v.1 ∅ v.2).source.factor ∈
        (us.map SourceProjectionFactor.source).map SupportedComplexSourceFactor.factor := by
      apply List.mem_map.mpr
      refine ⟨(budgetedSourceLayer ε K hd₂ v.1 ∅ v.2).source, ?_, rfl⟩
      apply List.mem_map.mpr
      exact ⟨budgetedSourceLayer ε K hd₂ v.1 ∅ v.2, List.mem_map.mpr ⟨v, hv, rfl⟩, rfl⟩
    have hdegree : v.1.factor.degree ≤ N := by
      have hm := complexSourceWordDegree_member_le hmem
      change v.1.factor.degree + 1 ≤ _ at hm
      omega
    have hb₀ : ComplexPhysicalBandSupported ∅ v.1.factor.value := by
      intro y hy
      exact False.elim (hy (by
        intro i hi
        exact False.elim (Finset.notMem_empty i hi)))
    have h := hD d ((le_max_left D Dmarked).trans hd) Ω hfinite hpos t ht htT
      v.1 hdegree ∅ hb₀ v.2
    exact ⟨h.1, h.2.1⟩
  exact hDmarked d ((le_max_right D Dmarked).trans hd) Ω hfinite hpos t ht htT
    a us hN s hb H hl hcontrol

end HighDimensionalNeumannPolya
