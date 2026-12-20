module

public import HighDimensionalNeumannPolya.SourceThreeWeightLeftDefect

/-!
The reverse relative defect is obtained by conjugating every actual
source function and taking the adjoint. This does not identify the two
defects by an adjoint at a nonreal parameter.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

section Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem source_threeWeightReference_adjoint_algebra (U V K : H →L[ℂ] H) :
    (threeWeightReference U V K).adjoint =
      threeWeightReference U.adjoint V.adjoint K.adjoint := by
  simp only [threeWeightReference, map_add, map_sub, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]
  abel

theorem source_threeWeightNumerator_adjoint_algebra (P U V K L : H →L[ℂ] H)
    (hP : IsSelfAdjoint P) :
    (threeWeightNumerator P U V K L).adjoint =
      threeWeightNumerator P U.adjoint V.adjoint K.adjoint L.adjoint := by
  simp only [threeWeightNumerator, map_add, map_sub, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.adjoint_comp, hP.adjoint_eq, ContinuousLinearMap.comp_assoc]
  abel

theorem source_unit_weighted_defect_adjoint_algebra (P T ν F V : H →L[ℂ] H) :
    ((1 + F) * (T * P - P * ν) * (1 + V)).adjoint =
      (1 + V.adjoint) * (P.adjoint * T.adjoint - ν.adjoint * P.adjoint) * (1 + F.adjoint) := by
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp, map_add, map_sub,
    ContinuousLinearMap.adjoint_one, ContinuousLinearMap.comp_assoc]

end Algebra

theorem sourceThreeWeightReference_adjoint {ε : ℝ≥0} {t : ℝ}
    (a x h : SupportedComplexSourceFactor ε t d) :
    (threeWeightReference (a.symbol.operator volume) (x.symbol.operator volume)
      (h.symbol.operator volume)).adjoint =
        threeWeightReference (a.conjugate.symbol.operator volume)
          (x.conjugate.symbol.operator volume) (h.conjugate.symbol.operator volume) := by
  rw [source_threeWeightReference_adjoint_algebra, ← a.conjugate_operator,
    ← x.conjugate_operator, ← h.conjugate_operator]

theorem sourceThreeWeightNumerator_adjoint (Ω : Opens (Point d))
    {τ : ℝ≥0} (hτ : 0 < τ) {ε : ℝ≥0} {t : ℝ}
    (a x h : SupportedComplexSourceFactor ε t d) :
    (sourceThreeWeightNumerator Ω hτ a x h).adjoint =
      sourceThreeWeightNumerator Ω hτ a.conjugate x.conjugate h.conjugate := by
  unfold sourceThreeWeightNumerator
  rw [source_threeWeightNumerator_adjoint_algebra _ _ _ _ _ (positionProjection_selfAdjoint Ω),
    ← a.conjugate_operator, ← x.conjugate_operator, ← h.conjugate_operator,
    complexSourcePosition_square_adjoint Ω hτ a a]

theorem uniform_source_three_weight_right_defect (ε : ℝ≥0) {T C : ℝ}
    (hT : 0 ≤ T) (hC : 1 ≤ C) (N : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ a x h f v : SupportedComplexSourceFactor ε t d,
            a.factor.degree ≤ N → x.factor.degree ≤ N → h.factor.degree ≤ N →
              f.factor.degree ≤ N → v.factor.degree ≤ N →
                a.factor.bound ≤ C → x.factor.bound ≤ C → h.factor.bound ≤ C →
                  f.factor.bound ≤ C → v.factor.bound ≤ C →
                    ∀ s w : Finset (Fin d), ComplexPhysicalBandSupported s a.factor.value →
                      ComplexPhysicalBandSupported w v.factor.value →
                        ∀ j : ℕ, j ≤ s.card → j ≤ w.card → ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                          let P := positionProjection Ω
                          let ν := threeWeightReference (a.symbol.operator volume)
                            (x.symbol.operator volume) (h.symbol.operator volume)
                          let A := (1 + v.symbol.operator volume) *
                            (P * sourceThreeWeightNumerator Ω hτ a x h - ν * P) *
                              (1 + f.symbol.operator volume)
                          IsHilbertSchmidt A ∧ hilbertSchmidtNorm A ≤
                            Q * Real.exp (-sourceColumnWordRate ε * (j : ℝ)) *
                              Real.sqrt (relativeHeatMass Ω hfinite) := by
  obtain ⟨Q, hQ, D, hD, h₀⟩ := uniform_source_three_weight_left_defect ε hT hC N
  refine ⟨Q, hQ, D, hD, ?_⟩
  intro d hd Ω hfinite hpos t ht htT a x h f v ha hx hh hf hv haC hxC hhC hfC hvC
    s w hsa hsv j hj hjw τ hτ
  have hA := h₀ d hd Ω hfinite hpos t ht htT a.conjugate x.conjugate h.conjugate
    f.conjugate v.conjugate ha hx hh hf hv haC hxC hhC hfC hvC s w
      (a.conjugate_band hsa) (v.conjugate_band hsv) j hj hjw τ hτ
  have hnum : (sourceThreeWeightNumerator Ω hτ a.conjugate x.conjugate h.conjugate).adjoint =
      sourceThreeWeightNumerator Ω hτ a x h := by
    rw [← sourceThreeWeightNumerator_adjoint Ω hτ a x h, ContinuousLinearMap.adjoint_adjoint]
  have href : (threeWeightReference (a.conjugate.symbol.operator volume)
      (x.conjugate.symbol.operator volume) (h.conjugate.symbol.operator volume)).adjoint =
        threeWeightReference (a.symbol.operator volume) (x.symbol.operator volume)
          (h.symbol.operator volume) := by
    rw [← sourceThreeWeightReference_adjoint a x h, ContinuousLinearMap.adjoint_adjoint]
  have he : ((1 + f.conjugate.symbol.operator volume) *
      (sourceThreeWeightNumerator Ω hτ a.conjugate x.conjugate h.conjugate * positionProjection Ω -
        positionProjection Ω * threeWeightReference (a.conjugate.symbol.operator volume)
          (x.conjugate.symbol.operator volume) (h.conjugate.symbol.operator volume)) *
            (1 + v.conjugate.symbol.operator volume)).adjoint =
      (1 + v.symbol.operator volume) *
        (positionProjection Ω * sourceThreeWeightNumerator Ω hτ a x h -
          threeWeightReference (a.symbol.operator volume) (x.symbol.operator volume)
            (h.symbol.operator volume) * positionProjection Ω) * (1 + f.symbol.operator volume) := by
    rw [source_unit_weighted_defect_adjoint_algebra]
    simp only [f.conjugate_operator, v.conjugate_operator,
      ContinuousLinearMap.adjoint_adjoint, (positionProjection_selfAdjoint Ω).adjoint_eq,
      hnum, href]
  dsimp only at hA ⊢
  refine ⟨he ▸ hA.1.adjoint, ?_⟩
  rw [← he, hilbertSchmidtNorm_adjoint]
  exact hA.2

end HighDimensionalNeumannPolya
