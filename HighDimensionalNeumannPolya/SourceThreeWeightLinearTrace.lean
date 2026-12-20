module

public import HighDimensionalNeumannPolya.SourceUnitWeightedPositionTrace

/-!
The first complete linear trace in the original finite-product
estimates. Its ordinary classical terms cancel exactly, and the
complete weighted square term uses the entire complementary word.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem source_three_weight_linear_square_split
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P U V K S F : H →L[ℂ] H) :
    F * P * (threeWeightNumerator P U V K S * P - P * threeWeightReference U V K) * F * P =
      F * P * (threeWeightNumerator P U V K 0 * P - P * threeWeightReference U V K) * F * P +
        F * P * S * P * F * P := by
  simp only [threeWeightNumerator, add_zero, mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
  abel

theorem uniform_source_three_weight_linear_trace (ε : ℝ≥0) {T C : ℝ}
    (hT : 0 ≤ T) (hC : 1 ≤ C) (N : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ a x h v : SupportedComplexSourceFactor ε t d,
            a.factor.degree ≤ N → x.factor.degree ≤ N → h.factor.degree ≤ N →
              v.factor.degree ≤ N → a.factor.bound ≤ C → x.factor.bound ≤ C →
                h.factor.bound ≤ C → v.factor.bound ≤ C →
                  ∀ s : Finset (Fin d), ComplexPhysicalBandSupported s a.factor.value →
                    ∀ j : ℕ, j ≤ s.card → ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                      let P := positionProjection Ω
                      let H := 1 + v.symbol.operator volume
                      let ν := threeWeightReference (a.symbol.operator volume)
                        (x.symbol.operator volume) (h.symbol.operator volume)
                      let A := H * P * (sourceThreeWeightNumerator Ω hτ a x h * P - P * ν) * H * P
                      IsTraceClass A ∧ ‖operatorTrace A‖ ≤
                        Q * Real.exp (-sourcePositionWordRate ε * (j : ℝ)) *
                          relativeHeatMass Ω hfinite := by
  obtain ⟨QO, hQO, DO, ho⟩ :=
    uniform_source_three_weight_ordinary_linear ε hT (zero_le_one.trans hC) N
  obtain ⟨QS, hQS, DS, hDS, hs⟩ :=
    uniform_complex_source_unit_weighted_position_trace ε hT hC N
  refine ⟨QO + QS, add_nonneg hQO hQS, max DO DS, hDS.trans (le_max_right _ _), ?_⟩
  intro d hd Ω hfinite hpos t ht htT a x h v ha hx hh hv haC hxC hhC hvC s hsa j hj τ hτ
  have hO := ho d ((le_max_left _ _).trans hd) Ω hfinite hpos t ht htT a x h v
    ha hx hh hv haC hxC hhC hvC s hsa j hj
  have hS := hs d ((le_max_right _ _).trans hd) Ω hfinite hpos t ht htT a a v
    ha ha hv haC haC hvC s hsa j hj τ hτ
  have hOn := hO.2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (source_decay_mono (sourcePositionWordRate_pos ε).le
        (sourcePositionWordRate_le_sourceLayerWordRate ε) (le_refl j)) hQO)
      (relativeHeatMass_nonneg Ω hfinite hpos (hDS.trans ((le_max_right _ _).trans hd))))
  dsimp only at hO hS ⊢
  unfold sourceThreeWeightNumerator
  rw [source_three_weight_linear_square_split]
  refine ⟨hO.1.add hS.1, ?_⟩
  rw [operatorTrace_add hO.1 hS.1]
  exact ((norm_add_le _ _).trans (add_le_add hOn hS.2)).trans_eq (by ring)

end HighDimensionalNeumannPolya
