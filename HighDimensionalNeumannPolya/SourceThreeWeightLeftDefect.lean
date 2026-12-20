module

public import HighDimensionalNeumannPolya.SourceUnitWeightedSquare

/-!
The actual three-weight left relative defect, with both complete
unit weights. The ordinary part has three literal word cancellations.
The remaining square term is the complete weighted position column.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem uniform_source_three_weight_ordinary_left_defect (ε : ℝ≥0) {T C : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (N : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ a x h f v : SupportedComplexSourceFactor ε t d,
            a.factor.degree ≤ N → x.factor.degree ≤ N → h.factor.degree ≤ N →
              f.factor.degree ≤ N → v.factor.degree ≤ N →
                a.factor.bound ≤ C → x.factor.bound ≤ C → h.factor.bound ≤ C →
                  f.factor.bound ≤ C → v.factor.bound ≤ C →
                    ∀ s : Finset (Fin d), ComplexPhysicalBandSupported s a.factor.value →
                      ∀ j : ℕ, j ≤ s.card →
                        let P := positionProjection Ω
                        let O := threeWeightNumerator P (a.symbol.operator volume)
                          (x.symbol.operator volume) (h.symbol.operator volume) 0
                        let ν := threeWeightReference (a.symbol.operator volume)
                          (x.symbol.operator volume) (h.symbol.operator volume)
                        let A := (1 + f.symbol.operator volume) * (O * P - P * ν) *
                          (1 + v.symbol.operator volume)
                        IsHilbertSchmidt A ∧ hilbertSchmidtNorm A ≤
                          Q * Real.exp (-sourceLayerWordRate ε * (j : ℝ)) *
                            Real.sqrt (relativeHeatMass Ω hfinite) := by
  obtain ⟨Q, hQ, D, h₀⟩ := uniform_source_unit_weighted_word_difference ε hT hC (3 * (N + 1)) 6
  refine ⟨3 * Q, by positivity, D, ?_⟩
  intro d hd Ω hfinite hpos t ht htT a x h f v ha hx hh hf hv haC hxC hhC hfC hvC s hsa j hj
  have hbound (ws : List (SourceWordPathFactor ε t d))
      (hw : ∀ b, SourceWordPathFactor.multiplier b ∈ ws → b = a ∨ b = x ∨ b = h) :
      ∀ b, SourceWordPathFactor.multiplier b ∈ ws → b.factor.bound ≤ C := by
    intro b hb
    rcases hw b hb with rfl | rfl | rfl
    · exact haC
    · exact hxC
    · exact hhC
  have h₁ := h₀ d hd Ω hfinite hpos t ht htT
    [.multiplier x, .projection, .multiplier a, .projection]
    [.projection, .multiplier x, .multiplier a]
    (by simp) (by simp)
    (by simp only [sourceWordLayerDegree]; omega) (by simp only [sourceWordLayerDegree]; omega)
    (hbound _ (by intro b hb; simp at hb; tauto))
    (hbound _ (by intro b hb; simp at hb; tauto)) (by simp) (by simp)
    (by simp only [sourceOriginalFreeProduct, mul_one])
    j s ⟨a, by simp, hsa, hj⟩ ⟨a, by simp, hsa, hj⟩
    f v (by omega) (by omega) hfC hvC
  have h₂ := h₀ d hd Ω hfinite hpos t ht htT
    [.multiplier a, .projection, .multiplier x, .projection]
    [.projection, .multiplier a, .multiplier x]
    (by simp) (by simp)
    (by simp only [sourceWordLayerDegree]; omega) (by simp only [sourceWordLayerDegree]; omega)
    (hbound _ (by intro b hb; simp at hb; tauto))
    (hbound _ (by intro b hb; simp at hb; tauto)) (by simp) (by simp)
    (by simp only [sourceOriginalFreeProduct, mul_one])
    j s ⟨a, by simp, hsa, hj⟩ ⟨a, by simp, hsa, hj⟩
    f v (by omega) (by omega) hfC hvC
  have h₃ := h₀ d hd Ω hfinite hpos t ht htT
    [.multiplier a, .projection, .multiplier h, .projection, .multiplier a, .projection]
    [.projection, .multiplier a, .multiplier h, .multiplier a]
    (by simp) (by simp)
    (by simp only [sourceWordLayerDegree]; omega) (by simp only [sourceWordLayerDegree]; omega)
    (hbound _ (by intro b hb; simp at hb; tauto))
    (hbound _ (by intro b hb; simp at hb; tauto)) (by simp) (by simp)
    (by simp only [sourceOriginalFreeProduct, mul_one])
    j s ⟨a, by simp, hsa, hj⟩ ⟨a, by simp, hsa, hj⟩
    f v (by omega) (by omega) hfC hvC
  let P := positionProjection Ω
  let U := a.symbol.operator volume
  let V := x.symbol.operator volume
  let K := h.symbol.operator volume
  let F := 1 + f.symbol.operator volume
  let H := 1 + v.symbol.operator volume
  have he : F * (threeWeightNumerator P U V K 0 * P - P * threeWeightReference U V K) * H =
      F * (V * (P * (U * P)) - P * (V * U)) * H +
        F * (U * (P * (V * P)) - P * (U * V)) * H -
          F * (U * (P * (K * (P * (U * P)))) - P * (U * (K * U))) * H := by
    simp only [threeWeightNumerator, threeWeightReference, mul_add, add_mul, mul_sub,
      sub_mul, add_zero, mul_assoc]
    abel
  dsimp only at h₁ h₂ h₃ ⊢
  simp only [sourceOriginalWord, mul_one] at h₁ h₂ h₃
  rw [he]
  refine ⟨(h₁.1.add h₂.1).sub h₃.1, ?_⟩
  apply (hilbertSchmidtNorm_sub_le (h₁.1.add h₂.1) h₃.1).trans
  apply (add_le_add (hilbertSchmidtNorm_add_le h₁.1 h₂.1) le_rfl).trans
  exact (add_le_add (add_le_add h₁.2 h₂.2) h₃.2).trans_eq (by ring)

def sourceThreeWeightNumerator (Ω : Opens (Point d)) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t : ℝ} (a x h : SupportedComplexSourceFactor ε t d) : FreeL2 d →L[ℂ] FreeL2 d :=
  threeWeightNumerator (positionProjection Ω) (a.symbol.operator volume)
    (x.symbol.operator volume) (h.symbol.operator volume)
      (complexSourcePositionOperator Ω hτ a.factor.smooth a.factor.smooth a.source a.source .square)

theorem uniform_source_three_weight_left_defect (ε : ℝ≥0) {T C : ℝ}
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
                          let A := (1 + f.symbol.operator volume) *
                            (sourceThreeWeightNumerator Ω hτ a x h * P - P * ν) *
                              (1 + v.symbol.operator volume)
                          IsHilbertSchmidt A ∧ hilbertSchmidtNorm A ≤
                            Q * Real.exp (-sourceColumnWordRate ε * (j : ℝ)) *
                              Real.sqrt (relativeHeatMass Ω hfinite) := by
  obtain ⟨QO, hQO, DO, ho⟩ :=
    uniform_source_three_weight_ordinary_left_defect ε hT (zero_le_one.trans hC) N
  obtain ⟨QS, hQS, DS, hDS, hs⟩ := uniform_complex_source_two_unit_square_column ε hT hC N
  refine ⟨QO + QS, add_nonneg hQO hQS, max DO DS, hDS.trans (le_max_right _ _), ?_⟩
  intro d hd Ω hfinite hpos t ht htT a x h f v ha hx hh hf hv haC hxC hhC hfC hvC
    s w hsa hsv j hj hjw τ hτ
  have hO := ho d ((le_max_left _ _).trans hd) Ω hfinite hpos t ht htT a x h f v
    ha hx hh hf hv haC hxC hhC hfC hvC s hsa j hj
  have hS := hs d ((le_max_right _ _).trans hd) Ω hfinite hpos t ht htT a a f v
    ha ha hf hv haC haC hfC hvC s s w hsa hsa hsv j (by simpa only [max_self] using hj) hjw τ hτ
  dsimp only at hO hS ⊢
  have he : sourceColumnWordRate ε ≤ sourceLayerWordRate ε := by
    unfold sourceColumnWordRate
    have hpos := sourcePositionWordRate_pos ε
    have hrate := sourcePositionWordRate_le_sourceLayerWordRate ε
    linarith only [hpos, hrate]
  have hOn := hO.2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (source_decay_mono (sourceColumnWordRate_pos ε).le he (le_refl j)) hQO)
        (Real.sqrt_nonneg _))
  have hsplit : (1 + f.symbol.operator volume) *
      (sourceThreeWeightNumerator Ω hτ a x h * positionProjection Ω -
        positionProjection Ω * threeWeightReference (a.symbol.operator volume)
          (x.symbol.operator volume) (h.symbol.operator volume)) * (1 + v.symbol.operator volume) =
      (1 + f.symbol.operator volume) *
        (threeWeightNumerator (positionProjection Ω) (a.symbol.operator volume)
          (x.symbol.operator volume) (h.symbol.operator volume) 0 * positionProjection Ω -
            positionProjection Ω * threeWeightReference (a.symbol.operator volume)
              (x.symbol.operator volume) (h.symbol.operator volume)) * (1 + v.symbol.operator volume) +
      (1 + f.symbol.operator volume) *
        complexSourcePositionOperator Ω hτ a.factor.smooth a.factor.smooth a.source a.source .square *
          positionProjection Ω * (1 + v.symbol.operator volume) := by
    simp only [sourceThreeWeightNumerator, threeWeightNumerator, mul_add, add_mul, mul_sub,
      sub_mul, add_zero, mul_assoc]
    abel
  rw [hsplit]
  exact ⟨hO.1.add hS.1, ((hilbertSchmidtNorm_add_le hO.1 hS.1).trans
    (add_le_add hOn hS.2)).trans_eq (by ring)⟩

end HighDimensionalNeumannPolya
