module

public import HighDimensionalNeumannPolya.SourceLeftUnitCancellation
public import HighDimensionalNeumannPolya.InsideLinearFactors

/-!
The complete weighted complementary columns of the actual source
three-weight numerator. Ordinary words cancel before the complement
is applied. The square term absorbs the left unit weight into its
actual endpoint, so no global norm of that weight enters the bound.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem uniform_source_three_weight_ordinary_reference_defect (ε : ℝ≥0) {T C : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (N : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ a x h f : SupportedComplexSourceFactor ε t d,
            a.factor.degree ≤ N → x.factor.degree ≤ N → h.factor.degree ≤ N →
              f.factor.degree ≤ N → a.factor.bound ≤ C → x.factor.bound ≤ C →
                h.factor.bound ≤ C → f.factor.bound ≤ C →
                  ∀ s : Finset (Fin d), ComplexPhysicalBandSupported s a.factor.value →
                    ∀ j : ℕ, j ≤ s.card →
                      let P := positionProjection Ω
                      let O := threeWeightNumerator P (a.symbol.operator volume)
                        (x.symbol.operator volume) (h.symbol.operator volume) 0
                      let ν := threeWeightReference (a.symbol.operator volume)
                        (x.symbol.operator volume) (h.symbol.operator volume)
                      let A := (1 + f.symbol.operator volume) * (O - ν * P)
                      IsHilbertSchmidt A ∧ hilbertSchmidtNorm A ≤
                        Q * Real.exp (-sourceLayerWordRate ε * (j : ℝ)) *
                          Real.sqrt (relativeHeatMass Ω hfinite) := by
  obtain ⟨Q, hQ, D, h₀⟩ := uniform_source_left_unit_word_difference ε hT hC (3 * (N + 1)) 5
  refine ⟨3 * Q, by positivity, D, ?_⟩
  intro d hd Ω hfinite hpos t ht htT a x h f ha hx hh hf haC hxC hhC hfC s hsa j hj
  have hbound (ws : List (SourceWordPathFactor ε t d))
      (hw : ∀ b, SourceWordPathFactor.multiplier b ∈ ws → b = a ∨ b = x ∨ b = h) :
      ∀ b, SourceWordPathFactor.multiplier b ∈ ws → b.factor.bound ≤ C := by
    intro b hb
    rcases hw b hb with rfl | rfl | rfl
    · exact haC
    · exact hxC
    · exact hhC
  have h₁ := h₀ d hd Ω hfinite hpos t ht htT
    [.multiplier x, .projection, .multiplier a]
    [.multiplier x, .multiplier a, .projection]
    (by simp) (by simp)
    (by simp only [sourceWordLayerDegree]; omega) (by simp only [sourceWordLayerDegree]; omega)
    (hbound _ (by intro b hb; simp at hb; tauto))
    (hbound _ (by intro b hb; simp at hb; tauto)) (by simp) (by simp)
    (by simp only [sourceOriginalFreeProduct, mul_one])
    j s ⟨a, by simp, hsa, hj⟩ ⟨a, by simp, hsa, hj⟩ f (by omega) hfC
  have h₂ := h₀ d hd Ω hfinite hpos t ht htT
    [.multiplier a, .projection, .multiplier x]
    [.multiplier a, .multiplier x, .projection]
    (by simp) (by simp)
    (by simp only [sourceWordLayerDegree]; omega) (by simp only [sourceWordLayerDegree]; omega)
    (hbound _ (by intro b hb; simp at hb; tauto))
    (hbound _ (by intro b hb; simp at hb; tauto)) (by simp) (by simp)
    (by simp only [sourceOriginalFreeProduct, mul_one])
    j s ⟨a, by simp, hsa, hj⟩ ⟨a, by simp, hsa, hj⟩ f (by omega) hfC
  have h₃ := h₀ d hd Ω hfinite hpos t ht htT
    [.multiplier a, .projection, .multiplier h, .projection, .multiplier a]
    [.multiplier a, .multiplier h, .multiplier a, .projection]
    (by simp) (by simp)
    (by simp only [sourceWordLayerDegree]; omega) (by simp only [sourceWordLayerDegree]; omega)
    (hbound _ (by intro b hb; simp at hb; tauto))
    (hbound _ (by intro b hb; simp at hb; tauto)) (by simp) (by simp)
    (by simp only [sourceOriginalFreeProduct, mul_one])
    j s ⟨a, by simp, hsa, hj⟩ ⟨a, by simp, hsa, hj⟩ f (by omega) hfC
  have he : (1 + f.symbol.operator volume) *
      (threeWeightNumerator (positionProjection Ω) (a.symbol.operator volume)
        (x.symbol.operator volume) (h.symbol.operator volume) 0 -
          threeWeightReference (a.symbol.operator volume) (x.symbol.operator volume)
            (h.symbol.operator volume) * positionProjection Ω) =
      (1 + f.symbol.operator volume) *
        (x.symbol.operator volume * (positionProjection Ω * a.symbol.operator volume) -
          x.symbol.operator volume * (a.symbol.operator volume * positionProjection Ω)) +
      (1 + f.symbol.operator volume) *
        (a.symbol.operator volume * (positionProjection Ω * x.symbol.operator volume) -
          a.symbol.operator volume * (x.symbol.operator volume * positionProjection Ω)) -
      (1 + f.symbol.operator volume) *
        (a.symbol.operator volume * (positionProjection Ω * (h.symbol.operator volume *
          (positionProjection Ω * a.symbol.operator volume))) -
            a.symbol.operator volume * (h.symbol.operator volume *
              (a.symbol.operator volume * positionProjection Ω))) := by
    simp only [threeWeightNumerator, threeWeightReference, add_zero, mul_add, add_mul,
      mul_sub, sub_mul, mul_assoc]
    abel
  dsimp only at h₁ h₂ h₃ ⊢
  simp only [sourceOriginalWord, mul_one] at h₁ h₂ h₃
  rw [he]
  refine ⟨(h₁.1.add h₂.1).sub h₃.1, ?_⟩
  exact ((hilbertSchmidtNorm_sub_le (h₁.1.add h₂.1) h₃.1).trans
    ((add_le_add (hilbertSchmidtNorm_add_le h₁.1 h₂.1) le_rfl).trans
      (add_le_add (add_le_add h₁.2 h₂.2) h₃.2))).trans_eq (by ring)

theorem uniform_source_three_weight_left_complement (ε : ℝ≥0) {T C : ℝ}
    (hT : 0 ≤ T) (hC : 1 ≤ C) (N : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ a x h f : SupportedComplexSourceFactor ε t d,
            a.factor.degree ≤ N → x.factor.degree ≤ N → h.factor.degree ≤ N →
              f.factor.degree ≤ N → a.factor.bound ≤ C → x.factor.bound ≤ C →
                h.factor.bound ≤ C → f.factor.bound ≤ C →
                  ∀ s : Finset (Fin d), ComplexPhysicalBandSupported s a.factor.value →
                    ∀ j : ℕ, j ≤ s.card → ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                      let A := (1 + f.symbol.operator volume) *
                        sourceThreeWeightNumerator Ω hτ a x h * positionComplement Ω
                      IsHilbertSchmidt A ∧ hilbertSchmidtNorm A ≤
                        Q * Real.exp (-sourceColumnWordRate ε * (j : ℝ)) *
                          Real.sqrt (relativeHeatMass Ω hfinite) := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  let C' := 2 * (1 + C) * C
  have hC' : 0 ≤ C' := by dsimp only [C']; positivity
  obtain ⟨QO, hQO, DO, ho⟩ :=
    uniform_source_three_weight_ordinary_reference_defect ε hT hC0 N
  obtain ⟨QS, hQS, DS, hDS, hs⟩ :=
    uniform_complex_source_position_exponential ε hT (2 * N) N .square
  refine ⟨QO + C' * C * QS, by positivity, max DO DS, hDS.trans (le_max_right _ _), ?_⟩
  intro d hd Ω hfinite hpos t ht htT a x h f ha hx hh hf haC hxC hhC hfC s hsa j hj τ hτ
  have hO := ho d ((le_max_left _ _).trans hd) Ω hfinite hpos t ht htT a x h f
    ha hx hh hf haC hxC hhC hfC s hsa j hj
  have hfa : (f.unitMul a).factor.degree ≤ 2 * N := by
    change f.factor.degree + a.factor.degree ≤ 2 * N
    omega
  have hfaC : (f.unitMul a).factor.bound ≤ C' := by
    change 2 * (1 + f.factor.bound) * a.factor.bound ≤ 2 * (1 + C) * C
    exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl hfC) (by norm_num))
      haC a.factor.bound_nonneg (by positivity)
  have hS := hs d ((le_max_right _ _).trans hd) Ω hfinite hpos t ht htT C' C hC' hC0
    (f.unitMul a) a hfa ha hfaC haC s s (f.unitMul_band a hsa) hsa τ hτ
  dsimp only at hO hS ⊢
  rw [complexSourcePosition_unitMul_left Ω hτ f a a] at hS
  have hrate : sourceColumnWordRate ε ≤ sourcePositionWordRate ε := by
    unfold sourceColumnWordRate
    have h := sourcePositionWordRate_pos ε
    linarith only [h]
  have hOn := hO.2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (source_decay_mono (sourceColumnWordRate_pos ε).le
        (hrate.trans (sourcePositionWordRate_le_sourceLayerWordRate ε)) (le_refl j)) hQO)
      (Real.sqrt_nonneg _))
  have hSn : hilbertSchmidtNorm ((1 + f.symbol.operator volume) *
      complexSourcePositionOperator Ω hτ a.factor.smooth a.factor.smooth a.source a.source .square) ≤
        C' * C * QS * Real.exp (-sourceColumnWordRate ε * (j : ℝ)) *
          Real.sqrt (relativeHeatMass Ω hfinite) := by
    apply hS.2.1.trans
    simp only [PositionKernelKind.amplitude, one_mul, max_self]
    calc
      _ = (C' * C * QS) * Real.exp (-sourcePositionWordRate ε * (s.card : ℝ)) *
        Real.sqrt (relativeHeatMass Ω hfinite) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (source_decay_mono (sourceColumnWordRate_pos ε).le hrate hj) (by positivity))
        (Real.sqrt_nonneg _)
  have hsplit : (1 + f.symbol.operator volume) * sourceThreeWeightNumerator Ω hτ a x h *
      positionComplement Ω =
      ((1 + f.symbol.operator volume) *
        (threeWeightNumerator (positionProjection Ω) (a.symbol.operator volume)
          (x.symbol.operator volume) (h.symbol.operator volume) 0 -
            threeWeightReference (a.symbol.operator volume) (x.symbol.operator volume)
              (h.symbol.operator volume) * positionProjection Ω) +
        (1 + f.symbol.operator volume) *
          complexSourcePositionOperator Ω hτ a.factor.smooth a.factor.smooth a.source a.source .square) *
            positionComplement Ω := by
    simp only [sourceThreeWeightNumerator, threeWeightNumerator, add_zero, add_mul, mul_add,
      sub_mul, mul_sub, mul_assoc, positionProjection_mul_complement, mul_zero, sub_zero]
  rw [hsplit]
  exact ⟨(hO.1.add hS.1).comp_right _, ((hilbertSchmidtNorm_mul_contraction_right
    (hO.1.add hS.1) (norm_positionComplement_le Ω)).trans
      ((hilbertSchmidtNorm_add_le hO.1 hS.1).trans (add_le_add hOn hSn))).trans_eq (by ring)⟩

theorem source_left_complement_adjoint_algebra
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F T Q : H →L[ℂ] H) :
    ((1 + F) * T * Q).adjoint = Q.adjoint * T.adjoint * (1 + F.adjoint) := by
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp, map_add,
    ContinuousLinearMap.adjoint_one, ContinuousLinearMap.comp_assoc]

theorem uniform_source_three_weight_right_complement (ε : ℝ≥0) {T C : ℝ}
    (hT : 0 ≤ T) (hC : 1 ≤ C) (N : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ a x h f : SupportedComplexSourceFactor ε t d,
            a.factor.degree ≤ N → x.factor.degree ≤ N → h.factor.degree ≤ N →
              f.factor.degree ≤ N → a.factor.bound ≤ C → x.factor.bound ≤ C →
                h.factor.bound ≤ C → f.factor.bound ≤ C →
                  ∀ s : Finset (Fin d), ComplexPhysicalBandSupported s a.factor.value →
                    ∀ j : ℕ, j ≤ s.card → ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                      let A := positionComplement Ω * sourceThreeWeightNumerator Ω hτ a x h *
                        (1 + f.symbol.operator volume)
                      IsHilbertSchmidt A ∧ hilbertSchmidtNorm A ≤
                        Q * Real.exp (-sourceColumnWordRate ε * (j : ℝ)) *
                          Real.sqrt (relativeHeatMass Ω hfinite) := by
  obtain ⟨Q, hQ, D, hD, h₀⟩ := uniform_source_three_weight_left_complement ε hT hC N
  refine ⟨Q, hQ, D, hD, ?_⟩
  intro d hd Ω hfinite hpos t ht htT a x h f ha hx hh hf haC hxC hhC hfC s hsa j hj τ hτ
  have hA := h₀ d hd Ω hfinite hpos t ht htT a.conjugate x.conjugate h.conjugate f.conjugate
    ha hx hh hf haC hxC hhC hfC s (a.conjugate_band hsa) j hj τ hτ
  have hnum : (sourceThreeWeightNumerator Ω hτ a.conjugate x.conjugate h.conjugate).adjoint =
      sourceThreeWeightNumerator Ω hτ a x h := by
    rw [← sourceThreeWeightNumerator_adjoint Ω hτ a x h, ContinuousLinearMap.adjoint_adjoint]
  have he : ((1 + f.conjugate.symbol.operator volume) *
      sourceThreeWeightNumerator Ω hτ a.conjugate x.conjugate h.conjugate *
        positionComplement Ω).adjoint =
      positionComplement Ω * sourceThreeWeightNumerator Ω hτ a x h *
        (1 + f.symbol.operator volume) := by
    rw [source_left_complement_adjoint_algebra]
    simp only [f.conjugate_operator, ContinuousLinearMap.adjoint_adjoint,
      (positionComplement_selfAdjoint Ω).adjoint_eq, hnum]
  dsimp only at hA ⊢
  refine ⟨he ▸ hA.1.adjoint, ?_⟩
  rw [← he, hilbertSchmidtNorm_adjoint]
  exact hA.2

end HighDimensionalNeumannPolya
