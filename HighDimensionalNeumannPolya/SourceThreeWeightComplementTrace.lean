module

public import HighDimensionalNeumannPolya.SourceThreeWeightTraceClass

/-!
The complete complementary linear trace. Its full-space trace and
position-corner trace have the same three classical products. All
operators are trace class before the two-compression identity is used.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem source_three_weight_corner_algebra
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P U V K S : H →L[ℂ] H) :
    P * threeWeightNumerator P U V K S * P =
      P * V * (P * U * P) + P * U * (P * V * P) -
        P * U * (P * K * (P * U * P)) + P * S * P := by
  simp only [threeWeightNumerator, mul_add, add_mul, mul_sub, sub_mul, mul_assoc]

theorem sourceThreeWeightNumerator_corner_trace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t : ℝ} (a x h : SupportedComplexSourceFactor ε t d) :
    operatorTrace (positionProjection Ω * sourceThreeWeightNumerator Ω hτ a x h *
      positionProjection Ω) =
      operatorTrace (sourceProjectionWord Ω [x, a]) +
        operatorTrace (sourceProjectionWord Ω [a, x]) -
          operatorTrace (sourceProjectionWord Ω [a, h, a]) +
            operatorTrace (positionProjection Ω *
              complexSourcePositionOperator Ω hτ
                a.factor.smooth a.factor.smooth a.source a.source .square) := by
  have h₁ := sourceProjectionWord_isTraceClass Ω hfinite [x, a] (by simp)
  have h₂ := sourceProjectionWord_isTraceClass Ω hfinite [a, x] (by simp)
  have h₃ := sourceProjectionWord_isTraceClass Ω hfinite [a, h, a] (by simp)
  have hS := (complexSourcePositionOperator_trace_zero Ω hfinite hτ
    a.factor.smooth a.factor.smooth a.source a.source .square).1
  have hPS : IsTraceClass (positionProjection Ω *
      complexSourcePositionOperator Ω hτ a.factor.smooth a.factor.smooth a.source a.source .square) :=
    hS.comp_left (positionProjection Ω)
  have hPPS : positionProjection Ω * (positionProjection Ω *
      complexSourcePositionOperator Ω hτ a.factor.smooth a.factor.smooth a.source a.source .square) =
        positionProjection Ω *
          complexSourcePositionOperator Ω hτ a.factor.smooth a.factor.smooth a.source a.source .square := by
    rw [← mul_assoc, positionProjection_idempotent]
  have hPSP : IsTraceClass (positionProjection Ω *
      complexSourcePositionOperator Ω hτ a.factor.smooth a.factor.smooth a.source a.source .square *
        positionProjection Ω) := hPS.comp_right (positionProjection Ω)
  unfold sourceThreeWeightNumerator
  rw [source_three_weight_corner_algebra]
  change operatorTrace (sourceProjectionWord Ω [x, a] + sourceProjectionWord Ω [a, x] -
    sourceProjectionWord Ω [a, h, a] + (positionProjection Ω *
      complexSourcePositionOperator Ω hτ a.factor.smooth a.factor.smooth a.source a.source .square) *
        positionProjection Ω) = _
  rw [operatorTrace_add ((h₁.add h₂).sub h₃) hPSP,
    operatorTrace_sub_traceClass (h₁.add h₂) h₃, operatorTrace_add h₁ h₂,
    operatorTrace_supported_right hPS hPPS]

theorem uniform_source_three_weight_complement_trace (ε : ℝ≥0) {T C : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (N : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ a x h : SupportedComplexSourceFactor ε t d,
            a.factor.degree ≤ N → x.factor.degree ≤ N → h.factor.degree ≤ N →
              a.factor.bound ≤ C → x.factor.bound ≤ C → h.factor.bound ≤ C →
                ∀ s : Finset (Fin d), ComplexPhysicalBandSupported s a.factor.value →
                  ∀ j : ℕ, j ≤ s.card → ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                    let A := positionComplement Ω * sourceThreeWeightNumerator Ω hτ a x h *
                      positionComplement Ω
                    IsTraceClass A ∧ ‖operatorTrace A‖ ≤
                      Q * Real.exp (-sourcePositionWordRate ε * (j : ℝ)) *
                        relativeHeatMass Ω hfinite := by
  let C' := C + 2 * C * C
  have hC' : 0 ≤ C' := by dsimp only [C']; positivity
  have hCC' : C ≤ C' := le_add_of_nonneg_right (by positivity)
  have h₂C : 2 * C * C ≤ C' := le_add_of_nonneg_left hC
  obtain ⟨QO, hQO, DO, ho⟩ :=
    uniform_source_cyclic_word_difference ε hT hC' (3 * (N + 1)) 3
  obtain ⟨QS, hQS, DS, hDS, hs⟩ :=
    uniform_complex_source_position_exponential ε hT N N .square
  refine ⟨3 * QO + C * C * QS, by positivity, max DO DS, hDS.trans (le_max_right _ _), ?_⟩
  intro d hd Ω hfinite hpos t ht htT a x h ha hx hh haC hxC hhC s hsa j hj τ hτ
  have hquad (b c : SupportedComplexSourceFactor ε t d)
      (hb : b.factor.bound ≤ C) (hc : c.factor.bound ≤ C) :
      (b.mul c).factor.bound ≤ C' :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num)) hc
      c.factor.bound_nonneg (by positivity)).trans h₂C
  have hbound (ws : List (SupportedComplexSourceFactor ε t d))
      (hw : ∀ b ∈ ws, b = a ∨ b = x ∨ b = h ∨ b = a.mul a ∨ b = a.mul x ∨ b = x.mul a) :
      ∀ b ∈ ws, b.factor.bound ≤ C' := by
    intro b hb
    rcases hw b hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact haC.trans hCC'
    · exact hxC.trans hCC'
    · exact hhC.trans hCC'
    · exact hquad a a haC haC
    · exact hquad a x haC hxC
    · exact hquad x a hxC haC
  have hxas : ComplexPhysicalBandSupported s (x.mul a).factor.value := by
    intro y hy
    change x.factor.value y * a.factor.value y = 0
    rw [hsa y hy, mul_zero]
  have h₁ := ho d ((le_max_left _ _).trans hd) Ω hfinite hpos t ht htT [a.mul x] [x, a]
    (by simp) (by simp)
    (by change a.factor.degree + x.factor.degree + 1 + 0 ≤ _; omega)
    (by simp only [sourceCyclicLayerDegree]; omega)
    (hbound _ (by intro b hb; simp at hb; tauto)) (hbound _ (by intro b hb; simp at hb; tauto))
    (by intro ξ; simp only [sourceScalarWord, List.map_cons, List.map_nil,
      complexSourceWordValue, mul_one]
        change a.factor.value _ * x.factor.value _ = x.factor.value _ * a.factor.value _
        exact mul_comm _ _) j s ⟨a.mul x, by simp, a.mul_band_left x hsa, hj⟩
      ⟨a, by simp, hsa, hj⟩
  have h₂ := ho d ((le_max_left _ _).trans hd) Ω hfinite hpos t ht htT [x.mul a] [a, x]
    (by simp) (by simp)
    (by change x.factor.degree + a.factor.degree + 1 + 0 ≤ _; omega)
    (by simp only [sourceCyclicLayerDegree]; omega)
    (hbound _ (by intro b hb; simp at hb; tauto)) (hbound _ (by intro b hb; simp at hb; tauto))
    (by intro ξ; simp only [sourceScalarWord, List.map_cons, List.map_nil,
      complexSourceWordValue, mul_one]
        change x.factor.value _ * a.factor.value _ = a.factor.value _ * x.factor.value _
        exact mul_comm _ _) j s ⟨x.mul a, by simp, hxas, hj⟩ ⟨a, by simp, hsa, hj⟩
  have h₃ := ho d ((le_max_left _ _).trans hd) Ω hfinite hpos t ht htT [h, a.mul a] [a, h, a]
    (by simp) (by simp)
    (by change h.factor.degree + 1 + (a.factor.degree + a.factor.degree + 1 + 0) ≤ _; omega)
    (by simp only [sourceCyclicLayerDegree]; omega)
    (hbound _ (by intro b hb; simp at hb; tauto)) (hbound _ (by intro b hb; simp at hb; tauto))
    (by intro ξ; simp only [sourceScalarWord, List.map_cons, List.map_nil,
      complexSourceWordValue, mul_one]
        change h.factor.value _ * (a.factor.value _ * a.factor.value _) =
          a.factor.value _ * (h.factor.value _ * a.factor.value _)
        ring) j s ⟨a.mul a, by simp, a.mul_band_left a hsa, hj⟩ ⟨a, by simp, hsa, hj⟩
  have hS := hs d ((le_max_right _ _).trans hd) Ω hfinite hpos t ht htT C C hC hC a a
    ha ha haC haC s s hsa hsa τ hτ
  have hT := sourceThreeWeightNumerator_isTraceClass Ω hfinite hτ a x h
  have htwo := operatorTrace_two_compressions hT (positionProjection_idempotent Ω)
  have htrace : operatorTrace (positionComplement Ω * sourceThreeWeightNumerator Ω hτ a x h *
      positionComplement Ω) =
      operatorTrace (sourceProjectionWord Ω [a.mul x] - sourceProjectionWord Ω [x, a]) +
        operatorTrace (sourceProjectionWord Ω [x.mul a] - sourceProjectionWord Ω [a, x]) -
          operatorTrace (sourceProjectionWord Ω [h, a.mul a] - sourceProjectionWord Ω [a, h, a]) -
            operatorTrace (positionProjection Ω * complexSourcePositionOperator Ω hτ
              a.factor.smooth a.factor.smooth a.source a.source .square) := by
    have he : operatorTrace (positionComplement Ω * sourceThreeWeightNumerator Ω hτ a x h *
        positionComplement Ω) =
        operatorTrace (sourceThreeWeightNumerator Ω hτ a x h) -
          operatorTrace (positionProjection Ω * sourceThreeWeightNumerator Ω hτ a x h *
            positionProjection Ω) := by
      rw [htwo]
      abel
    rw [he, sourceThreeWeightNumerator_trace Ω hfinite hτ a x h,
      sourceThreeWeightNumerator_corner_trace Ω hfinite hτ a x h,
      operatorTrace_sub_traceClass
        (sourceProjectionWord_isTraceClass Ω hfinite [a.mul x] (by simp))
        (sourceProjectionWord_isTraceClass Ω hfinite [x, a] (by simp)),
      operatorTrace_sub_traceClass
        (sourceProjectionWord_isTraceClass Ω hfinite [x.mul a] (by simp))
        (sourceProjectionWord_isTraceClass Ω hfinite [a, x] (by simp)),
      operatorTrace_sub_traceClass
        (sourceProjectionWord_isTraceClass Ω hfinite [h, a.mul a] (by simp))
        (sourceProjectionWord_isTraceClass Ω hfinite [a, h, a] (by simp))]
    abel
  have hB := relativeHeatMass_nonneg Ω hfinite hpos (hDS.trans ((le_max_right _ _).trans hd))
  have hmono := source_decay_mono (sourcePositionWordRate_pos ε).le
    (sourcePositionWordRate_le_sourceLayerWordRate ε) (le_refl j)
  have hOn (A : FreeL2 d →L[ℂ] FreeL2 d)
      (hA : ‖operatorTrace A‖ ≤ QO * Real.exp (-sourceLayerWordRate ε * (j : ℝ)) *
        relativeHeatMass Ω hfinite) :
      ‖operatorTrace A‖ ≤ QO * Real.exp (-sourcePositionWordRate ε * (j : ℝ)) *
        relativeHeatMass Ω hfinite :=
    hA.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono hQO) hB)
  have hSn := hS.2.2.2
  simp only [PositionKernelKind.amplitude, one_mul, max_self] at hSn
  have hSn' := hSn.trans (by
    calc
      _ = (C * C * QS) * Real.exp (-sourcePositionWordRate ε * (s.card : ℝ)) *
        relativeHeatMass Ω hfinite := by ring
      _ ≤ (C * C * QS) * Real.exp (-sourcePositionWordRate ε * (j : ℝ)) *
        relativeHeatMass Ω hfinite :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (source_decay_mono (sourcePositionWordRate_pos ε).le le_rfl hj) (by positivity)) hB)
  dsimp only at h₁ h₂ h₃ ⊢
  refine ⟨((hT.comp_left _).comp_right _), ?_⟩
  rw [htrace]
  exact ((norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans
      ((add_le_add (add_le_add (add_le_add (hOn _ h₁.2) (hOn _ h₂.2)) (hOn _ h₃.2))
        hSn').trans_eq (by ring))

end HighDimensionalNeumannPolya
