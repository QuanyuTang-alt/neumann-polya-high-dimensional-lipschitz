module

public import HighDimensionalNeumannPolya.SourceColumnSeparation

/-!
The actual separated square column is the sum of a heat replacement
error and a commutator term. Uniform bounds discharge both ideal
premises and retain the damping time before it is chosen as a function
of the column layer index.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem complexSourcePosition_column_heat_split (Ω : Opens (Point d))
    {τ : ℝ≥0} (hτ : 0 < τ) {ε : ℝ≥0} {t : ℝ}
    (a b v : SupportedComplexSourceFactor ε t d) (m₁ m₂ n : ℕ) :
    complexSourcePositionOperator Ω hτ (a.layer m₁).factor.smooth (b.layer m₂).factor.smooth
      (a.layer m₁).source (b.layer m₂).source .square *
        positionProjection Ω * (v.layer n).symbol.operator volume =
      complexSourcePositionOperator Ω hτ (a.layer m₁).factor.smooth (b.layer m₂).factor.smooth
        (a.layer m₁).source (b.layer m₂).source .error *
          positionProjection Ω * (v.layer n).symbol.operator volume +
      complexSourcePositionOperator Ω hτ (a.layer m₁).factor.smooth (b.layer m₂).factor.smooth
        (a.layer m₁).source (b.layer m₂).source .damped *
          positionProjection Ω * (v.layer n).symbol.operator volume := by
  simp only [complexSourcePositionOperator, sub_mul]
  abel

theorem complexSourcePosition_separated_column_bound (Ω : Opens (Point d))
    {τ : ℝ≥0} (hτ : 0 < τ) {ε : ℝ≥0} {t : ℝ}
    (a b v : SupportedComplexSourceFactor ε t d) (m₁ m₂ n : ℕ) (hsep : m₂ + 2 ≤ n)
    (hE : IsHilbertSchmidt (complexSourcePositionOperator Ω hτ
      (a.layer m₁).factor.smooth (b.layer m₂).factor.smooth
      (a.layer m₁).source (b.layer m₂).source .error))
    (hcomm : IsHilbertSchmidt (positionCommutator Ω (v.layer n).symbol)) :
    let S := complexSourcePositionOperator Ω hτ (a.layer m₁).factor.smooth
      (b.layer m₂).factor.smooth (a.layer m₁).source (b.layer m₂).source .square
    let E := complexSourcePositionOperator Ω hτ (a.layer m₁).factor.smooth
      (b.layer m₂).factor.smooth (a.layer m₁).source (b.layer m₂).source .error
    let A := complexSourcePositionOperator Ω hτ (a.layer m₁).factor.smooth
      (b.layer m₂).factor.smooth (a.layer m₁).source (b.layer m₂).source .damped
    IsHilbertSchmidt (S * positionProjection Ω * (v.layer n).symbol.operator volume) ∧
      hilbertSchmidtNorm (S * positionProjection Ω * (v.layer n).symbol.operator volume) ≤
        ‖(v.layer n).symbol.operator volume‖ * hilbertSchmidtNorm E +
          ‖A‖ * hilbertSchmidtNorm (positionCommutator Ω (v.layer n).symbol) := by
  dsimp only
  let E := complexSourcePositionOperator Ω hτ (a.layer m₁).factor.smooth
    (b.layer m₂).factor.smooth (a.layer m₁).source (b.layer m₂).source .error
  let A := complexSourcePositionOperator Ω hτ (a.layer m₁).factor.smooth
    (b.layer m₂).factor.smooth (a.layer m₁).source (b.layer m₂).source .damped
  have hE' : IsHilbertSchmidt (E * positionProjection Ω * (v.layer n).symbol.operator volume) :=
    (hE.comp_right (positionProjection Ω)).comp_right _
  have hEn : hilbertSchmidtNorm (E * positionProjection Ω) ≤ hilbertSchmidtNorm E :=
    (hilbertSchmidtNorm_comp_right_le hE (positionProjection Ω)).trans
      ((mul_le_mul_of_nonneg_right (norm_positionProjection_le Ω)
        (hilbertSchmidtNorm_nonneg E)).trans_eq (one_mul _))
  have hEn' : hilbertSchmidtNorm (E * positionProjection Ω * (v.layer n).symbol.operator volume) ≤
      ‖(v.layer n).symbol.operator volume‖ * hilbertSchmidtNorm E :=
    (hilbertSchmidtNorm_comp_right_le (hE.comp_right (positionProjection Ω)) _).trans
      (mul_le_mul_of_nonneg_left hEn (norm_nonneg _))
  have hAn : hilbertSchmidtNorm (A * positionProjection Ω * (v.layer n).symbol.operator volume) ≤
      ‖A‖ * hilbertSchmidtNorm (positionCommutator Ω (v.layer n).symbol) := by
    rw [complexSourcePosition_separated_damped_column Ω hτ a b v m₁ m₂ n hsep,
      hilbertSchmidtNorm_neg]
    exact hilbertSchmidtNorm_comp_left_le hcomm A
  have hA' : IsHilbertSchmidt (A * positionProjection Ω * (v.layer n).symbol.operator volume) := by
    rw [complexSourcePosition_separated_damped_column Ω hτ a b v m₁ m₂ n hsep]
    exact (hcomm.comp_left A).neg
  rw [complexSourcePosition_column_heat_split Ω hτ a b v m₁ m₂ n]
  exact ⟨hE'.add hA', (hilbertSchmidtNorm_add_le hE' hA').trans (add_le_add hEn' hAn)⟩

theorem uniform_complex_source_separated_column_heat_bound (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N : ℕ) :
    ∃ QE QC : ℝ, 0 ≤ QE ∧ 0 ≤ QC ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
          ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ C : ℝ, 0 ≤ C →
            ∀ a b v : SupportedComplexSourceFactor ε t d,
              a.factor.degree ≤ N → b.factor.degree ≤ N → v.factor.degree ≤ N →
                a.factor.bound ≤ C → b.factor.bound ≤ C → v.factor.bound ≤ C →
                  ∀ s u w : Finset (Fin d),
                    ComplexPhysicalBandSupported s a.factor.value →
                      ComplexPhysicalBandSupported u b.factor.value →
                        ComplexPhysicalBandSupported w v.factor.value →
                          ∀ j m₁ m₂ n : ℕ, j ≤ max s.card u.card → j ≤ w.card →
                            m₂ + 2 ≤ n → ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                              let S := complexSourcePositionOperator Ω hτ
                                (a.layer m₁).factor.smooth (b.layer m₂).factor.smooth
                                (a.layer m₁).source (b.layer m₂).source .square
                              IsHilbertSchmidt
                                (S * positionProjection Ω * (v.layer n).symbol.operator volume) ∧
                              hilbertSchmidtNorm
                                (S * positionProjection Ω * (v.layer n).symbol.operator volume) ≤
                                C ^ 3 * (QE * ((n : ℝ) + 3) ^ N * ((τ : ℝ) / 2) *
                                  Real.exp (-sourcePositionWordRate ε *
                                    ((max m₁ m₂ : ℕ) + (j : ℝ))) +
                                  2 * QC * ((m₁ : ℝ) + 3) ^ N * ((m₂ : ℝ) + 3) ^ N /
                                    (τ : ℝ) * Real.exp (-sourceLayerWordRate ε *
                                      ((n : ℝ) + (j : ℝ)))) * Real.sqrt (relativeHeatMass Ω hfinite) := by
  obtain ⟨QE, hQE, DE, hDE, he⟩ :=
    uniform_complex_source_layer_position_exponential ε hT N N .error
  obtain ⟨QC, hQC, DC, hc⟩ :=
    uniform_complex_source_layer_commutator_exponential ε hT N
  refine ⟨QE, QC, hQE, hQC, max DE DC, hDE.trans (le_max_left _ _), ?_⟩
  intro d hd Ω hfinite hpos t ht htT C hC a b v ha hb hv haC hbC hvC
    s u w hs hu hw j m₁ m₂ n hj hjw hsep τ hτ
  have hdE := (le_max_left DE DC).trans hd
  have hdC := (le_max_right DE DC).trans hd
  have hd₂ : 2 ≤ d := (by omega : 2 ≤ DE).trans hdE
  have hE := he d hdE Ω hfinite hpos t ht htT C C hC hC a b ha hb haC hbC
    s u hs hu m₁ m₂ τ hτ
  have hK := hc d hdC Ω hfinite hpos t ht htT C hC v hv hvC w hw n
  have h := complexSourcePosition_separated_column_bound Ω hτ a b v m₁ m₂ n hsep hE.1 hK.1
  have hvn := complexSourceLayer_norm_operator_le hd₂ v.source v.factor.smooth
    ((v.factor.control.mono_degree v.factor.bound_nonneg hv).mono_bound hvC) hC n
  have hAn := complexSourcePosition_damped_layer_norm_le Ω hτ hd₂ hC hC
    a b ha hb haC hbC m₁ m₂
  have hEj : Real.exp (-sourcePositionWordRate ε *
      ((max m₁ m₂ : ℕ) + (max s.card u.card : ℕ))) ≤
      Real.exp (-sourcePositionWordRate ε * ((max m₁ m₂ : ℕ) + (j : ℝ))) := by
    apply Real.exp_le_exp.mpr
    have hj' : (j : ℝ) ≤ (max s.card u.card : ℕ) := by exact_mod_cast hj
    nlinarith only [mul_nonneg (sourcePositionWordRate_pos ε).le (sub_nonneg.mpr hj')]
  have hKj : Real.exp (-sourceLayerWordRate ε * ((n : ℝ) + (w.card : ℝ))) ≤
      Real.exp (-sourceLayerWordRate ε * ((n : ℝ) + (j : ℝ))) := by
    apply Real.exp_le_exp.mpr
    have hj' : (j : ℝ) ≤ w.card := by exact_mod_cast hjw
    nlinarith only [mul_nonneg (sourceLayerWordRate_pos ε).le (sub_nonneg.mpr hj')]
  have hEn : hilbertSchmidtNorm (complexSourcePositionOperator Ω hτ
      (a.layer m₁).factor.smooth (b.layer m₂).factor.smooth
      (a.layer m₁).source (b.layer m₂).source .error) ≤
      ((τ : ℝ) / 2) * C * C * QE *
        Real.exp (-sourcePositionWordRate ε * ((max m₁ m₂ : ℕ) + (j : ℝ))) *
          Real.sqrt (relativeHeatMass Ω hfinite) := by
    apply hE.2.1.trans
    simp only [PositionKernelKind.amplitude]
    calc
      _ = (((τ : ℝ) / 2) * C * C * QE * Real.sqrt (relativeHeatMass Ω hfinite)) *
        Real.exp (-sourcePositionWordRate ε * ((max m₁ m₂ : ℕ) + (max s.card u.card : ℕ))) := by ring
      _ ≤ (((τ : ℝ) / 2) * C * C * QE * Real.sqrt (relativeHeatMass Ω hfinite)) *
        Real.exp (-sourcePositionWordRate ε * ((max m₁ m₂ : ℕ) + (j : ℝ))) :=
        mul_le_mul_of_nonneg_left hEj (by positivity)
      _ = _ := by ring
  have hKn : hilbertSchmidtNorm (positionCommutator Ω (v.layer n).symbol) ≤
      C * QC * Real.exp (-sourceLayerWordRate ε * ((n : ℝ) + (j : ℝ))) *
        Real.sqrt (relativeHeatMass Ω hfinite) :=
    hK.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hKj (by positivity)) (Real.sqrt_nonneg _))
  dsimp only
  refine ⟨h.1, h.2.trans ?_⟩
  apply (add_le_add
    (mul_le_mul hvn hEn (hilbertSchmidtNorm_nonneg _) (by positivity))
    (mul_le_mul hAn hKn (hilbertSchmidtNorm_nonneg _) (by positivity))).trans_eq
  ring

end HighDimensionalNeumannPolya
