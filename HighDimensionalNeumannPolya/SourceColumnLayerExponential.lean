module

public import HighDimensionalNeumannPolya.SourceColumnScalarDecay

/-!
Uniform exponential decay for each actual three-layer square column.
The near case uses the endpoint Hilbert--Schmidt bound. The far case
chooses the heat time and discharges the heat replacement and
commutator estimates. No ideal or damping premises remain.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem complexSourcePosition_square_time_eq (Ω : Opens (Point d))
    {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ) {ε : ℝ≥0} {t : ℝ}
    (a b : SupportedComplexSourceFactor ε t d) :
    complexSourcePositionOperator Ω hτ a.factor.smooth b.factor.smooth a.source b.source .square =
      complexSourcePositionOperator Ω hσ a.factor.smooth b.factor.smooth a.source b.source .square :=
  rfl

theorem hilbertSchmidtNorm_position_column_le (Ω : Opens (Point d))
    {S : FreeL2 d →L[ℂ] FreeL2 d} (hS : IsHilbertSchmidt S)
    (v : FreeL2 d →L[ℂ] FreeL2 d) :
    IsHilbertSchmidt (S * positionProjection Ω * v) ∧
      hilbertSchmidtNorm (S * positionProjection Ω * v) ≤ ‖v‖ * hilbertSchmidtNorm S := by
  have hP := hS.comp_right (positionProjection Ω)
  have hn : hilbertSchmidtNorm (S * positionProjection Ω) ≤ hilbertSchmidtNorm S :=
    (hilbertSchmidtNorm_comp_right_le hS _).trans
      ((mul_le_mul_of_nonneg_right (norm_positionProjection_le Ω)
        (hilbertSchmidtNorm_nonneg S)).trans_eq (one_mul _))
  exact ⟨hP.comp_right v, (hilbertSchmidtNorm_comp_right_le hP v).trans
    (mul_le_mul_of_nonneg_left hn (norm_nonneg v))⟩

theorem uniform_complex_source_layer_column_exponential (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ C : ℝ, 0 ≤ C → ∀ a b v : SupportedComplexSourceFactor ε t d,
            a.factor.degree ≤ N → b.factor.degree ≤ N → v.factor.degree ≤ N →
              a.factor.bound ≤ C → b.factor.bound ≤ C → v.factor.bound ≤ C →
                ∀ s u w : Finset (Fin d), ComplexPhysicalBandSupported s a.factor.value →
                  ComplexPhysicalBandSupported u b.factor.value →
                    ComplexPhysicalBandSupported w v.factor.value → ∀ j m₁ m₂ n : ℕ,
                      j ≤ max s.card u.card → j ≤ w.card → ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                        let S := complexSourcePositionOperator Ω hτ
                          (a.layer m₁).factor.smooth (b.layer m₂).factor.smooth
                          (a.layer m₁).source (b.layer m₂).source .square
                        IsHilbertSchmidt (S * positionProjection Ω * (v.layer n).symbol.operator volume) ∧
                          hilbertSchmidtNorm
                            (S * positionProjection Ω * (v.layer n).symbol.operator volume) ≤
                              C ^ 3 * Q * Real.exp (-sourceColumnWordRate ε *
                                ((max (max m₁ m₂) n : ℕ) + (j : ℝ))) *
                                  Real.sqrt (relativeHeatMass Ω hfinite) := by
  let c := sourcePositionWordRate ε
  have hc : 0 < c := sourcePositionWordRate_pos ε
  obtain ⟨QS, hQS, DS, hDS, hs⟩ :=
    uniform_complex_source_layer_position_exponential ε hT N N .square
  obtain ⟨QE, QC, hQE, hQC, DF, hDF, hf⟩ :=
    uniform_complex_source_separated_column_heat_bound ε hT N
  obtain ⟨QN, hQN, hn⟩ := sourceColumn_near_scalar_decay hc N
  obtain ⟨QF, hQF, hfar⟩ := sourceColumn_far_scalar_decay hc hQE hQC N
  let Q := max (QS * QN) QF
  have hQ : 0 ≤ Q := (mul_nonneg hQS hQN).trans (le_max_left _ _)
  refine ⟨Q, hQ, max DS DF, hDS.trans (le_max_left _ _), ?_⟩
  intro d hd Ω hfinite hpos t ht htT C hC a b v ha hb hv haC hbC hvC
    s u w hsa hsb hsv j m₁ m₂ n hj hjw τ hτ
  have hdS : DS ≤ d := (le_max_left _ _).trans hd
  have hdF : DF ≤ d := (le_max_right _ _).trans hd
  have hd₂ : 2 ≤ d := (by omega : 2 ≤ DS).trans hdS
  dsimp only
  by_cases hnear : n ≤ 2 * max m₁ m₂ + 10
  · have hS := hs d hdS Ω hfinite hpos t ht htT C C hC hC a b ha hb haC hbC
      s u hsa hsb m₁ m₂ τ hτ
    have hcol := hilbertSchmidtNorm_position_column_le Ω hS.1 ((v.layer n).symbol.operator volume)
    have hvn := complexSourceLayer_norm_operator_le hd₂ v.source v.factor.smooth
      ((v.factor.control.mono_degree v.factor.bound_nonneg hv).mono_bound hvC) hC n
    have he : Real.exp (-c * ((max m₁ m₂ : ℕ) + (max s.card u.card : ℕ))) ≤
        Real.exp (-c * ((max m₁ m₂ : ℕ) + (j : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have hj' : (j : ℝ) ≤ (max s.card u.card : ℕ) := by exact_mod_cast hj
      nlinarith only [mul_nonneg hc.le (sub_nonneg.mpr hj')]
    have hSn : hilbertSchmidtNorm (complexSourcePositionOperator Ω hτ
        (a.layer m₁).factor.smooth (b.layer m₂).factor.smooth
        (a.layer m₁).source (b.layer m₂).source .square) ≤
          C * C * QS * Real.exp (-c * ((max m₁ m₂ : ℕ) + (j : ℝ))) *
            Real.sqrt (relativeHeatMass Ω hfinite) := by
      apply hS.2.1.trans
      simp only [PositionKernelKind.amplitude, one_mul]
      have h' := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ C * C * QS))
        (Real.sqrt_nonneg (relativeHeatMass Ω hfinite))
      convert h' using 1; ring
    refine ⟨hcol.1, hcol.2.trans ?_⟩
    apply (mul_le_mul hvn hSn (hilbertSchmidtNorm_nonneg _) (by positivity)).trans
    calc
      _ = (C ^ 3 * QS * Real.sqrt (relativeHeatMass Ω hfinite)) *
          (((n : ℝ) + 3) ^ N * Real.exp (-c * ((max m₁ m₂ : ℕ) + (j : ℝ)))) := by ring
      _ ≤ (C ^ 3 * QS * Real.sqrt (relativeHeatMass Ω hfinite)) *
          (QN * Real.exp (-(c / 8) * ((max (max m₁ m₂) n : ℕ) + (j : ℝ)))) :=
        mul_le_mul_of_nonneg_left (hn (max m₁ m₂) n j hnear) (by positivity)
      _ = C ^ 3 * (QS * QN) * Real.exp (-sourceColumnWordRate ε *
          ((max (max m₁ m₂) n : ℕ) + (j : ℝ))) * Real.sqrt (relativeHeatMass Ω hfinite) := by
        dsimp only [c, sourceColumnWordRate]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_left (QS * QN) QF) (by positivity))
          (Real.exp_pos _).le) (Real.sqrt_nonneg _)
  · have hm₁ : m₁ ≤ n := by have h := le_max_left m₁ m₂; omega
    have hm₂ : m₂ ≤ n := by have h := le_max_right m₁ m₂; omega
    have hsep : m₂ + 2 ≤ n := by have h := le_max_right m₁ m₂; omega
    let σ := sourceColumnHeatTime c n
    have hσ : 0 < σ := sourceColumnHeatTime_pos c n
    have h := hf d hdF Ω hfinite hpos t ht htT C hC a b v ha hb hv haC hbC hvC
      s u w hsa hsb hsv j m₁ m₂ n hj hjw hsep σ hσ
    have hr : sourceLayerWordRate ε = 2 * c := by
      dsimp only [sourceLayerWordRate, c, sourcePositionWordRate]
      ring
    dsimp only at h
    rw [← complexSourcePosition_square_time_eq Ω hτ hσ (a.layer m₁) (b.layer m₂)] at h
    refine ⟨h.1, h.2.trans ?_⟩
    rw [hr]
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hfar m₁ m₂ n j hm₁ hm₂) (pow_nonneg hC 3))
        (Real.sqrt_nonneg _)).trans
    rw [← mul_assoc]
    change C ^ 3 * QF * Real.exp (-sourceColumnWordRate ε *
      ((max (max m₁ m₂) n : ℕ) + (j : ℝ))) * Real.sqrt (relativeHeatMass Ω hfinite) ≤ _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right (QS * QN) QF) (by positivity))
        (Real.exp_pos _).le) (Real.sqrt_nonneg _)

end HighDimensionalNeumannPolya
