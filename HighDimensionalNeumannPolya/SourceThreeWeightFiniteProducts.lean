module

public import HighDimensionalNeumannPolya.SourceThreeWeightComplementTrace

/-!
The six complete actual source estimates are assembled with one
dimension threshold and one constant. All source factors, domains,
energies, angular sets and positive heat times follow that threshold.
The literal analytic parameter families still require their proved
polynomial source controls before this theorem can be specialized.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem sourceColumnWordRate_le_sourcePositionWordRate (ε : ℝ≥0) :
    sourceColumnWordRate ε ≤ sourcePositionWordRate ε := by
  unfold sourceColumnWordRate
  have h := sourcePositionWordRate_pos ε
  linarith only [h]

set_option maxHeartbeats 600000 in
theorem uniform_source_three_weight_finite_products (ε : ℝ≥0) {T C : ℝ}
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
                          let Pc := positionComplement Ω
                          let F := 1 + f.symbol.operator volume
                          let H := 1 + v.symbol.operator volume
                          let A := sourceThreeWeightNumerator Ω hτ a x h
                          let ν := threeWeightReference (a.symbol.operator volume)
                            (x.symbol.operator volume) (h.symbol.operator volume)
                          let Y := A * P - P * ν
                          let Yflat := P * A - ν * P
                          IsHilbertSchmidt (F * Y * H) ∧
                            IsHilbertSchmidt (H * Yflat * F) ∧
                            IsHilbertSchmidt (F * A * Pc) ∧
                            IsHilbertSchmidt (Pc * A * F) ∧
                            IsTraceClass (H * P * Y * H * P) ∧
                            IsTraceClass (Pc * A * Pc) ∧
                            hilbertSchmidtNorm (F * Y * H) +
                              hilbertSchmidtNorm (H * Yflat * F) +
                              hilbertSchmidtNorm (F * A * Pc) +
                              hilbertSchmidtNorm (Pc * A * F) ≤
                                Q * Real.exp (-sourceColumnWordRate ε * (j : ℝ)) *
                                  Real.sqrt (relativeHeatMass Ω hfinite) ∧
                            ‖operatorTrace (H * P * Y * H * P)‖ +
                              ‖operatorTrace (Pc * A * Pc)‖ ≤
                                Q * Real.exp (-sourceColumnWordRate ε * (j : ℝ)) *
                                  relativeHeatMass Ω hfinite := by
  obtain ⟨QL, hQL, DL, hDL, hL⟩ := uniform_source_three_weight_left_defect ε hT hC N
  obtain ⟨QR, hQR, DR, _, hR⟩ := uniform_source_three_weight_right_defect ε hT hC N
  obtain ⟨QCL, hQCL, DCL, _, hCL⟩ := uniform_source_three_weight_left_complement ε hT hC N
  obtain ⟨QCR, hQCR, DCR, _, hCR⟩ := uniform_source_three_weight_right_complement ε hT hC N
  obtain ⟨QTL, hQTL, DTL, _, hTL⟩ := uniform_source_three_weight_linear_trace ε hT hC N
  obtain ⟨QTC, hQTC, DTC, _, hTC⟩ :=
    uniform_source_three_weight_complement_trace ε hT (zero_le_one.trans hC) N
  let QHS := QL + QR + QCL + QCR
  let QT := QTL + QTC
  have hQHS : 0 ≤ QHS := by dsimp only [QHS]; positivity
  have hQT : 0 ≤ QT := add_nonneg hQTL hQTC
  let D := max DL (max DR (max DCL (max DCR (max DTL DTC))))
  refine ⟨max QHS QT, hQHS.trans (le_max_left _ _), D, hDL.trans (le_max_left _ _), ?_⟩
  intro d hd Ω hfinite hpos t ht htT a x h f v ha hx hh hf hv haC hxC hhC hfC hvC
    s w hsa hsv j hj hjw τ hτ
  have hdL : DL ≤ d := by dsimp only [D] at hd; omega
  have hdR : DR ≤ d := by dsimp only [D] at hd; omega
  have hdCL : DCL ≤ d := by dsimp only [D] at hd; omega
  have hdCR : DCR ≤ d := by dsimp only [D] at hd; omega
  have hdTL : DTL ≤ d := by dsimp only [D] at hd; omega
  have hdTC : DTC ≤ d := by dsimp only [D] at hd; omega
  have hl := hL d hdL Ω hfinite hpos t ht htT a x h f v ha hx hh hf hv
    haC hxC hhC hfC hvC s w hsa hsv j hj hjw τ hτ
  have hr := hR d hdR Ω hfinite hpos t ht htT a x h f v ha hx hh hf hv
    haC hxC hhC hfC hvC s w hsa hsv j hj hjw τ hτ
  have hcl := hCL d hdCL Ω hfinite hpos t ht htT a x h f ha hx hh hf haC hxC hhC hfC
    s hsa j hj τ hτ
  have hcr := hCR d hdCR Ω hfinite hpos t ht htT a x h f ha hx hh hf haC hxC hhC hfC
    s hsa j hj τ hτ
  have htl := hTL d hdTL Ω hfinite hpos t ht htT a x h v ha hx hh hv haC hxC hhC hvC
    s hsa j hj τ hτ
  have htc := hTC d hdTC Ω hfinite hpos t ht htT a x h ha hx hh haC hxC hhC
    s hsa j hj τ hτ
  have hB := relativeHeatMass_nonneg Ω hfinite hpos (hDL.trans hdL)
  have hdecay := source_decay_mono (sourceColumnWordRate_pos ε).le
    (sourceColumnWordRate_le_sourcePositionWordRate ε) (le_refl j)
  have htln := htl.2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hdecay hQTL) hB)
  have htcn := htc.2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hdecay hQTC) hB)
  dsimp only at hl hr hcl hcr htl htc ⊢
  refine ⟨hl.1, hr.1, hcl.1, hcr.1, htl.1, htc.1, ?_, ?_⟩
  · apply (add_le_add (add_le_add (add_le_add hl.2 hr.2) hcl.2) hcr.2).trans
    calc
      _ = QHS * Real.exp (-sourceColumnWordRate ε * (j : ℝ)) *
        Real.sqrt (relativeHeatMass Ω hfinite) := by dsimp only [QHS]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le) (Real.sqrt_nonneg _)
  · apply (add_le_add htln htcn).trans
    calc
      _ = QT * Real.exp (-sourceColumnWordRate ε * (j : ℝ)) *
        relativeHeatMass Ω hfinite := by dsimp only [QT]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le) hB

end HighDimensionalNeumannPolya
