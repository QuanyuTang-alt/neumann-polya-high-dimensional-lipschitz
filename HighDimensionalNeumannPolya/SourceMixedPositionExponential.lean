module

public import HighDimensionalNeumannPolya.SourceMixedPositionPreparation

/-!
Uniform mixed traces of the actual position sandwiches and the entire
complementary original word. All three Hilbert--Schmidt premises in the
structural splitting are discharged here. An angular restriction on
either endpoint or anywhere in the complement yields the same decay.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem sourcePositionWordRate_le_sourceLayerWordRate (ε : ℝ≥0) :
    sourcePositionWordRate ε ≤ sourceLayerWordRate ε := by
  unfold sourcePositionWordRate sourceLayerWordRate
  have h := fullWeightExponent_pos ε
  linarith only [h]

theorem source_decay_mono {c a : ℝ} (hc : 0 ≤ c) (hca : c ≤ a)
    {j q : ℕ} (hjq : j ≤ q) :
    Real.exp (-a * (q : ℝ)) ≤ Real.exp (-c * (j : ℝ)) := by
  apply Real.exp_le_exp.mpr
  have hjq' : (j : ℝ) ≤ q := by exact_mod_cast hjq
  have h₁ := mul_le_mul_of_nonneg_left hjq' hc
  have h₂ := mul_le_mul_of_nonneg_right hca (Nat.cast_nonneg q)
  linarith only [h₁, h₂]

theorem uniform_complex_source_position_mixed_exponential (ε : ℝ≥0) {T C : ℝ}
    (hT : 0 ≤ T) (hC : 1 ≤ C) (N L : ℕ) (k : PositionKernelKind) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ a b : SupportedComplexSourceFactor ε t d,
            a.factor.degree ≤ N → b.factor.degree ≤ N →
              a.factor.bound ≤ C → b.factor.bound ≤ C →
                ∀ us : List (SourceWordPathFactor ε t d), us.length ≤ L →
                  sourceWordLayerDegree us ≤ N →
                    (∀ v, SourceWordPathFactor.multiplier v ∈ us → v.factor.bound ≤ C) →
                      SourceWordPathFactor.projection ∈ us → ∀ j : ℕ,
                        ∀ s : Finset (Fin d), j ≤ s.card →
                          (ComplexPhysicalBandSupported s a.factor.value ∨
                            ComplexPhysicalBandSupported s b.factor.value ∨
                              ∃ v, SourceWordPathFactor.multiplier v ∈ us ∧
                                ComplexPhysicalBandSupported s v.factor.value) →
                                  ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                                    let S := complexSourcePositionOperator Ω hτ
                                      a.factor.smooth b.factor.smooth a.source b.source k
                                    IsTraceClass (S * sourceOriginalWord (positionProjection Ω) us) ∧
                                      ‖operatorTrace (S * sourceOriginalWord (positionProjection Ω) us)‖ ≤
                                        k.amplitude τ * Q *
                                          Real.exp (-sourcePositionWordRate ε * (j : ℝ)) *
                                            relativeHeatMass Ω hfinite := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  obtain ⟨QS, hQS, DS, hDS, hs⟩ :=
    uniform_complex_source_position_exponential ε hT N N k
  obtain ⟨QI, hQI, DI, _, hi⟩ :=
    uniform_complex_source_position_exponential ε hT N (2 * N) k
  obtain ⟨QU, hQU, DU, hu⟩ := uniform_source_original_word_unmarked ε hT hC0 N L
  obtain ⟨QA, hQA, DA, hα⟩ := uniform_source_original_word_exponential ε hT hC0 N L
  let D := max DS (max DI (max DU DA))
  let Cb := (2 * C) ^ (L + 1)
  have hCb : 0 ≤ Cb := by positivity
  let QE := max QU QA
  have hQE : 0 ≤ QE := hQU.trans (le_max_left _ _)
  let Q := C * Cb * QI + C * C * QS * QE
  have hQ : 0 ≤ Q := by positivity
  let c := sourcePositionWordRate ε
  have hc : 0 ≤ c := (sourcePositionWordRate_pos ε).le
  refine ⟨Q, hQ, D, hDS.trans (le_max_left _ _), ?_⟩
  intro d hd Ω hfinite hpos t ht htT a b ha hb haC hbC us hlen hdegree hv hp j s hj hang τ hτ
  have hdS : DS ≤ d := (le_max_left _ _).trans hd
  have hdI : DI ≤ d := ((le_max_left _ _).trans (le_max_right _ _)).trans hd
  have hdU : DU ≤ d := ((le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))).trans hd
  have hdA : DA ≤ d := ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))).trans hd
  have hB := relativeHeatMass_nonneg Ω hfinite hpos (hDS.trans hdS)
  let S := complexSourcePositionOperator Ω hτ a.factor.smooth b.factor.smooth a.source b.source k
  let b' := sourceOriginalRightEndpoint b us
  have hb' : b'.factor.degree ≤ 2 * N :=
    (sourceOriginalRightEndpoint_degree_le b us).trans (by omega)
  have hb'C : b'.factor.bound ≤ Cb :=
    sourceOriginalRightEndpoint_bound_le hC b hbC us hv L hlen
  have hS := hs d hdS Ω hfinite hpos t ht htT C C hC0 hC0 a b ha hb haC hbC ∅ ∅
    (complexPhysicalBandSupported_empty _) (complexPhysicalBandSupported_empty _) τ hτ
  have hE := hu d hdU Ω hfinite hpos t ht htT us hlen hdegree hv hp
  have hEn : hilbertSchmidtNorm (sourceOriginalRightDefect Ω us) ≤
      QE * Real.sqrt (relativeHeatMass Ω hfinite) :=
    hE.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  obtain ⟨l, r, hl, hr, hj'⟩ :
      ∃ l r : Finset (Fin d), ComplexPhysicalBandSupported l a.factor.value ∧
        ComplexPhysicalBandSupported r b'.factor.value ∧ j ≤ max l.card r.card := by
    rcases hang with ha' | hb' | ⟨v, hv', hvs⟩
    · exact ⟨s, ∅, ha', complexPhysicalBandSupported_empty _, hj.trans (le_max_left _ _)⟩
    · exact ⟨∅, s, complexPhysicalBandSupported_empty _,
        sourceOriginalRightEndpoint_band_right b us s hb', hj.trans (le_max_right _ _)⟩
    · exact ⟨∅, s, complexPhysicalBandSupported_empty _,
        sourceOriginalRightEndpoint_band b us s hv' hvs, hj.trans (le_max_right _ _)⟩
  have hI := hi d hdI Ω hfinite hpos t ht htT C Cb hC0 hCb a b'
    ha hb' haC hb'C l r hl hr τ hτ
  have hpair := complexSourcePosition_projection_trace Ω hfinite hτ
    a.factor.smooth b'.factor.smooth a.source b'.source k hI.1
  have hmix := complexSourcePosition_mixed_trace Ω hfinite hτ a b us k hS.1 hE.1 hI.1
  let I := ∫ z : Point d × Point d, ⟪positionKernel Ω z.1 z.2,
    complexSourcePositionKernel Ω τ a.factor.value b'.factor.value k z.1 z.2⟫_ℂ ∂volume.prod volume
  have hIn : ‖I‖ ≤
      k.amplitude τ * (C * Cb * QI) * Real.exp (-c * (j : ℝ)) * relativeHeatMass Ω hfinite := by
    dsimp only [I]
    rw [← hpair.2.2]
    apply hI.2.2.2.trans
    have hexp := source_decay_mono hc le_rfl hj'
    calc
      _ = (k.amplitude τ * C * Cb * QI * relativeHeatMass Ω hfinite) *
        Real.exp (-c * (max l.card r.card : ℕ)) := by ring
      _ ≤ (k.amplitude τ * C * Cb * QI * relativeHeatMass Ω hfinite) *
        Real.exp (-c * (j : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp (by have h := k.amplitude_nonneg τ; positivity)
      _ = _ := by ring
  have herr : hilbertSchmidtNorm S * hilbertSchmidtNorm (sourceOriginalRightDefect Ω us) ≤
      k.amplitude τ * (C * C * QS * QE) * Real.exp (-c * (j : ℝ)) *
        relativeHeatMass Ω hfinite := by
    classical
    by_cases he : ∃ v, SourceWordPathFactor.multiplier v ∈ us ∧
        ComplexPhysicalBandSupported s v.factor.value
    · obtain ⟨v, hv', hvs⟩ := he
      have hEa := hα d hdA Ω hfinite hpos t ht htT us hlen hdegree hv hp j s
        ⟨v, hv', hvs, hj⟩
      have hEa' : hilbertSchmidtNorm (sourceOriginalRightDefect Ω us) ≤
          QE * Real.exp (-c * (j : ℝ)) * Real.sqrt (relativeHeatMass Ω hfinite) := by
        apply hEa.2.trans
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (le_max_right _ _)
            (source_decay_mono hc (sourcePositionWordRate_le_sourceLayerWordRate ε) le_rfl)
            (Real.exp_pos _).le hQE) (Real.sqrt_nonneg _)
      have hSn : hilbertSchmidtNorm S ≤
          k.amplitude τ * C * C * QS * Real.sqrt (relativeHeatMass Ω hfinite) := by
        simpa only [Finset.card_empty, max_self, Nat.cast_zero, mul_zero, neg_zero,
          Real.exp_zero, mul_one] using hS.2.1
      apply (mul_le_mul hSn hEa' (hilbertSchmidtNorm_nonneg _)
        (by have h := k.amplitude_nonneg τ; positivity)).trans_eq
      calc
        _ = k.amplitude τ * (C * C * QS * QE) * Real.exp (-c * (j : ℝ)) *
          (Real.sqrt (relativeHeatMass Ω hfinite) * Real.sqrt (relativeHeatMass Ω hfinite)) := by ring
        _ = _ := by rw [Real.mul_self_sqrt hB]
    · obtain ⟨l₀, r₀, hl₀, hr₀, hj₀⟩ :
          ∃ l₀ r₀ : Finset (Fin d), ComplexPhysicalBandSupported l₀ a.factor.value ∧
            ComplexPhysicalBandSupported r₀ b.factor.value ∧ j ≤ max l₀.card r₀.card := by
        rcases hang with ha' | hb' | hc'
        · exact ⟨s, ∅, ha', complexPhysicalBandSupported_empty _, hj.trans (le_max_left _ _)⟩
        · exact ⟨∅, s, complexPhysicalBandSupported_empty _, hb', hj.trans (le_max_right _ _)⟩
        · exact False.elim (he hc')
      have hSa := hs d hdS Ω hfinite hpos t ht htT C C hC0 hC0 a b ha hb haC hbC
        l₀ r₀ hl₀ hr₀ τ hτ
      have hSn : hilbertSchmidtNorm S ≤
          k.amplitude τ * C * C * QS * Real.exp (-c * (j : ℝ)) *
            Real.sqrt (relativeHeatMass Ω hfinite) := by
        apply hSa.2.1.trans
        calc
          _ = (k.amplitude τ * C * C * QS * Real.sqrt (relativeHeatMass Ω hfinite)) *
            Real.exp (-c * (max l₀.card r₀.card : ℕ)) := by ring
          _ ≤ (k.amplitude τ * C * C * QS * Real.sqrt (relativeHeatMass Ω hfinite)) *
            Real.exp (-c * (j : ℝ)) :=
            mul_le_mul_of_nonneg_left (source_decay_mono hc le_rfl hj₀)
              (by have h := k.amplitude_nonneg τ; positivity)
          _ = _ := by ring
      apply (mul_le_mul hSn hEn (hilbertSchmidtNorm_nonneg _)
        (by have h := k.amplitude_nonneg τ; positivity)).trans_eq
      calc
        _ = k.amplitude τ * (C * C * QS * QE) * Real.exp (-c * (j : ℝ)) *
          (Real.sqrt (relativeHeatMass Ω hfinite) * Real.sqrt (relativeHeatMass Ω hfinite)) := by ring
        _ = _ := by rw [Real.mul_self_sqrt hB]
  dsimp only
  refine ⟨hmix.1, ?_⟩
  calc
    _ = ‖I + (operatorTrace (S * sourceOriginalWord (positionProjection Ω) us) - I)‖ := by
      congr 1
      abel
    _ ≤ ‖I‖ + ‖operatorTrace (S * sourceOriginalWord (positionProjection Ω) us) - I‖ :=
      norm_add_le _ _
    _ ≤ k.amplitude τ * (C * Cb * QI) * Real.exp (-c * (j : ℝ)) * relativeHeatMass Ω hfinite +
      k.amplitude τ * (C * C * QS * QE) * Real.exp (-c * (j : ℝ)) * relativeHeatMass Ω hfinite :=
      add_le_add hIn (hmix.2.2.trans herr)
    _ = _ := by dsimp only [Q]; ring

end HighDimensionalNeumannPolya
