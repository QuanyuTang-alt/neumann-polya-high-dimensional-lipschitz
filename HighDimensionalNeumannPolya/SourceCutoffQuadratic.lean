module

public import HighDimensionalNeumannPolya.SourceCutoffOrdinaryTerms
public import HighDimensionalNeumannPolya.SourceConjugateColumns

/-!
The actual projected quadratic cutoff terms. Commuting the projection
past the right endpoint leaves an ordinary scalar-density sandwich
and the product of two actual Hilbert--Schmidt operators. Conjugation
and adjunction give the reversed term with the same uniform constant.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem sourcePositionWordRate_le_layer (ε : ℝ≥0) :
    sourcePositionWordRate ε ≤ sourceLayerWordRate ε := by
  unfold sourcePositionWordRate sourceLayerWordRate
  have h := fullWeightExponent_pos ε
  linarith

theorem sourcePositionWordRate_le_single (ε : ℝ≥0) :
    sourcePositionWordRate ε ≤ 1 / 64 := by
  unfold sourcePositionWordRate
  have h := fullWeightExponent_le ε
  linarith

theorem cutoff_projected_quadratic_decomposition {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A E K P B : H →L[ℂ] H) :
    A * E * K * P * B =
      (A * E * (K * B)) * P + (A * E) * (K * (P * B - B * P)) := by
  noncomm_ring

theorem cutoff_projected_quadratic_adjoint {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B K P E : H →L[ℂ] H) (hP : IsSelfAdjoint P) (hE : IsSelfAdjoint E) :
    (B.adjoint * E * K.adjoint * P * A.adjoint).adjoint =
      A * P * K * E * B := by
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, hP.adjoint_eq, hE.adjoint_eq,
    ContinuousLinearMap.comp_assoc]

variable {d : ℕ}

set_option maxHeartbeats 800000 in
theorem uniform_source_cutoff_projected_quadratic (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ L : ℝ, 0 ≤ L → ∀ f : Point d → ℝ,
          ∀ hf : SpatialCutoffAdmissible Ω L (normalizedHeatLoss Ω hfinite (1 / 4)) f,
            ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ C : ℝ, 0 ≤ C →
              ∀ a b h : SupportedComplexSourceFactor ε t d,
                a.factor.degree ≤ N → b.factor.degree ≤ N → h.factor.degree ≤ N →
                  a.factor.bound ≤ C → b.factor.bound ≤ C → h.factor.bound ≤ C →
                    ∀ s : Finset (Fin d),
                      ComplexPhysicalBandSupported s a.factor.value →
                        ComplexPhysicalBandSupported s b.factor.value →
                          let A := a.symbol.operator volume
                          let B := b.symbol.operator volume
                          let K := h.symbol.operator volume
                          let E := spatialCutoffErrorOperator hf
                          let P := positionProjection Ω
                          IsTraceClass (A * E * K * P * B) ∧
                            traceNorm (A * E * K * P * B) ≤
                              (2 * L + Real.sqrt L) * (1 + C) ^ 3 * Q *
                                Real.exp (-sourcePositionWordRate ε * (s.card : ℝ)) *
                                  relativeHeatMass Ω hfinite := by
  obtain ⟨Qs, hQs, Ds, hDs, hs⟩ := uniform_source_scalar_cutoff_nuclear ε hT N (2 * N)
  obtain ⟨Qe, hQe, De, hDe, he⟩ := uniform_source_single_cutoff_endpoint ε hT N
  obtain ⟨Qc, hQc, Dc, hDc, hc⟩ := uniform_weighted_source_commutator ε hT N
  let Q := Qs + Qe * Qc
  have hQ : 0 ≤ Q := add_nonneg hQs (mul_nonneg hQe hQc)
  have hQsQ : Qs ≤ Q := le_add_of_nonneg_right (mul_nonneg hQe hQc)
  have hQecQ : Qe * Qc ≤ Q := le_add_of_nonneg_left hQs
  refine ⟨Q, hQ, max Ds (max De Dc),
    hDs.trans (le_max_left _ _), ?_⟩
  intro d hd Ω hfinite hpos L hL f hf t ht htT C hC a b h ha hb hh haC hbC hhC s hsa hsb
  have hd4 : 4 ≤ d := hDs.trans ((le_max_left Ds _).trans hd)
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd4
  have hmul : (h.mul b).factor.bound ≤ 2 * C * C := by
    change 2 * h.factor.bound * b.factor.bound ≤ _
    exact mul_le_mul (mul_le_mul_of_nonneg_left hhC (by norm_num)) hbC
      b.factor.bound_nonneg (by positivity)
  have hscalar := hs d ((le_max_left Ds _).trans hd) Ω hfinite hpos L hL f hf t ht htT
    C (2 * C * C) hC (by positivity) a (h.mul b) ha
    (by change h.factor.degree + b.factor.degree ≤ 2 * N; omega)
    haC hmul s s hsa (h.mul_band_right b hsb)
  have hend := he d ((le_max_left De Dc).trans ((le_max_right Ds _).trans hd))
    Ω hfinite hpos L hL f hf t ht htT C hC a ha haC s hsa
  have hcomm := hc d ((le_max_right De Dc).trans ((le_max_right Ds _).trans hd))
    Ω hfinite hpos t ht htT C C hC hC h b hh hb hhC hbC s hsb
  let A : FreeL2 d →L[ℂ] FreeL2 d := a.symbol.operator volume
  let B : FreeL2 d →L[ℂ] FreeL2 d := b.symbol.operator volume
  let K : FreeL2 d →L[ℂ] FreeL2 d := h.symbol.operator volume
  let E : FreeL2 d →L[ℂ] FreeL2 d := spatialCutoffErrorOperator hf
  let P : FreeL2 d →L[ℂ] FreeL2 d := positionProjection Ω
  let η := Real.exp (-sourcePositionWordRate ε * (s.card : ℝ))
  have hη : 0 ≤ η := (Real.exp_pos _).le
  dsimp only at hscalar hend hcomm
  rw [h.mul_operator b, max_self] at hscalar
  have hsr : IsTraceClass ((A * E * (K * B)) * P) := hscalar.1.comp_right P
  have hsn : traceNorm ((A * E * (K * B)) * P) ≤
      2 * L * C ^ 3 * Qs * η * relativeHeatMass Ω hfinite := by
    apply (traceNorm_comp_right_le hscalar.1 P).trans
    apply (mul_le_mul_of_nonneg_right (norm_positionProjection_le Ω)
      (show 0 ≤ traceNorm (A * E * (K * B)) from ENNReal.toReal_nonneg)).trans
    rw [one_mul]
    exact hscalar.2.trans_eq (by dsimp only [η]; ring)
  have hen : hilbertSchmidtNorm (A * E) ≤
      Real.sqrt L * C * Qe * Real.sqrt (relativeHeatMass Ω hfinite) := by
    apply hend.2.1.trans
    have hexp : Real.exp (-(s.card : ℝ) / 64) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have hj := Nat.cast_nonneg (α := ℝ) s.card; linarith)
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp (by positivity)) (Real.sqrt_nonneg _)).trans_eq (by ring)
  have hcn : hilbertSchmidtNorm (K * (P * B - B * P)) ≤
      (1 + C) ^ 2 * Qc * η * Real.sqrt (relativeHeatMass Ω hfinite) := by
    apply hcomm.2.trans
    have hexp : Real.exp (-sourceLayerWordRate ε * (s.card : ℝ)) ≤ η :=
      Real.exp_le_exp.mpr (by
        simpa only [neg_mul] using neg_le_neg
          (mul_le_mul_of_nonneg_right (sourcePositionWordRate_le_layer ε)
            (Nat.cast_nonneg (α := ℝ) s.card)))
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp (by positivity)) (Real.sqrt_nonneg _)).trans_eq (by ring)
  have hcross := hilbertSchmidt_mul_isTraceClass hend.1 hcomm.1
  have hcrossn : traceNorm ((A * E) * (K * (P * B - B * P))) ≤
      Real.sqrt L * C * (1 + C) ^ 2 * (Qe * Qc) * η * relativeHeatMass Ω hfinite := by
    apply (traceNorm_hilbertSchmidt_mul_le hend.1 hcomm.1).trans
    apply (mul_le_mul hen hcn (hilbertSchmidtNorm_nonneg _) (by positivity)).trans_eq
    calc
      _ = Real.sqrt L * C * (1 + C) ^ 2 * (Qe * Qc) * η *
        Real.sqrt (relativeHeatMass Ω hfinite) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hB]
  have hC3 : C ^ 3 ≤ (1 + C) ^ 3 :=
    pow_le_pow_left₀ hC (by linarith) 3
  have hC12 : C * (1 + C) ^ 2 ≤ (1 + C) ^ 3 := by
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right (by linarith : C ≤ 1 + C) (sq_nonneg _)).trans_eq
      (by ring)
  have hsn' : 2 * L * C ^ 3 * Qs * η * relativeHeatMass Ω hfinite ≤
      2 * L * (1 + C) ^ 3 * Q * η * relativeHeatMass Ω hfinite := by
    gcongr
  have hcrossn' : Real.sqrt L * C * (1 + C) ^ 2 * (Qe * Qc) * η *
      relativeHeatMass Ω hfinite ≤
        Real.sqrt L * (1 + C) ^ 3 * Q * η * relativeHeatMass Ω hfinite := by
    calc
      _ = Real.sqrt L * (C * (1 + C) ^ 2) * (Qe * Qc) * η *
        relativeHeatMass Ω hfinite := by ring
      _ ≤ _ := by gcongr
  dsimp only
  rw [cutoff_projected_quadratic_decomposition]
  exact ⟨hsr.add hcross,
    ((traceNorm_add_le hsr hcross).trans (add_le_add hsn hcrossn)).trans
      ((add_le_add hsn' hcrossn').trans_eq (by dsimp only [η]; ring))⟩

set_option maxHeartbeats 800000 in
theorem uniform_source_cutoff_reverse_projected_quadratic (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ L : ℝ, 0 ≤ L → ∀ f : Point d → ℝ,
          ∀ hf : SpatialCutoffAdmissible Ω L (normalizedHeatLoss Ω hfinite (1 / 4)) f,
            ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ C : ℝ, 0 ≤ C →
              ∀ a b h : SupportedComplexSourceFactor ε t d,
                a.factor.degree ≤ N → b.factor.degree ≤ N → h.factor.degree ≤ N →
                  a.factor.bound ≤ C → b.factor.bound ≤ C → h.factor.bound ≤ C →
                    ∀ s : Finset (Fin d),
                      ComplexPhysicalBandSupported s a.factor.value →
                        ComplexPhysicalBandSupported s b.factor.value →
                          let A := a.symbol.operator volume * positionProjection Ω *
                            h.symbol.operator volume * spatialCutoffErrorOperator hf *
                              b.symbol.operator volume
                          IsTraceClass A ∧ traceNorm A ≤
                            (2 * L + Real.sqrt L) * (1 + C) ^ 3 * Q *
                              Real.exp (-sourcePositionWordRate ε * (s.card : ℝ)) *
                                relativeHeatMass Ω hfinite := by
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ := uniform_source_cutoff_projected_quadratic ε hT N
  refine ⟨Q, hQ, d₀, hd₀, ?_⟩
  intro d hd Ω hfinite hpos L hL f hf t ht htT C hC a b h ha hb hh haC hbC hhC s hsa hsb
  have hr := h₀ d hd Ω hfinite hpos L hL f hf t ht htT C hC
    b.conjugate a.conjugate h.conjugate hb ha hh hbC haC hhC
    s (b.conjugate_band hsb) (a.conjugate_band hsa)
  have he :
      (b.conjugate.symbol.operator volume * spatialCutoffErrorOperator hf *
        h.conjugate.symbol.operator volume * positionProjection Ω *
          a.conjugate.symbol.operator volume).adjoint =
        a.symbol.operator volume * positionProjection Ω * h.symbol.operator volume *
          spatialCutoffErrorOperator hf * b.symbol.operator volume := by
    rw [b.conjugate_operator, h.conjugate_operator, a.conjugate_operator]
    exact cutoff_projected_quadratic_adjoint _ _ _ _ _
      (positionProjection_selfAdjoint Ω) (spatialCutoffOperators_selfAdjoint hf hL).2.1
  dsimp only at hr ⊢
  refine ⟨by rw [← he]; exact hr.1.adjoint, ?_⟩
  rw [← he, traceNorm_adjoint]
  exact hr.2

end HighDimensionalNeumannPolya
