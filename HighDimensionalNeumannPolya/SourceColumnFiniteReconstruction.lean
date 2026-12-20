module

public import HighDimensionalNeumannPolya.SourceColumnLayerExponential

/-!
Exact finite reconstruction of the complete actual square column.
The three-layer cube has a summable bound independent of its cutoff.
The unit term in the analytic weight is estimated separately.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem layerTupleMaximum_three {K : ℕ} (ns : Fin 3 → Fin (K + 1)) :
    layerTupleMaximum ns = max (max (ns 0).val (ns 1).val) (ns 2).val := by
  rw [layerTupleMaximum_succ, layerTupleMaximum_succ, layerTupleMaximum_succ]
  simp [layerTupleMaximum, Fin.tail, max_assoc]

def sourcePositionLayerColumn (Ω : Opens (Point d)) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t : ℝ} (a b v : SupportedComplexSourceFactor ε t d)
    {K : ℕ} (ns : Fin 3 → Fin (K + 1)) : FreeL2 d →L[ℂ] FreeL2 d :=
  complexSourcePositionOperator Ω hτ (a.layer (ns 0).val).factor.smooth
    (b.layer (ns 1).val).factor.smooth
    (a.layer (ns 0).val).source (b.layer (ns 1).val).source .square *
      positionProjection Ω * (v.layer (ns 2).val).symbol.operator volume

theorem sourcePositionLayerColumn_sum (Ω : Opens (Point d)) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t : ℝ} (a b v : SupportedComplexSourceFactor ε t d) (K : ℕ)
    (hK : ∀ u : SupportedComplexSourceFactor ε t d,
      (∑ n : Fin (K + 1), (u.layer n.val).symbol.operator volume) =
        u.symbol.operator volume) :
    (∑ ns : Fin 3 → Fin (K + 1), sourcePositionLayerColumn Ω hτ a b v ns) =
      complexSourcePositionOperator Ω hτ a.factor.smooth b.factor.smooth a.source b.source .square *
        positionProjection Ω * v.symbol.operator volume := by
  have hsum (L : FreeL2 d →L[ℂ] FreeL2 d) :
      (∑ n : Fin (K + 1), ∑ m : Fin (K + 1), ∑ q : Fin (K + 1),
        (a.layer n.val).symbol.operator volume *
          (L * (b.layer m.val).symbol.operator volume) *
            positionProjection Ω * (v.layer q.val).symbol.operator volume) =
        a.symbol.operator volume * (L * b.symbol.operator volume) *
          positionProjection Ω * v.symbol.operator volume := by
    simp only [mul_assoc]
    simp_rw [← Finset.mul_sum]
    rw [hK v]
    simp_rw [← Finset.sum_mul]
    rw [hK b, hK a]
  rw [sum_fin_function_succ 2]
  simp_rw [sum_fin_function_succ 1, sum_fin_function_succ 0]
  simp only [sourcePositionLayerColumn, Fin.cons_zero, Fintype.sum_unique,
    complexSourcePositionOperator]
  exact hsum _

theorem uniform_complex_source_column_exponential (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ C : ℝ, 0 ≤ C → ∀ a b v : SupportedComplexSourceFactor ε t d,
            a.factor.degree ≤ N → b.factor.degree ≤ N → v.factor.degree ≤ N →
              a.factor.bound ≤ C → b.factor.bound ≤ C → v.factor.bound ≤ C →
                ∀ s u w : Finset (Fin d), ComplexPhysicalBandSupported s a.factor.value →
                  ComplexPhysicalBandSupported u b.factor.value →
                    ComplexPhysicalBandSupported w v.factor.value → ∀ j : ℕ,
                      j ≤ max s.card u.card → j ≤ w.card → ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                        let S := complexSourcePositionOperator Ω hτ
                          a.factor.smooth b.factor.smooth a.source b.source .square
                        IsHilbertSchmidt (S * positionProjection Ω * v.symbol.operator volume) ∧
                          hilbertSchmidtNorm (S * positionProjection Ω * v.symbol.operator volume) ≤
                            C ^ 3 * Q * Real.exp (-sourceColumnWordRate ε * (j : ℝ)) *
                              Real.sqrt (relativeHeatMass Ω hfinite) := by
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ := uniform_complex_source_layer_column_exponential ε hT N
  let c := sourceColumnWordRate ε
  have hc : 0 < c := sourceColumnWordRate_pos ε
  refine ⟨Q * finiteLayerCubeBudget c 3,
    mul_nonneg hQ (finiteLayerCubeBudget_nonneg hc 3), d₀, hd₀, ?_⟩
  intro d hd Ω hfinite hpos t ht htT C hC a b v ha hb hv haC hbC hvC
    s u w hsa hsb hsv j hj hjw τ hτ
  obtain ⟨K, hK⟩ := exists_uniform_finite_source_layer_cutoff ε t d
  let A := fun ns : Fin 3 → Fin (K + 1) => sourcePositionLayerColumn Ω hτ a b v ns
  have hB := relativeHeatMass_nonneg Ω hfinite hpos (hd₀.trans hd)
  have hl (ns : Fin 3 → Fin (K + 1)) :
      IsHilbertSchmidt (A ns) ∧ hilbertSchmidtNorm (A ns) ≤
        (C ^ 3 * Q) * Real.exp (-c * ((layerTupleMaximum ns : ℝ) + (j : ℝ))) *
          Real.sqrt (relativeHeatMass Ω hfinite) := by
    have h := h₀ d hd Ω hfinite hpos t ht htT C hC a b v ha hb hv haC hbC hvC
      s u w hsa hsb hsv j (ns 0).val (ns 1).val (ns 2).val hj hjw τ hτ
    dsimp only at h
    rw [← layerTupleMaximum_three] at h
    exact h
  have hsum := hilbertSchmidt_layer_cube_sum_le hc (mul_nonneg (pow_nonneg hC 3) hQ)
    hB 3 K j A hl
  change IsHilbertSchmidt (∑ ns, sourcePositionLayerColumn Ω hτ a b v ns) ∧
    hilbertSchmidtNorm (∑ ns, sourcePositionLayerColumn Ω hτ a b v ns) ≤ _ at hsum
  rw [sourcePositionLayerColumn_sum Ω hτ a b v K hK] at hsum
  dsimp only
  exact ⟨hsum.1, hsum.2.trans_eq (by dsimp only [finiteLayerCubeBudget]; ring)⟩

theorem uniform_complex_source_unit_column_exponential (ε : ℝ≥0) {T C : ℝ}
    (hT : 0 ≤ T) (hC : 1 ≤ C) (N : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ a b v : SupportedComplexSourceFactor ε t d,
            a.factor.degree ≤ N → b.factor.degree ≤ N → v.factor.degree ≤ N →
              a.factor.bound ≤ C → b.factor.bound ≤ C → v.factor.bound ≤ C →
                ∀ s u w : Finset (Fin d), ComplexPhysicalBandSupported s a.factor.value →
                  ComplexPhysicalBandSupported u b.factor.value →
                    ComplexPhysicalBandSupported w v.factor.value → ∀ j : ℕ,
                      j ≤ max s.card u.card → j ≤ w.card → ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                        let S := complexSourcePositionOperator Ω hτ
                          a.factor.smooth b.factor.smooth a.source b.source .square
                        IsHilbertSchmidt (S * positionProjection Ω * (1 + v.symbol.operator volume)) ∧
                          hilbertSchmidtNorm
                            (S * positionProjection Ω * (1 + v.symbol.operator volume)) ≤
                              Q * Real.exp (-sourceColumnWordRate ε * (j : ℝ)) *
                                Real.sqrt (relativeHeatMass Ω hfinite) := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  obtain ⟨QV, hQV, DV, hDV, hv⟩ := uniform_complex_source_column_exponential ε hT N
  obtain ⟨QS, hQS, DS, _, hs⟩ := uniform_complex_source_position_exponential ε hT N N .square
  refine ⟨C ^ 2 * QS + C ^ 3 * QV, by positivity, max DV DS,
    hDV.trans (le_max_left _ _), ?_⟩
  intro d hd Ω hfinite hpos t ht htT a b v ha hb hv' haC hbC hvC
    s u w hsa hsb hsv j hj hjw τ hτ
  have hS := hs d ((le_max_right _ _).trans hd) Ω hfinite hpos t ht htT
    C C hC0 hC0 a b ha hb haC hbC s u hsa hsb τ hτ
  have hV := hv d ((le_max_left _ _).trans hd) Ω hfinite hpos t ht htT
    C hC0 a b v ha hb hv' haC hbC hvC s u w hsa hsb hsv j hj hjw τ hτ
  let S := complexSourcePositionOperator Ω hτ a.factor.smooth b.factor.smooth a.source b.source .square
  have hP : IsHilbertSchmidt (S * positionProjection Ω) := hS.1.comp_right _
  have hPn : hilbertSchmidtNorm (S * positionProjection Ω) ≤
      C ^ 2 * QS * Real.exp (-sourceColumnWordRate ε * (j : ℝ)) *
        Real.sqrt (relativeHeatMass Ω hfinite) := by
    have h' := (hilbertSchmidtNorm_comp_right_le hS.1 (positionProjection Ω)).trans
      ((mul_le_mul_of_nonneg_right (norm_positionProjection_le Ω)
        (hilbertSchmidtNorm_nonneg S)).trans_eq (one_mul _))
    apply h'.trans
    apply hS.2.1.trans
    have hr : sourceColumnWordRate ε ≤ sourcePositionWordRate ε := by
      unfold sourceColumnWordRate
      linarith only [sourcePositionWordRate_pos ε]
    have he := source_decay_mono (sourceColumnWordRate_pos ε).le hr hj
    simp only [PositionKernelKind.amplitude, one_mul]
    convert mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ C * C * QS))
      (Real.sqrt_nonneg (relativeHeatMass Ω hfinite)) using 1 <;> ring
  dsimp only at hV
  dsimp only
  rw [mul_add, mul_one]
  refine ⟨hP.add hV.1, ?_⟩
  apply (hilbertSchmidtNorm_add_le hP hV.1).trans
  exact (add_le_add hPn hV.2).trans_eq (by ring)

end HighDimensionalNeumannPolya
