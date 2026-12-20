module

public import HighDimensionalNeumannPolya.SourceCutoffOrdinaryTerms

/-!
The quadratic term with two cutoff errors factors into two genuine
two-endpoint Hilbert--Schmidt operators. The middle source is
unrestricted in angle; angular decay comes from the outer endpoints.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem uniform_source_cutoff_repeated_quadratic (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ L : ℝ, 0 ≤ L → ∀ f : Point d → ℝ,
          ∀ hf : SpatialCutoffAdmissible Ω L (normalizedHeatLoss Ω hfinite (1 / 4)) f,
            ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ C : ℝ, 0 ≤ C →
              ∀ a b k : SupportedComplexSourceFactor ε t d,
                a.factor.degree ≤ N → b.factor.degree ≤ N → k.factor.degree ≤ N →
                  a.factor.bound ≤ C → b.factor.bound ≤ C → k.factor.bound ≤ C →
                    ∀ s : Finset (Fin d),
                      ComplexPhysicalBandSupported s a.factor.value →
                        ComplexPhysicalBandSupported s b.factor.value →
                          let A := a.symbol.operator volume
                          let B := b.symbol.operator volume
                          let K := k.symbol.operator volume
                          let E := spatialCutoffErrorOperator hf
                          IsTraceClass (A * E * (K * K) * E * B) ∧
                            traceNorm (A * E * (K * K) * E * B) ≤
                              L * (1 + C) ^ 4 * Q *
                                Real.exp (-sourcePositionWordRate ε * (s.card : ℝ)) *
                                  relativeHeatMass Ω hfinite := by
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ := uniform_source_double_cutoff_endpoint ε hT N N
  refine ⟨Q ^ 2, sq_nonneg _, d₀, hd₀, ?_⟩
  intro d hd Ω hfinite hpos L hL f hf t ht htT C hC a b k ha hb hk haC hbC hkC s hsa hsb
  have hleft := h₀ d hd Ω hfinite hpos L hL f hf t ht htT C C hC hC
    a k ha hk haC hkC s ∅ hsa (complexPhysicalBandSupported_empty _)
  have hright := h₀ d hd Ω hfinite hpos L hL f hf t ht htT C C hC hC
    k b hk hb hkC hbC ∅ s (complexPhysicalBandSupported_empty _) hsb
  dsimp only at hleft hright
  simp only [Finset.card_empty, max_zero, zero_max] at hleft hright
  have hB := relativeHeatMass_nonneg Ω hfinite hpos (hd₀.trans hd)
  have hmul := traceNorm_hilbertSchmidt_mul_le hleft.1 hright.1
  have hn : traceNorm
      ((a.symbol.operator volume * spatialCutoffErrorOperator hf * k.symbol.operator volume) *
        (k.symbol.operator volume * spatialCutoffErrorOperator hf * b.symbol.operator volume)) ≤
      L * C ^ 4 * Q ^ 2 *
        Real.exp (-sourcePositionWordRate ε * (s.card : ℝ)) ^ 2 *
          relativeHeatMass Ω hfinite := by
    apply hmul.trans
    apply (mul_le_mul hleft.2 hright.2 (hilbertSchmidtNorm_nonneg _) (by positivity)).trans_eq
    calc
      _ = Real.sqrt L ^ 2 * C ^ 4 * Q ^ 2 *
        Real.exp (-sourcePositionWordRate ε * (s.card : ℝ)) ^ 2 *
          Real.sqrt (relativeHeatMass Ω hfinite) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hL, Real.sq_sqrt hB]
  have hη : 0 ≤ Real.exp (-sourcePositionWordRate ε * (s.card : ℝ)) :=
    (Real.exp_pos _).le
  have hη1 : Real.exp (-sourcePositionWordRate ε * (s.card : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have h := mul_nonneg (sourcePositionWordRate_pos ε).le
        (Nat.cast_nonneg (α := ℝ) s.card)
      nlinarith only [h])
  have hη2 : Real.exp (-sourcePositionWordRate ε * (s.card : ℝ)) ^ 2 ≤
      Real.exp (-sourcePositionWordRate ε * (s.card : ℝ)) := by
    rw [pow_two]
    exact (mul_le_mul_of_nonneg_left hη1 hη).trans_eq (mul_one _)
  have hC4 : C ^ 4 ≤ (1 + C) ^ 4 := pow_le_pow_left₀ hC (by linarith) 4
  dsimp only
  rw [show a.symbol.operator volume * spatialCutoffErrorOperator hf *
      (k.symbol.operator volume * k.symbol.operator volume) * spatialCutoffErrorOperator hf *
        b.symbol.operator volume =
      (a.symbol.operator volume * spatialCutoffErrorOperator hf * k.symbol.operator volume) *
        (k.symbol.operator volume * spatialCutoffErrorOperator hf * b.symbol.operator volume) by
      simp only [mul_assoc]]
  refine ⟨hilbertSchmidt_mul_isTraceClass hleft.1 hright.1, hn.trans ?_⟩
  gcongr

end HighDimensionalNeumannPolya
