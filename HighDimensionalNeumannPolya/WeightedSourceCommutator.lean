module

public import HighDimensionalNeumannPolya.SourceWordExponentialBounds
public import HighDimensionalNeumannPolya.SourceScalarFactors

/-!
The actual h*[P,A] is an original-order source-word defect.
Exact finite reconstruction already controls this weighted operator.
Scalar normalization makes its dependence on the two source bounds
explicit, rather than hiding it in a dimension-dependent multiplier norm.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem weightedSourceCommutator_word {ε : ℝ≥0} {t : ℝ}
    (Ω : Opens (Point d)) (h a : SupportedComplexSourceFactor ε t d) :
    sourceOriginalRightDefect Ω
      [.multiplier h, .projection, .multiplier a] =
        h.symbol.operator volume *
          (positionProjection Ω * a.symbol.operator volume -
            a.symbol.operator volume * positionProjection Ω) := by
  simp only [sourceOriginalRightDefect, sourceOriginalWord, sourceOriginalFreeProduct,
    mul_one, mul_sub, mul_assoc]

theorem uniform_unit_weighted_source_commutator (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ h a : SupportedComplexSourceFactor ε t d,
            h.factor.degree ≤ N → a.factor.degree ≤ N →
              h.factor.bound ≤ 1 → a.factor.bound ≤ 1 →
                ∀ s : Finset (Fin d), ComplexPhysicalBandSupported s a.factor.value →
                  let A := h.symbol.operator volume *
                    (positionProjection Ω * a.symbol.operator volume -
                      a.symbol.operator volume * positionProjection Ω)
                  IsHilbertSchmidt A ∧ hilbertSchmidtNorm A ≤
                    Q * Real.exp (-sourceLayerWordRate ε * (s.card : ℝ)) *
                      Real.sqrt (relativeHeatMass Ω hfinite) := by
  obtain ⟨Q, hQ, D, h₀⟩ := uniform_source_original_word_exponential ε hT zero_le_one (2 * N + 2) 3
  refine ⟨Q, hQ, max D 4, le_max_right _ _, ?_⟩
  intro d hd Ω hfinite hpos t ht htT h a hh ha hh1 ha1 s hs
  have hw := h₀ d ((le_max_left D 4).trans hd) Ω hfinite hpos t ht htT
    [.multiplier h, .projection, .multiplier a] (by simp)
    (by simp only [sourceWordLayerDegree]; omega)
    (by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with he | he | he
      · cases he; exact hh1
      · cases he
      · cases he; exact ha1)
    (by simp) s.card s ⟨a, by simp, hs, le_rfl⟩
  rw [weightedSourceCommutator_word] at hw
  exact hw

theorem uniform_weighted_source_commutator (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ C D : ℝ, 0 ≤ C → 0 ≤ D → ∀ h a : SupportedComplexSourceFactor ε t d,
            h.factor.degree ≤ N → a.factor.degree ≤ N →
              h.factor.bound ≤ C → a.factor.bound ≤ D →
                ∀ s : Finset (Fin d), ComplexPhysicalBandSupported s a.factor.value →
                  let A := h.symbol.operator volume *
                    (positionProjection Ω * a.symbol.operator volume -
                      a.symbol.operator volume * positionProjection Ω)
                  IsHilbertSchmidt A ∧ hilbertSchmidtNorm A ≤
                    (1 + C) * (1 + D) * Q *
                      Real.exp (-sourceLayerWordRate ε * (s.card : ℝ)) *
                        Real.sqrt (relativeHeatMass Ω hfinite) := by
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ := uniform_unit_weighted_source_commutator ε hT N
  refine ⟨Q, hQ, d₀, hd₀, ?_⟩
  intro d hd Ω hfinite hpos t ht htT C D hC hD h a hh ha hhC haD s hs
  have hCp : 0 < 1 + C := by linarith
  have hDp : 0 < 1 + D := by linarith
  let h' := h.scale (((1 + C)⁻¹ : ℝ) : ℂ)
  let a' := a.scale (((1 + D)⁻¹ : ℝ) : ℂ)
  have hb := h₀ d hd Ω hfinite hpos t ht htT h' a' hh ha
    (h.normalized_bound hCp (hhC.trans (by linarith)))
    (a.normalized_bound hDp (haD.trans (by linarith)))
    s (a.scale_band _ hs)
  let B := h'.symbol.operator volume *
    (positionProjection Ω * a'.symbol.operator volume -
      a'.symbol.operator volume * positionProjection Ω)
  have he : h.symbol.operator volume *
      (positionProjection Ω * a.symbol.operator volume -
        a.symbol.operator volume * positionProjection Ω) =
        (((1 + C) * (1 + D) : ℝ) : ℂ) • B := by
    calc
      _ = ((1 + C : ℝ) : ℂ) • h'.symbol.operator volume *
        (positionProjection Ω * (((1 + D : ℝ) : ℂ) • a'.symbol.operator volume) -
          (((1 + D : ℝ) : ℂ) • a'.symbol.operator volume) * positionProjection Ω) := by
        rw [a.normalized_scale_operator hDp, h.normalized_scale_operator hCp]
      _ = _ := by
        dsimp only [B]
        rw [Complex.ofReal_mul]
        simp only [mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul]
        module
  dsimp only at hb ⊢
  rw [he]
  refine ⟨hb.1.smul _, ?_⟩
  rw [hilbertSchmidtNorm_smul_finite hb.1, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos hCp hDp)]
  exact (mul_le_mul_of_nonneg_left hb.2 (mul_pos hCp hDp).le).trans_eq (by ring)

end HighDimensionalNeumannPolya
