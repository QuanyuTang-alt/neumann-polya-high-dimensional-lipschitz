module

public import HighDimensionalNeumannPolya.SpatialDensitySandwichBounds

/-!
Full source single endpoints, with the angular mass estimated directly
at the lower source level -1. The actual spatial cutoff error then
has the required square-root relative heat-mass bound on both sides.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem SupportedComplexSourceFactor.symbol_memLp {ε : ℝ≥0} {t : ℝ}
    (a : SupportedComplexSourceFactor ε t d) : MemLp a.symbol.symbol 2 volume :=
  frozenSupported_memLp ε (t + 1) a.symbol
    (complexSourceBoundedSymbol_frozenSupported a.factor.smooth a.source)

theorem uniform_full_source_squared_mass (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ C : ℝ, 0 ≤ C →
        ∀ a : SupportedComplexSourceFactor ε t d,
          a.factor.degree ≤ N → a.factor.bound ≤ C →
            ∀ s : Finset (Fin d), ComplexPhysicalBandSupported s a.factor.value →
              (∫ ξ, ‖a.symbol.symbol ξ‖ ^ 2) ≤
                C ^ 2 * Q * Real.exp (-(s.card : ℝ) / 32) * weyl d 1 ((d : ℝ) / 2) := by
  obtain ⟨K, hK, D, h₀⟩ := uniform_complex_source_angular_lower_squares ε hT N
  refine ⟨K * Real.exp (fullWeightExponent ε), by positivity,
    max D 4, le_max_right _ _, ?_⟩
  intro d hd t ht htT C _hC a hN hC s hs
  have hd4 : 4 ≤ d := (le_max_right D 4).trans hd
  let e : Point d := EuclideanSpace.basisFun (Fin d) ℝ ⟨0, by omega⟩
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one _
  have hac := (a.factor.control.mono_degree a.factor.bound_nonneg hN).mono_bound hC
  have h := (h₀ d ((le_max_left D 4).trans hd) t ht htT C (-1) a.factor.value
    a.source a.factor.smooth hac s hs a.source.lower_minus_one e he).1
  have hW : 0 < weyl d 1 ((d : ℝ) / 2) :=
    weyl_pos d (by norm_num) (by positivity : (0 : ℝ) < d / 2)
  have hm := (div_le_iff₀ hW).mp h
  exact hm.trans_eq (by
    rw [show -fullWeightExponent ε * (-1) - (s.card : ℝ) / 32 =
      fullWeightExponent ε + (-(s.card : ℝ) / 32) by ring, Real.exp_add]
    ring)

theorem uniform_source_single_density_endpoint (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ q : BoundedSymbol (Point d), MemLp q.symbol 2 volume →
        (∀ x, (starRingEnd ℂ) (q.symbol x) = q.symbol x) →
          ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ C : ℝ, 0 ≤ C →
            ∀ a : SupportedComplexSourceFactor ε t d,
              a.factor.degree ≤ N → a.factor.bound ≤ C →
                ∀ s : Finset (Fin d), ComplexPhysicalBandSupported s a.factor.value →
                  let A := a.symbol.operator volume
                  let E := fourierConjugateSymbol q
                  let R := C * Q * Real.exp (-(s.card : ℝ) / 64) *
                    Real.sqrt (weyl d 1 ((d : ℝ) / 2) * ∫ x, ‖q.symbol x‖ ^ 2)
                  IsHilbertSchmidt (A * E) ∧ hilbertSchmidtNorm (A * E) ≤ R ∧
                    IsHilbertSchmidt (E * A) ∧ hilbertSchmidtNorm (E * A) ≤ R := by
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ := uniform_full_source_squared_mass ε hT N
  refine ⟨Real.sqrt Q, Real.sqrt_nonneg _, d₀, hd₀, ?_⟩
  intro d hd q hq hreal t ht htT C hC a hN hAC s hs
  have hm := h₀ d hd t ht htT C hC a hN hAC s hs
  have hd4 : 4 ≤ d := hd₀.trans hd
  have hW : 0 ≤ weyl d 1 ((d : ℝ) / 2) :=
    (weyl_pos d (by norm_num) (by positivity : (0 : ℝ) < d / 2)).le
  have hmass : Real.sqrt (∫ ξ, ‖a.symbol.symbol ξ‖ ^ 2) ≤
      C * Real.sqrt Q * Real.exp (-(s.card : ℝ) / 64) *
        Real.sqrt (weyl d 1 ((d : ℝ) / 2)) := by
    apply (Real.sqrt_le_sqrt hm).trans_eq
    rw [Real.sqrt_mul (by positivity : 0 ≤ C ^ 2 * Q * Real.exp (-(s.card : ℝ) / 32)),
      Real.sqrt_mul (by positivity : 0 ≤ C ^ 2 * Q), Real.sqrt_mul (sq_nonneg C),
      Real.sqrt_sq hC, sqrt_exp_eq]
    rw [show (-(s.card : ℝ) / 32) / 2 = -(s.card : ℝ) / 64 by ring]
  have hl := fourierDensity_leftLocalized_estimate q a.symbol hq a.symbol_memLp hreal
  have hr := fourierDensity_rightLocalized_norm_le q a.symbol hq a.symbol_memLp
  have hb : Real.sqrt (∫ x, ‖q.symbol x‖ ^ 2) *
      Real.sqrt (∫ ξ, ‖a.symbol.symbol ξ‖ ^ 2) ≤
      C * Real.sqrt Q * Real.exp (-(s.card : ℝ) / 64) *
        Real.sqrt (weyl d 1 ((d : ℝ) / 2) * ∫ x, ‖q.symbol x‖ ^ 2) := by
    apply (mul_le_mul_of_nonneg_left hmass (Real.sqrt_nonneg _)).trans_eq
    rw [Real.sqrt_mul hW]
    ring
  exact ⟨hl.1, hl.2.trans hb,
    fourierDensity_rightLocalized_isHilbertSchmidt q a.symbol hq a.symbol_memLp, hr.trans hb⟩

theorem uniform_source_single_cutoff_endpoint (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ L : ℝ, 0 ≤ L → ∀ f : Point d → ℝ,
          ∀ hf : SpatialCutoffAdmissible Ω L (normalizedHeatLoss Ω hfinite (1 / 4)) f,
            ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ C : ℝ, 0 ≤ C →
              ∀ a : SupportedComplexSourceFactor ε t d,
                a.factor.degree ≤ N → a.factor.bound ≤ C →
                  ∀ s : Finset (Fin d), ComplexPhysicalBandSupported s a.factor.value →
                    let A := a.symbol.operator volume
                    let E := spatialCutoffErrorOperator hf
                    let R := Real.sqrt L * C * Q * Real.exp (-(s.card : ℝ) / 64) *
                      Real.sqrt (relativeHeatMass Ω hfinite)
                    IsHilbertSchmidt (A * E) ∧ hilbertSchmidtNorm (A * E) ≤ R ∧
                      IsHilbertSchmidt (E * A) ∧ hilbertSchmidtNorm (E * A) ≤ R := by
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ := uniform_source_single_density_endpoint ε hT N
  refine ⟨Q, hQ, d₀, hd₀, ?_⟩
  intro d hd Ω hfinite hpos L hL f hf t ht htT C hC a hN hAC s hs
  have hq := (spatialCutoffCoefficientSymbols_integrable hf hL hfinite).1
  have h := h₀ d hd (spatialCutoffErrorSymbol hf) (integrableBoundedSymbol_memLp _ hq)
    (fun _ => Complex.conj_ofReal _) t ht htT C hC a hN hAC s hs
  have hd4 : 4 ≤ d := hd₀.trans hd
  have hW : 0 ≤ weyl d 1 ((d : ℝ) / 2) :=
    (weyl_pos d (by norm_num) (by positivity : (0 : ℝ) < d / 2)).le
  have _hB := relativeHeatMass_nonneg Ω hfinite hpos hd4
  have hm : weyl d 1 ((d : ℝ) / 2) *
      (∫ x, ‖(spatialCutoffErrorSymbol hf).symbol x‖ ^ 2) ≤
        L * relativeHeatMass Ω hfinite :=
    (mul_le_mul_of_nonneg_left (spatialCutoffErrorSymbol_sq_mass_le hf hL hfinite) hW).trans_eq
      (by unfold relativeHeatMass; ring)
  have hb := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm)
    (by positivity : 0 ≤ C * Q * Real.exp (-(s.card : ℝ) / 64))
  rw [Real.sqrt_mul hL] at hb
  dsimp only at h ⊢
  exact ⟨h.1, (h.2.1.trans hb).trans_eq (by ring),
    h.2.2.1, (h.2.2.2.trans hb).trans_eq (by ring)⟩

end HighDimensionalNeumannPolya
