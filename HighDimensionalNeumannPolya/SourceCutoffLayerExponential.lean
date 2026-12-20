module

public import HighDimensionalNeumannPolya.SourceCutoffGradientTrace
public import HighDimensionalNeumannPolya.SourcePositionLayerExponential
public import HighDimensionalNeumannPolya.SourceUnitWeightedSquare

/-!
Common exponential layer bounds for the actual spatial cutoff
displacement and gradient. The polynomial factors are absorbed before
finite reconstruction, with constants independent of the layer cutoff.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem sourceCutoffGradient_exponent_le (ε : ℝ≥0) (n m j k : ℕ) :
    -fullWeightExponent ε * ((n : ℝ) + m) / 2 - ((j : ℝ) + k) / 64 ≤
      -sourcePositionWordRate ε * ((max n m : ℕ) + (max j k : ℕ)) := by
  have hn : (max n m : ℝ) ≤ (n : ℝ) + m := by
    exact max_le (le_add_of_nonneg_right (Nat.cast_nonneg m))
      (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hj : (max j k : ℝ) ≤ (j : ℝ) + k := by
    exact max_le (le_add_of_nonneg_right (Nat.cast_nonneg k))
      (le_add_of_nonneg_left (Nat.cast_nonneg j))
  have hc := fullWeightExponent_pos ε
  have hcle := fullWeightExponent_le ε
  have hnm : 0 ≤ (max n m : ℝ) := by positivity
  have hjk : 0 ≤ (max j k : ℝ) := by positivity
  push_cast
  unfold sourcePositionWordRate
  nlinarith only [mul_nonneg hc.le (sub_nonneg.mpr hn),
    mul_nonneg hc.le hnm, mul_nonneg (by linarith : 0 ≤ 1 / 64 - fullWeightExponent ε / 16) hjk,
    hj]

theorem uniform_complex_source_layer_cutoff_exponential (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N M : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ L : ℝ, 0 ≤ L → ∀ f₀ : Point d → ℝ,
          ∀ hf₀ : SpatialCutoffAdmissible Ω L (normalizedHeatLoss Ω hfinite (1 / 4)) f₀,
            ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ C D : ℝ, 0 ≤ C → 0 ≤ D →
              ∀ a b : SupportedComplexSourceFactor ε t d,
                a.factor.degree ≤ N → b.factor.degree ≤ M →
                  a.factor.bound ≤ C → b.factor.bound ≤ D →
                    ∀ s u : Finset (Fin d),
                      ComplexPhysicalBandSupported s a.factor.value →
                        ComplexPhysicalBandSupported u b.factor.value →
                          ∀ n m : ℕ,
                            let A := spatialDensitySquareSandwich
                              (spatialCutoffErrorSymbol hf₀) ε (t + 1)
                                (a.layer n).symbol (b.layer m).symbol
                            let R := Q * Real.exp (-sourcePositionWordRate ε *
                              ((max n m : ℕ) + (max s.card u.card : ℕ)))
                            IsTraceClass A ∧ operatorTrace A = 0 ∧ IsHilbertSchmidt A ∧
                              hilbertSchmidtNorm A ≤
                                Real.sqrt L * C * D * R * Real.sqrt (relativeHeatMass Ω hfinite) ∧
                              IsTraceClass (positionProjection Ω * A) ∧
                                ‖operatorTrace (positionProjection Ω * A)‖ ≤
                                  Real.sqrt L * C * D * R * relativeHeatMass Ω hfinite := by
  obtain ⟨K₀, hK₀, D₀, hD₀, h₀⟩ :=
    uniform_complex_source_layer_cutoff_error_square ε hT N M
  obtain ⟨K₁, hK₁, D₁, _, h₁⟩ :=
    uniform_complex_source_layer_cutoff_linear_trace ε hT N M
  obtain ⟨P, hP, hp⟩ := sourcePositionLayer_polynomial_gain ε N M
  let Q := max (Real.sqrt K₀ * P) (K₁ * P)
  have hQ : 0 ≤ Q := (mul_nonneg (Real.sqrt_nonneg _) hP).trans (le_max_left _ _)
  refine ⟨Q, hQ, max D₀ D₁, hD₀.trans (le_max_left _ _), ?_⟩
  intro d hd Ω hfinite hpos L hL f₀ hf₀ t ht htT C D hC hD a b ha hb haC hbD s u hs hu n m
  have hac := (a.factor.control.mono_degree a.factor.bound_nonneg ha).mono_bound haC
  have hbc := (b.factor.control.mono_degree b.factor.bound_nonneg hb).mono_bound hbD
  have hhs := h₀ d ((le_max_left _ _).trans hd) Ω hfinite L _ hL f₀ hf₀ t ht htT
    C D hC hD a.factor.value b.factor.value a.source b.source
    a.factor.smooth b.factor.smooth hac hbc s u hs hu n m
  have htrace := h₁ d ((le_max_right _ _).trans hd) Ω hfinite hpos L hL f₀ hf₀ t ht htT
    C D hC hD a.factor.value b.factor.value a.source b.source
    a.factor.smooth b.factor.smooth hac hbc s u hs hu n m
  have hB := relativeHeatMass_nonneg Ω hfinite hpos (hD₀.trans ((le_max_left _ _).trans hd))
  dsimp only at hhs htrace ⊢
  refine ⟨hhs.1, hhs.2.1, hhs.2.2.1, ?_, htrace.2.2.1, ?_⟩
  · have hsq := hhs.2.2.2
    have he : (-fullWeightExponent ε * (max n m : ℕ) / 4 -
        (max s.card u.card : ℕ) / 64) / 2 =
        -fullWeightExponent ε * (max n m : ℕ) / 8 -
          (max s.card u.card : ℕ) / 128 := by ring
    have hsquare : L * C ^ 2 * D ^ 2 * ((n : ℝ) + 3) ^ (2 * N) *
        ((m : ℝ) + 3) ^ (2 * M) * K₀ =
        (Real.sqrt L * C * D * ((n : ℝ) + 3) ^ N * ((m : ℝ) + 3) ^ M) ^ 2 * K₀ := by
      simp only [mul_pow, Real.sq_sqrt hL, ← pow_mul, Nat.mul_comm]
    have hsq' : hilbertSchmidtSq
        (spatialDensitySquareSandwich (spatialCutoffErrorSymbol hf₀) ε (t + 1)
          (a.layer n).symbol (b.layer m).symbol) ≤ ENNReal.ofReal
        ((Real.sqrt L * C * D * ((n : ℝ) + 3) ^ N * ((m : ℝ) + 3) ^ M) ^ 2 *
          K₀ * Real.exp (-fullWeightExponent ε * (max n m : ℕ) / 4 -
            (max s.card u.card : ℕ) / 64) * relativeHeatMass Ω hfinite) := by
      convert hsq using 1
      congr 1
      rw [← hsquare]
      unfold relativeHeatMass
      ring_nf
    have hn := hilbertSchmidtNorm_le_sqrt_exponential (by positivity) hK₀ hB hsq'
    rw [he] at hn
    apply hn.trans
    calc
      _ = (Real.sqrt L * C * D * Real.sqrt K₀ * Real.sqrt (relativeHeatMass Ω hfinite)) *
        (((n : ℝ) + 3) ^ N * ((m : ℝ) + 3) ^ M *
          Real.exp (-fullWeightExponent ε * (max n m : ℕ) / 8 -
            (max s.card u.card : ℕ) / 128)) := by ring
      _ ≤ (Real.sqrt L * C * D * Real.sqrt K₀ * Real.sqrt (relativeHeatMass Ω hfinite)) *
        (P * Real.exp (-sourcePositionWordRate ε *
          ((max n m : ℕ) + (max s.card u.card : ℕ)))) :=
        mul_le_mul_of_nonneg_left (hp n m _) (by positivity)
      _ = (Real.sqrt L * C * D * Real.sqrt (relativeHeatMass Ω hfinite)) *
        (Real.sqrt K₀ * P * Real.exp (-sourcePositionWordRate ε *
          ((max n m : ℕ) + (max s.card u.card : ℕ)))) := by ring
      _ ≤ (Real.sqrt L * C * D * Real.sqrt (relativeHeatMass Ω hfinite)) *
        (Q * Real.exp (-sourcePositionWordRate ε *
          ((max n m : ℕ) + (max s.card u.card : ℕ)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le) (by positivity)
      _ = _ := by ring
  · apply htrace.2.2.2.trans
    calc
      _ = (Real.sqrt L * C * D * K₁ * relativeHeatMass Ω hfinite) *
        (((n : ℝ) + 3) ^ N * ((m : ℝ) + 3) ^ M *
          Real.exp (-fullWeightExponent ε * (max n m : ℕ) / 8 -
            (max s.card u.card : ℕ) / 128)) := by ring
      _ ≤ (Real.sqrt L * C * D * K₁ * relativeHeatMass Ω hfinite) *
        (P * Real.exp (-sourcePositionWordRate ε *
          ((max n m : ℕ) + (max s.card u.card : ℕ)))) :=
        mul_le_mul_of_nonneg_left (hp n m _) (by positivity)
      _ = (Real.sqrt L * C * D * relativeHeatMass Ω hfinite) *
        (K₁ * P * Real.exp (-sourcePositionWordRate ε *
          ((max n m : ℕ) + (max s.card u.card : ℕ)))) := by ring
      _ ≤ (Real.sqrt L * C * D * relativeHeatMass Ω hfinite) *
        (Q * Real.exp (-sourcePositionWordRate ε *
          ((max n m : ℕ) + (max s.card u.card : ℕ)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le) (by positivity)
      _ = _ := by ring

theorem uniform_spatial_cutoff_gradient_layer_exponential (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N M : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        ∀ L : ℝ, ∀ hL : 0 ≤ L, ∀ f₀ : Point d → ℝ,
          ∀ hf₀ : SpatialCutoffAdmissible Ω L (normalizedHeatLoss Ω hfinite (1 / 4)) f₀,
            ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ C D : ℝ, 0 ≤ C → 0 ≤ D →
              ∀ a b : SupportedComplexSourceFactor ε t d,
                a.factor.degree ≤ N → b.factor.degree ≤ M →
                  a.factor.bound ≤ C → b.factor.bound ≤ D →
                    ∀ s u : Finset (Fin d),
                      ComplexPhysicalBandSupported s a.factor.value →
                        ComplexPhysicalBandSupported u b.factor.value → ∀ n m : ℕ,
                          let A := (a.layer n).symbol.operator volume *
                            spatialCutoffGradientOperator hf₀ hL
                              (supportedMomentumShellTime (d := d) ε (t + 1)) *
                                (b.layer m).symbol.operator volume
                          IsTraceClass A ∧ traceNorm A ≤
                            (L ^ 3 + L ^ 2) * C * D * Q *
                              Real.exp (-sourcePositionWordRate ε *
                                ((max n m : ℕ) + (max s.card u.card : ℕ))) *
                                  relativeHeatMass Ω hfinite := by
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ := uniform_spatial_cutoff_gradient_source_layer_traceNorm ε hT N M
  refine ⟨Q, hQ, d₀, hd₀, ?_⟩
  intro d hd Ω hfinite L hL f₀ hf₀ t ht htT C D hC hD a b ha hb haC hbD s u hs hu n m
  have hac := (a.factor.control.mono_degree a.factor.bound_nonneg ha).mono_bound haC
  have hbc := (b.factor.control.mono_degree b.factor.bound_nonneg hb).mono_bound hbD
  have h := h₀ d hd Ω hfinite L hL f₀ hf₀ t ht htT C D hC hD a.factor.value b.factor.value
    a.source b.source a.factor.smooth b.factor.smooth hac hbc s u hs hu n m
  dsimp only at h ⊢
  refine ⟨h.1, h.2.trans ?_⟩
  have hd4 : 4 ≤ d := hd₀.trans hd
  have hα := normalizedHeatLoss_nonneg Ω hfinite (1 / 4)
  have hw : 0 ≤ weyl d 1 ((d : ℝ) / 2) :=
    (weyl_pos d (by norm_num) (by positivity : (0 : ℝ) < d / 2)).le
  have hV : 0 ≤ domainVolume (Ω : Set (Point d)) := ENNReal.toReal_nonneg
  have hB : 0 ≤ relativeHeatMass Ω hfinite := by unfold relativeHeatMass; positivity
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (sourceCutoffGradient_exponent_le ε n m s.card u.card))
      (by positivity)) hB

end HighDimensionalNeumannPolya
