module

public import HighDimensionalNeumannPolya.SourceSinglePositionTrace
public import HighDimensionalNeumannPolya.SourceWordExponentialBounds

/-!
Polynomial absorption for the actual source position layers. The
Hilbert--Schmidt and single-projection trace bounds have a common
positive rate. The amplitude is retained outside the constant, including
the tau gain for the heat replacement error.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem ComplexSourcePolynomialControl.mono_bound {d : ℕ} {ε : ℝ≥0} {t C D : ℝ}
    {N : ℕ} {f : Point d → ℂ} (hc : ComplexSourcePolynomialControl ε t N C f)
    (hCD : C ≤ D) : ComplexSourcePolynomialControl ε t N D f := by
  intro e he ξ hx
  have h := mul_le_mul_of_nonneg_right hCD
    (pow_nonneg (sourcePolynomialBase_nonneg ε t e ξ) N)
  exact ⟨(hc e he ξ hx).1.trans h, (hc e he ξ hx).2.trans h⟩

def sourcePositionWordRate (ε : ℝ≥0) : ℝ := fullWeightExponent ε / 16

theorem sourcePositionWordRate_pos (ε : ℝ≥0) : 0 < sourcePositionWordRate ε :=
  div_pos (fullWeightExponent_pos ε) (by norm_num)

theorem hilbertSchmidtNorm_le_sqrt_exponential {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {A : H →L[ℂ] K} {a C B x : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (h : hilbertSchmidtSq A ≤ ENNReal.ofReal (a ^ 2 * C * Real.exp x * B)) :
    hilbertSchmidtNorm A ≤
      a * Real.sqrt C * Real.exp (x / 2) * Real.sqrt B := by
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (by positivity)] at hr
  apply (Real.sqrt_le_sqrt hr).trans_eq
  rw [Real.sqrt_mul (by positivity : 0 ≤ a ^ 2 * C * Real.exp x),
    Real.sqrt_mul (by positivity : 0 ≤ a ^ 2 * C),
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha, sqrt_exp_eq]

theorem sourcePositionLayer_polynomial_gain (ε : ℝ≥0) (N M : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ n m j : ℕ,
      ((n : ℝ) + 3) ^ N * ((m : ℝ) + 3) ^ M *
        Real.exp (-fullWeightExponent ε * (max n m : ℕ) / 8 - (j : ℝ) / 128) ≤
          Q * Real.exp (-sourcePositionWordRate ε * ((max n m : ℕ) + (j : ℝ))) := by
  have hp : CutoffPolynomialBound (fun R : ℝ => (R + 3) ^ (N + M)) :=
    (CutoffPolynomialBound.id.add (CutoffPolynomialBound.const 3)).pow (N + M)
  obtain ⟨Q, hQ, h⟩ := hp.exponential_absorption
    (div_pos (fullWeightExponent_pos ε) (by norm_num : (0 : ℝ) < 8))
  refine ⟨Q, hQ, ?_⟩
  intro n m j
  have hn : (n : ℝ) ≤ (max n m : ℕ) := by exact_mod_cast le_max_left n m
  have hm : (m : ℝ) ≤ (max n m : ℕ) := by exact_mod_cast le_max_right n m
  have hpoly : ((n : ℝ) + 3) ^ N * ((m : ℝ) + 3) ^ M ≤
      ((max n m : ℕ) + (3 : ℝ)) ^ (N + M) := by
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) N)
      (pow_le_pow_left₀ (by positivity) (by linarith) M) (by positivity) (by positivity)
  have hrate : sourcePositionWordRate ε ≤ 1 / 128 := by
    unfold sourcePositionWordRate
    have he := fullWeightExponent_le ε
    linarith only [he]
  have he : -fullWeightExponent ε * (max n m : ℕ) / 8 - (j : ℝ) / 128 =
      -(fullWeightExponent ε / 8) * (max n m : ℕ) + (-(j : ℝ) / 128) := by ring
  rw [he, Real.exp_add, ← mul_assoc]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le) (Real.exp_pos _).le).trans
  have habs := h (max n m : ℕ) (Nat.cast_nonneg _)
  rw [abs_of_nonneg (by positivity)] at habs
  apply (mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le).trans
  have he' : -(fullWeightExponent ε / 8) * (max n m : ℕ) / 2 =
      -sourcePositionWordRate ε * (max n m : ℕ) := by
    unfold sourcePositionWordRate
    ring
  rw [he', mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hQ
  have hj := mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg j)
  nlinarith only [hj]

theorem uniform_complex_source_layer_position_exponential (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N M : ℕ) (k : PositionKernelKind) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ C D : ℝ, 0 ≤ C → 0 ≤ D →
            ∀ a b : SupportedComplexSourceFactor ε t d,
              a.factor.degree ≤ N → b.factor.degree ≤ M →
                a.factor.bound ≤ C → b.factor.bound ≤ D →
                  ∀ s u : Finset (Fin d),
                    ComplexPhysicalBandSupported s a.factor.value →
                      ComplexPhysicalBandSupported u b.factor.value →
                        ∀ n m : ℕ, ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                          let A := complexSourcePositionOperator Ω hτ
                            (a.layer n).factor.smooth (b.layer m).factor.smooth
                            (a.layer n).source (b.layer m).source k
                          let R := Q * Real.exp (-sourcePositionWordRate ε *
                            ((max n m : ℕ) + (max s.card u.card : ℕ)))
                          IsHilbertSchmidt A ∧
                            hilbertSchmidtNorm A ≤
                              k.amplitude τ * C * D * R * Real.sqrt (relativeHeatMass Ω hfinite) ∧
                            IsTraceClass (positionProjection Ω * A) ∧
                              ‖operatorTrace (positionProjection Ω * A)‖ ≤
                                k.amplitude τ * C * D * R * relativeHeatMass Ω hfinite := by
  obtain ⟨K₀, hK₀, D₀, hD₀, h₀⟩ :=
    uniform_complex_source_layer_position_operators ε hT N M k
  obtain ⟨K₁, hK₁, D₁, hD₁, h₁⟩ :=
    uniform_complex_source_layer_single_position_trace ε hT N M k
  obtain ⟨P, hP, hp⟩ := sourcePositionLayer_polynomial_gain ε N M
  let Q := max (Real.sqrt K₀ * P) (K₁ * P)
  have hQ : 0 ≤ Q := (mul_nonneg (Real.sqrt_nonneg _) hP).trans (le_max_left _ _)
  refine ⟨Q, hQ, max D₀ D₁, hD₀.trans (le_max_left _ _), ?_⟩
  intro d hd Ω hfinite hpos t ht htT C D hC hD a b ha hb haC hbD s u hs hu n m τ hτ
  have hac := ((a.factor.control.mono_degree a.factor.bound_nonneg ha).mono_bound haC)
  have hbc := ((b.factor.control.mono_degree b.factor.bound_nonneg hb).mono_bound hbD)
  have hhs := h₀ d ((le_max_left _ _).trans hd) Ω hfinite hpos t ht htT C D hC hD
    a.factor.value b.factor.value a.source b.source a.factor.smooth b.factor.smooth
    hac hbc s u hs hu n m τ hτ
  have htrace := h₁ d ((le_max_right _ _).trans hd) Ω hfinite hpos t ht htT C D hC hD
    a.factor.value b.factor.value a.source b.source a.factor.smooth b.factor.smooth
    hac hbc s u hs hu n m τ hτ
  have hB := relativeHeatMass_nonneg Ω hfinite hpos
    (hD₀.trans ((le_max_left _ _).trans hd))
  dsimp only
  refine ⟨hhs.1, ?_, htrace.1, ?_⟩
  · have hsq := hhs.2
    have he : (-fullWeightExponent ε * (max n m : ℕ) / 4 -
        (max s.card u.card : ℕ) / 64) / 2 =
        -fullWeightExponent ε * (max n m : ℕ) / 8 -
          (max s.card u.card : ℕ) / 128 := by ring
    have hsquare : k.amplitude τ ^ 2 * C ^ 2 * D ^ 2 *
        ((n : ℝ) + 3) ^ (2 * N) * ((m : ℝ) + 3) ^ (2 * M) * K₀ =
        (k.amplitude τ * C * D * ((n : ℝ) + 3) ^ N * ((m : ℝ) + 3) ^ M) ^ 2 * K₀ := by
      simp only [mul_pow, ← pow_mul]
      ring
    rw [hsquare] at hsq
    have hn := hilbertSchmidtNorm_le_sqrt_exponential
      (by have h := k.amplitude_nonneg τ; positivity) hK₀ hB hsq
    rw [he] at hn
    apply hn.trans
    calc
      _ = (k.amplitude τ * C * D * Real.sqrt K₀ * Real.sqrt (relativeHeatMass Ω hfinite)) *
        (((n : ℝ) + 3) ^ N * ((m : ℝ) + 3) ^ M *
          Real.exp (-fullWeightExponent ε * (max n m : ℕ) / 8 -
            (max s.card u.card : ℕ) / 128)) := by ring
      _ ≤ (k.amplitude τ * C * D * Real.sqrt K₀ * Real.sqrt (relativeHeatMass Ω hfinite)) *
        (P * Real.exp (-sourcePositionWordRate ε *
          ((max n m : ℕ) + (max s.card u.card : ℕ)))) :=
        mul_le_mul_of_nonneg_left (hp n m _) (by have h := k.amplitude_nonneg τ; positivity)
      _ = (k.amplitude τ * C * D * Real.sqrt (relativeHeatMass Ω hfinite)) *
        (Real.sqrt K₀ * P * Real.exp (-sourcePositionWordRate ε *
          ((max n m : ℕ) + (max s.card u.card : ℕ)))) := by ring
      _ ≤ (k.amplitude τ * C * D * Real.sqrt (relativeHeatMass Ω hfinite)) *
        (Q * Real.exp (-sourcePositionWordRate ε *
          ((max n m : ℕ) + (max s.card u.card : ℕ)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
          (by have h := k.amplitude_nonneg τ; positivity)
      _ = _ := by ring
  · apply htrace.2.trans
    calc
      _ = (k.amplitude τ * C * D * K₁ * relativeHeatMass Ω hfinite) *
        (((n : ℝ) + 3) ^ N * ((m : ℝ) + 3) ^ M *
          Real.exp (-fullWeightExponent ε * (max n m : ℕ) / 8 -
            (max s.card u.card : ℕ) / 128)) := by ring
      _ ≤ (k.amplitude τ * C * D * K₁ * relativeHeatMass Ω hfinite) *
        (P * Real.exp (-sourcePositionWordRate ε *
          ((max n m : ℕ) + (max s.card u.card : ℕ)))) :=
        mul_le_mul_of_nonneg_left (hp n m _) (by have h := k.amplitude_nonneg τ; positivity)
      _ = (k.amplitude τ * C * D * relativeHeatMass Ω hfinite) *
        (K₁ * P * Real.exp (-sourcePositionWordRate ε *
          ((max n m : ℕ) + (max s.card u.card : ℕ)))) := by ring
      _ ≤ (k.amplitude τ * C * D * relativeHeatMass Ω hfinite) *
        (Q * Real.exp (-sourcePositionWordRate ε *
          ((max n m : ℕ) + (max s.card u.card : ℕ)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
          (by have h := k.amplitude_nonneg τ; positivity)
      _ = _ := by ring

end HighDimensionalNeumannPolya
