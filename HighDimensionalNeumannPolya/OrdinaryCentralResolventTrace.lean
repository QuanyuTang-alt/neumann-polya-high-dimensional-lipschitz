module

public import HighDimensionalNeumannPolya.UniformSourceResolventTrace
public import HighDimensionalNeumannPolya.OrdinaryCentralFiniteEstimates
public import HighDimensionalNeumannPolya.ControlledSignedResolvents

/-!
Uniform trace errors for both literal signed analytic continuations.
The constants and dimension thresholds precede all boundary parameters.
No finite-product, scalar-resolvent, or weighted-resolvent estimate is
assumed: each is supplied by the corresponding actual model theorem.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

set_option maxHeartbeats 1000000

theorem uniform_ordinarySigned_resolvent_trace_estimate (ε : ℝ≥0) {a δ T Λ₀ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (hΛ₀ : 0 < Λ₀)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, ∃ hd₀ : 4 ≤ d₀,
      ∀ d : ℕ, ∀ hdim : d₀ ≤ d,
        ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
          0 < volume (Ω : Set (Point d)) →
            ∀ t l u σ Λ M : ℝ, ∀ hδt : δ ≤ t, ∀ htT : t ≤ T,
              ∀ hl : 0 ≤ l, ∀ hl2 : l ≤ 2, ∀ hu : 0 < u,
                ∀ hΛ : Λ₀ ≤ Λ, ∀ hM : 0 ≤ M,
                  ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
                    ∀ j : Fin d, ∀ hσ : |σ| = 1, ∀ huε : u ≤ ε * decayWeight j.val,
                      ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b,
                        ∀ hv : ∀ y, |b y| ≤ 1, ∀ hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M,
                          ∀ hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j,
                            (∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0) →
                              ∀ s w : Finset (Fin d), PhysicalBandSupported s b →
                                PhysicalBandSupported w b →
                                  ∀ n : ℕ, n ≤ s.card → n ≤ w.card →
                                    ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                                      let hd2 : 2 ≤ d := by omega
                                      let J := ordinaryInverseRootSourceFactor hd2 ε hδ hδt htT
                                        hl hl2 hε hεδ r hr j hσ hu huε
                                      let v := ordinarySignedHPartSourceFactor hd2 ε ha hδ hδt htT
                                        hl hl2 hε hεδ hΛ₀ hΛ hM r hr j hσ hu huε b hb hv hd hang
                                      SourceRelativeResolventTraceEstimate Ω hfinite hτ
                                        (controlledSignedEndpoint ε ha t b hM hb hv hd J)
                                        (controlledSignedXEndpoint ε ha t b hM hb hv hd J)
                                        (controlledSignedH ε ha t) v Λ
                                        (Λ⁻¹ * C * (1 + M) ^ 20 * u⁻¹ ^ 21 *
                                          Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
                                            relativeHeatMass Ω hfinite) := by
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ :=
    uniform_ordinarySigned_finite_estimates ε ha hδ hT hΛ₀ hε hεδ
  let K : ℝ := (T + 3) ^ 2 / (3 / 50 * δ)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨uniformSignedResolventErrorConstant Q K Λ₀,
    uniformSignedResolventErrorConstant_nonneg hQ hK hΛ₀, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos t l u σ Λ M hδt htT hl hl2 hu hΛ hM r hr j hσ huε
    b hb hv hd hang hsource s w hbs hbw n hns hnw τ hτ
  have hd2 : 2 ≤ d := by omega
  let J := ordinaryInverseRootSourceFactor hd2 ε hδ hδt htT hl hl2 hε hεδ
    r hr j hσ hu huε
  let v := ordinarySignedHPartSourceFactor hd2 ε ha hδ hδt htT hl hl2 hε hεδ
    hΛ₀ hΛ hM r hr j hσ hu huε b hb hv hd hang
  have he := h₀ d hdim Ω hfinite hpos t l u σ Λ M hδt htT hl hl2 hu hΛ hM
    r hr j hσ huε b hb hv hd hang s w hbs hbw n hns hnw τ hτ
  have hscalar := ordinarySignedHPartSourceFactor_relativeResolvent hd2 ε ha hδ hδt htT
    hl hl2 hε hεδ hΛ₀ hΛ hM r hr j hσ hu huε b hb hv hd hang
  dsimp only at hscalar
  rw [controlledSignedNu_operator] at hscalar
  have hR := controlledOrdinarySignedNumerator_resolvent hd2 Ω hfinite hτ ε ha hδ hδt
    htT hl hl2 (hΛ₀.trans_le hΛ) hε hεδ hM r hr j hσ hu huε b hb hv hd hsource hang
  have hweight : ‖Ring.inverse (1 + (controlledSignedWeightPart ε t).symbol.operator volume) *
      relativeResolvent ((Λ⁻¹ : ℂ) • sourceThreeWeightNumerator Ω hτ
        (controlledSignedEndpoint ε ha t b hM hb hv hd J)
        (controlledSignedXEndpoint ε ha t b hM hb hv hd J) (controlledSignedH ε ha t)) *
          Ring.inverse (1 + (controlledSignedWeightPart ε t).symbol.operator volume)‖ ≤ K * u⁻¹ := by
    apply hR.2.trans
    have hsq : (t + 3) ^ 2 ≤ (T + 3) ^ 2 := by
      apply pow_le_pow_left₀ (by linarith) (by linarith)
    calc
      _ ≤ (T + 3) ^ 2 / (3 / 50 * δ * u) :=
        div_le_div_of_nonneg_right hsq (by positivity)
      _ = K * u⁻¹ := by
        simp only [K, div_eq_mul_inv, mul_inv_rev]
        ring
  have hu1 : u ≤ 1 := by
    have h := huε.trans ((mul_le_mul_of_nonneg_left
      (decayWeight_le_one j.val) ε.coe_nonneg).trans_eq (mul_one _))
    exact h.trans (hε.trans (by norm_num))
  exact sourceFiniteProductEstimates_uniform_resolvent_trace_error Ω hfinite hτ
    (controlledSignedEndpoint ε ha t b hM hb hv hd J)
    (controlledSignedXEndpoint ε ha t b hM hb hv hd J)
    (controlledSignedH ε ha t) (controlledSignedWeightPart ε t) v hΛ₀ hΛ hQ hK hM
    hu hu1 n (relativeHeatMass_nonneg Ω hfinite hpos (by omega)) he hR.1
    hscalar.1 hscalar.2 (controlledSignedWeight_isUnit ε t) hweight

theorem uniform_centralSigned_resolvent_trace_estimate (ε : ℝ≥0) {a δ T Λ₀ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (hΛ₀ : 0 < Λ₀)
    (hε : (ε : ℝ) ≤ 1 / 1000) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, ∃ hd₀ : 4 ≤ d₀,
      ∀ d : ℕ, ∀ hdim : d₀ ≤ d,
        ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
          0 < volume (Ω : Set (Point d)) →
            ∀ t s u Λ M : ℝ, ∀ hδt : δ ≤ t, ∀ htT : t ≤ T,
              ∀ hs : 0 ≤ s, ∀ hs2 : s ≤ 2, ∀ hu : 0 < u, ∀ hu2 : u ≤ 1 / 2,
                ∀ hΛ : Λ₀ ≤ Λ, ∀ hM : 0 ≤ M,
                  ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
                    ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b,
                      ∀ hv : ∀ y, |b y| ≤ 1, ∀ hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M,
                        ∀ hang : ∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5,
                          (∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0) →
                            ∀ v w : Finset (Fin d), PhysicalBandSupported v b →
                              PhysicalBandSupported w b →
                                ∀ n : ℕ, n ≤ v.card → n ≤ w.card →
                                  ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                                    let hd2 : 2 ≤ d := by omega
                                    let huabs : |u| ≤ 1 / 2 := by rwa [abs_of_pos hu]
                                    let J := centralInverseRootSourceFactor hd2 ε hδ hδt htT
                                      hs hs2 (hε.trans (by norm_num)) r hr huabs
                                    let z := centralSignedHPartSourceFactor hd2 ε ha hδ hδt htT
                                      hs hs2 hu hu2 (hε.trans (by norm_num))
                                      hΛ₀ hΛ hM r hr b hb hv hd hang
                                    SourceRelativeResolventTraceEstimate Ω hfinite hτ
                                      (controlledSignedEndpoint ε ha t b hM hb hv hd J)
                                      (controlledSignedXEndpoint ε ha t b hM hb hv hd J)
                                      (controlledSignedH ε ha t) z Λ
                                      (Λ⁻¹ * C * (1 + M) ^ 20 * u⁻¹ ^ 21 *
                                        Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
                                          relativeHeatMass Ω hfinite) := by
  have hε1 : (ε : ℝ) ≤ 1 := hε.trans (by norm_num)
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ :=
    uniform_centralSigned_finite_estimates ε ha hδ hT hΛ₀ hε1
  let K : ℝ := (T + 3) ^ 2
  have hK : 0 ≤ K := sq_nonneg _
  refine ⟨uniformSignedResolventErrorConstant Q K Λ₀,
    uniformSignedResolventErrorConstant_nonneg hQ hK hΛ₀, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos t s u Λ M hδt htT hs hs2 hu hu2 hΛ hM r hr
    b hb hv hd hang hsource v w hbv hbw n hnv hnw τ hτ
  have hd2 : 2 ≤ d := by omega
  have huabs : |u| ≤ 1 / 2 := by rwa [abs_of_pos hu]
  let J := centralInverseRootSourceFactor hd2 ε hδ hδt htT hs hs2 hε1 r hr huabs
  let z := centralSignedHPartSourceFactor hd2 ε ha hδ hδt htT hs hs2 hu hu2 hε1
    hΛ₀ hΛ hM r hr b hb hv hd hang
  have he := h₀ d hdim Ω hfinite hpos t s u Λ M hδt htT hs hs2 hu hu2 hΛ hM
    r hr b hb hv hd hang v w hbv hbw n hnv hnw τ hτ
  have hscalar := centralSignedHPartSourceFactor_relativeResolvent hd2 ε ha hδ hδt htT
    hs hs2 hu hu2 hε1 hΛ₀ hΛ hM r hr b hb hv hd hang
  dsimp only at hscalar
  rw [controlledSignedNu_operator] at hscalar
  have hR := controlledCentralSignedNumerator_resolvent hd2 Ω hfinite hτ ε ha hδ hδt
    htT hs hs2 (hΛ₀.trans_le hΛ) hε hu hu2 hM r hr b hb hv hd hsource hang
  have hweight : ‖Ring.inverse (1 + (controlledSignedWeightPart ε t).symbol.operator volume) *
      relativeResolvent ((Λ⁻¹ : ℂ) • sourceThreeWeightNumerator Ω hτ
        (controlledSignedEndpoint ε ha t b hM hb hv hd J)
        (controlledSignedXEndpoint ε ha t b hM hb hv hd J) (controlledSignedH ε ha t)) *
          Ring.inverse (1 + (controlledSignedWeightPart ε t).symbol.operator volume)‖ ≤ K * u⁻¹ := by
    apply hR.2.trans
    have hsq : (t + 3) ^ 2 ≤ (T + 3) ^ 2 := by
      apply pow_le_pow_left₀ (by linarith) (by linarith)
    exact (div_le_div_of_nonneg_right hsq hu.le).trans_eq (by
      simp only [K, div_eq_mul_inv])
  exact sourceFiniteProductEstimates_uniform_resolvent_trace_error Ω hfinite hτ
    (controlledSignedEndpoint ε ha t b hM hb hv hd J)
    (controlledSignedXEndpoint ε ha t b hM hb hv hd J)
    (controlledSignedH ε ha t) (controlledSignedWeightPart ε t) z hΛ₀ hΛ hQ hK hM
    hu (hu2.trans (by norm_num)) n (relativeHeatMass_nonneg Ω hfinite hpos (by omega))
    he hR.1 hscalar.1 hscalar.2 (controlledSignedWeight_isUnit ε t) hweight

end HighDimensionalNeumannPolya
