module

public import HighDimensionalNeumannPolya.ShiftedOrdinaryControlledModel
public import HighDimensionalNeumannPolya.SignedSourceFiniteEstimates
public import HighDimensionalNeumannPolya.UniformSourceResolventTrace

/-!
Dimension-uniform finite products and relative-resolvent trace errors for
the actual shifted ordinary continuation. The constants are chosen before
the dimension, domain, frozen translation and all angular parameters.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

set_option maxHeartbeats 1000000

theorem uniform_ordinaryShiftedSigned_finite_estimates (ε : ℝ≥0) {a δ T Λ₀ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (hΛ₀ : 0 < Λ₀)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, ∃ hd₀ : 4 ≤ d₀,
      ∀ d : ℕ, ∀ hdim : d₀ ≤ d,
        ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
          0 < volume (Ω : Set (Point d)) →
            ∀ t l s u σ Λ M : ℝ, ∀ hδt : δ ≤ t, ∀ htT : t ≤ T,
              ∀ hl : 0 ≤ l, ∀ hl₂ : l ≤ 2, ∀ hu : 0 < u,
                ∀ hΛ : Λ₀ ≤ Λ, ∀ hM : 0 ≤ M,
                  ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
                    ∀ j : Fin d, ∀ hσ : |σ| = 1, ∀ hs : |s| ≤ ε * decayWeight j.val,
                      ∀ huε : u ≤ ε * decayWeight j.val,
                        ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b,
                          ∀ hv : ∀ y, |b y| ≤ 1, ∀ hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M,
                            ∀ hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j,
                              ∀ v w : Finset (Fin d), PhysicalBandSupported v b →
                                PhysicalBandSupported w b →
                                  ∀ n : ℕ, n ≤ v.card → n ≤ w.card →
                                    ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                                      let hd₂ : 2 ≤ d := by omega
                                      let J := ordinaryShiftedInverseRootSourceFactor hd₂ ε hδ hδt
                                        htT hl hl₂ hε hεδ r hr j hσ hs hu huε
                                      let z := ordinaryShiftedSignedHPartSourceFactor hd₂ ε ha hδ
                                        hδt htT hl hl₂ hε hεδ hΛ₀ hΛ hM r hr j hσ hs hu huε
                                          b hb hv hd hang
                                      SourceFiniteProductEstimates Ω hfinite hτ
                                        (controlledSignedEndpoint ε ha t b hM hb hv hd J)
                                        (controlledSignedXEndpoint ε ha t b hM hb hv hd J)
                                        (controlledSignedH ε ha t) (controlledSignedWeightPart ε t) z
                                        (Q * (1 + M) ^ 10 * u⁻¹ ^ 10 *
                                          Real.exp (-sourceColumnWordRate ε * (n : ℝ))) := by
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ := uniform_controlledSigned_parameter_estimates ε ha
    (by positivity : 0 < δ / 2) (sourceOrdinaryShiftedDenominatorConstant_nonneg ε T)
    (by positivity : 0 < 3 / 50 * δ) hΛ₀ hT
  refine ⟨Q, hQ, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos t l s u σ Λ M hδt htT hl hl₂ hu hΛ hM
    r hr j hσ hs huε b hb hv hd hang v w hbv hbw n hnv hnw τ hτ
  have hd₂ : 2 ≤ d := by omega
  have hu₁ : u ≤ 1 := by
    have h := huε.trans ((mul_le_mul_of_nonneg_left
      (decayWeight_le_one j.val) ε.coe_nonneg).trans_eq (mul_one _))
    exact h.trans (hε.trans (by norm_num))
  let J := ordinaryShiftedInverseRootSourceFactor hd₂ ε hδ hδt htT hl hl₂ hε hεδ
    r hr j hσ hs hu huε
  let z := ordinaryShiftedSignedHPartSourceFactor hd₂ ε ha hδ hδt htT hl hl₂ hε hεδ
    hΛ₀ hΛ hM r hr j hσ hs hu huε b hb hv hd hang
  exact h₀ d hdim Ω hfinite hpos t (hδ.le.trans hδt) htT M u hM hu hu₁ b hb hv hd J
    (by norm_num [J, ordinaryShiftedInverseRootSourceFactor]) le_rfl z
    (by norm_num [z, ordinaryShiftedSignedHPartSourceFactor]) le_rfl v w hbv
    (ordinaryShiftedSignedHPartSourceFactor_band hd₂ ε ha hδ hδt htT hl hl₂ hε hεδ
      hΛ₀ hΛ hM r hr j hσ hs hu huε b hb hv hd hang hbw) n hnv hnw τ hτ

theorem uniform_ordinaryShiftedSigned_resolvent_trace_estimate (ε : ℝ≥0) {a δ T Λ₀ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (hΛ₀ : 0 < Λ₀)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, ∃ hd₀ : 4 ≤ d₀,
      ∀ d : ℕ, ∀ hdim : d₀ ≤ d,
        ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
          0 < volume (Ω : Set (Point d)) →
            ∀ t l s u σ Λ M : ℝ, ∀ hδt : δ ≤ t, ∀ htT : t ≤ T,
              ∀ hl : 0 ≤ l, ∀ hl₂ : l ≤ 2, ∀ hu : 0 < u,
                ∀ hΛ : Λ₀ ≤ Λ, ∀ hM : 0 ≤ M,
                  ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
                    ∀ j : Fin d, ∀ hσ : |σ| = 1, ∀ hs : |s| ≤ ε * decayWeight j.val,
                      ∀ huε : u ≤ ε * decayWeight j.val,
                        ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b,
                          ∀ hv : ∀ y, |b y| ≤ 1, ∀ hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M,
                            ∀ hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j,
                              (∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0) →
                                ∀ v w : Finset (Fin d), PhysicalBandSupported v b →
                                  PhysicalBandSupported w b →
                                    ∀ n : ℕ, n ≤ v.card → n ≤ w.card →
                                      ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                                        let hd₂ : 2 ≤ d := by omega
                                        let J := ordinaryShiftedInverseRootSourceFactor hd₂ ε hδ hδt
                                          htT hl hl₂ hε hεδ r hr j hσ hs hu huε
                                        let z := ordinaryShiftedSignedHPartSourceFactor hd₂ ε ha hδ
                                          hδt htT hl hl₂ hε hεδ hΛ₀ hΛ hM r hr j hσ hs hu huε
                                            b hb hv hd hang
                                        SourceRelativeResolventTraceEstimate Ω hfinite hτ
                                          (controlledSignedEndpoint ε ha t b hM hb hv hd J)
                                          (controlledSignedXEndpoint ε ha t b hM hb hv hd J)
                                          (controlledSignedH ε ha t) z Λ
                                          (Λ⁻¹ * C * (1 + M) ^ 20 * u⁻¹ ^ 21 *
                                            Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
                                              relativeHeatMass Ω hfinite) := by
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ :=
    uniform_ordinaryShiftedSigned_finite_estimates ε ha hδ hT hΛ₀ hε hεδ
  let K : ℝ := (T + 3) ^ 2 / (3 / 50 * δ)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨uniformSignedResolventErrorConstant Q K Λ₀,
    uniformSignedResolventErrorConstant_nonneg hQ hK hΛ₀, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos t l s u σ Λ M hδt htT hl hl₂ hu hΛ hM r hr j hσ hs
    huε b hb hv hd hang hsource v w hbv hbw n hnv hnw τ hτ
  have hd₂ : 2 ≤ d := by omega
  let J := ordinaryShiftedInverseRootSourceFactor hd₂ ε hδ hδt htT hl hl₂ hε hεδ
    r hr j hσ hs hu huε
  let z := ordinaryShiftedSignedHPartSourceFactor hd₂ ε ha hδ hδt htT hl hl₂ hε hεδ
    hΛ₀ hΛ hM r hr j hσ hs hu huε b hb hv hd hang
  have he := h₀ d hdim Ω hfinite hpos t l s u σ Λ M hδt htT hl hl₂ hu hΛ hM
    r hr j hσ hs huε b hb hv hd hang v w hbv hbw n hnv hnw τ hτ
  have hscalar := ordinaryShiftedSignedHPartSourceFactor_relativeResolvent hd₂ ε ha hδ hδt
    htT hl hl₂ hε hεδ hΛ₀ hΛ hM r hr j hσ hs hu huε b hb hv hd hang
  dsimp only at hscalar
  rw [controlledSignedNu_operator] at hscalar
  have hR := controlledOrdinaryShiftedSignedNumerator_resolvent hd₂ Ω hfinite hτ ε ha hδ hδt
    htT hl hl₂ (hΛ₀.trans_le hΛ) hε hεδ hM r hr j hσ hs hu huε b hb hv hd hsource hang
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
  have hu₁ : u ≤ 1 := by
    have h := huε.trans ((mul_le_mul_of_nonneg_left
      (decayWeight_le_one j.val) ε.coe_nonneg).trans_eq (mul_one _))
    exact h.trans (hε.trans (by norm_num))
  exact sourceFiniteProductEstimates_uniform_resolvent_trace_error Ω hfinite hτ
    (controlledSignedEndpoint ε ha t b hM hb hv hd J)
    (controlledSignedXEndpoint ε ha t b hM hb hv hd J)
    (controlledSignedH ε ha t) (controlledSignedWeightPart ε t) z hΛ₀ hΛ hQ hK hM
    hu hu₁ n (relativeHeatMass_nonneg Ω hfinite hpos (by omega)) he hR.1
    hscalar.1 hscalar.2 (controlledSignedWeight_isUnit ε t) hweight

end HighDimensionalNeumannPolya
