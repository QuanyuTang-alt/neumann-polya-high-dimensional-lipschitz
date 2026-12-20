module

public import HighDimensionalNeumannPolya.SignedSourceFiniteEstimates

/-!
Both literal continued source models satisfy all six finite-product
estimates. No bound on a source factor is left as an additional premise.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

set_option maxHeartbeats 800000

theorem uniform_ordinarySigned_finite_estimates (ε : ℝ≥0) {a δ T Λ₀ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (hΛ₀ : 0 < Λ₀)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, ∃ hd₀ : 4 ≤ d₀,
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
                            ∀ s w : Finset (Fin d), PhysicalBandSupported s b →
                              PhysicalBandSupported w b →
                                ∀ n : ℕ, n ≤ s.card → n ≤ w.card →
                                  ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                                    let hd2 : 2 ≤ d := by omega
                                    let J := ordinaryInverseRootSourceFactor hd2 ε hδ hδt htT
                                      hl hl2 hε hεδ r hr j hσ hu huε
                                    let v := ordinarySignedHPartSourceFactor hd2 ε ha hδ hδt htT
                                      hl hl2 hε hεδ hΛ₀ hΛ hM r hr j hσ hu huε b hb hv hd hang
                                    SourceFiniteProductEstimates Ω hfinite hτ
                                      (controlledSignedEndpoint ε ha t b hM hb hv hd J)
                                      (controlledSignedXEndpoint ε ha t b hM hb hv hd J)
                                      (controlledSignedH ε ha t) (controlledSignedWeightPart ε t) v
                                      (Q * (1 + M) ^ 10 * u⁻¹ ^ 10 *
                                        Real.exp (-sourceColumnWordRate ε * (n : ℝ))) := by
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ := uniform_controlledSigned_parameter_estimates ε ha
    (by positivity : 0 < δ / 2) (sourceOrdinaryDenominatorConstant_nonneg ε T)
    (by positivity : 0 < 3 / 50 * δ) hΛ₀ hT
  refine ⟨Q, hQ, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos t l u σ Λ M hδt htT hl hl2 hu hΛ hM r hr j hσ
    huε b hb hv hd hang s w hbs hbw n hns hnw τ hτ
  have hd2 : 2 ≤ d := by omega
  have hu1 : u ≤ 1 := by
    have h := huε.trans ((mul_le_mul_of_nonneg_left
      (decayWeight_le_one j.val) ε.coe_nonneg).trans_eq (mul_one _))
    exact h.trans (hε.trans (by norm_num))
  let J := ordinaryInverseRootSourceFactor hd2 ε hδ hδt htT hl hl2 hε hεδ
    r hr j hσ hu huε
  let v := ordinarySignedHPartSourceFactor hd2 ε ha hδ hδt htT hl hl2 hε hεδ
    hΛ₀ hΛ hM r hr j hσ hu huε b hb hv hd hang
  have hvb : v.factor.bound ≤ signedScalarRelativeControlConstant ε a ha M (δ / 2)
      (sourceOrdinaryDenominatorConstant ε T) ((3 / 50 * δ) * u) Λ₀ + 1 := le_rfl
  exact h₀ d hdim Ω hfinite hpos t (hδ.le.trans hδt) htT M u hM hu hu1 b hb hv hd J
    (by norm_num [J, ordinaryInverseRootSourceFactor])
    le_rfl v (by norm_num [v, ordinarySignedHPartSourceFactor]) hvb s w hbs
    (ordinarySignedHPartSourceFactor_band hd2 ε ha hδ hδt htT hl hl2 hε hεδ
      hΛ₀ hΛ hM r hr j hσ hu huε b hb hv hd hang hbw) n hns hnw τ hτ

theorem uniform_centralSigned_finite_estimates (ε : ℝ≥0) {a δ T Λ₀ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (hΛ₀ : 0 < Λ₀)
    (hε : (ε : ℝ) ≤ 1) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, ∃ hd₀ : 4 ≤ d₀,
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
                          ∀ v w : Finset (Fin d), PhysicalBandSupported v b →
                            PhysicalBandSupported w b →
                              ∀ n : ℕ, n ≤ v.card → n ≤ w.card →
                                ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                                  let hd2 : 2 ≤ d := by omega
                                  let huabs : |u| ≤ 1 / 2 := by rwa [abs_of_pos hu]
                                  let J := centralInverseRootSourceFactor hd2 ε hδ hδt htT
                                    hs hs2 hε r hr huabs
                                  let z := centralSignedHPartSourceFactor hd2 ε ha hδ hδt htT
                                    hs hs2 hu hu2 hε hΛ₀ hΛ hM r hr b hb hv hd hang
                                  SourceFiniteProductEstimates Ω hfinite hτ
                                    (controlledSignedEndpoint ε ha t b hM hb hv hd J)
                                    (controlledSignedXEndpoint ε ha t b hM hb hv hd J)
                                    (controlledSignedH ε ha t) (controlledSignedWeightPart ε t) z
                                    (Q * (1 + M) ^ 10 * u⁻¹ ^ 10 *
                                      Real.exp (-sourceColumnWordRate ε * (n : ℝ))) := by
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ := uniform_controlledSigned_parameter_estimates ε ha hδ
    (sourceCentralDenominatorConstant_nonneg ε T) (by norm_num : (0 : ℝ) < 1) hΛ₀ hT
  refine ⟨Q, hQ, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos t s u Λ M hδt htT hs hs2 hu hu2 hΛ hM r hr
    b hb hv hd hang v w hbv hbw n hnv hnw τ hτ
  have hd2 : 2 ≤ d := by omega
  have huabs : |u| ≤ 1 / 2 := by rwa [abs_of_pos hu]
  let J := centralInverseRootSourceFactor hd2 ε hδ hδt htT hs hs2 hε r hr huabs
  let z := centralSignedHPartSourceFactor hd2 ε ha hδ hδt htT hs hs2 hu hu2
    hε hΛ₀ hΛ hM r hr b hb hv hd hang
  have hvb : z.factor.bound ≤ signedScalarRelativeControlConstant ε a ha M δ
      (sourceCentralDenominatorConstant ε T) (1 * u) Λ₀ + 1 := by
    rw [one_mul]
    exact le_rfl
  exact h₀ d hdim Ω hfinite hpos t (hδ.le.trans hδt) htT M u hM hu
    (hu2.trans (by norm_num)) b hb hv hd J
    (by norm_num [J, centralInverseRootSourceFactor])
    le_rfl z (by norm_num [z, centralSignedHPartSourceFactor]) hvb v w hbv
    (centralSignedHPartSourceFactor_band hd2 ε ha hδ hδt htT hs hs2 hu hu2 hε
      hΛ₀ hΛ hM r hr b hb hv hd hang hbw) n hnv hnw τ hτ

end HighDimensionalNeumannPolya
