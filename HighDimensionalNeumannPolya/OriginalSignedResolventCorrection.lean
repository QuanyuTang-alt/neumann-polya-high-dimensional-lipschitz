module

public import HighDimensionalNeumannPolya.SourceResolventCorrection
public import HighDimensionalNeumannPolya.OrdinaryCentralFiniteEstimates
public import HighDimensionalNeumannPolya.ControlledSignedResolvents
public import HighDimensionalNeumannPolya.OriginalCutoffInterpolation

/-!
Both literal signed continuations satisfy the uncompressed weighted
Hilbert--Schmidt estimate used in the spatial cutoff proof. All finite
products, genuine inverses and weight contractions are proved by the
actual models. The constant and dimension threshold precede all
boundary and angular parameters.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem sourceFiniteProductEstimates_uniform_weighted_correction
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    {τ : ℝ≥0} (hτ : 0 < τ) {ε : ℝ≥0} {t Λ Q K M u : ℝ}
    (a x h f v : SupportedComplexSourceFactor ε t d)
    (hΛ : 0 < Λ) (hK : 0 ≤ K) (hu : 0 < u) (n : ℕ)
    (he : SourceFiniteProductEstimates Ω hfinite hτ a x h f v
      (Q * (1 + M) ^ 10 * u⁻¹ ^ 10 * Real.exp (-sourceColumnWordRate ε * (n : ℝ))))
    (hT : IsUnit (1 - (Λ⁻¹ : ℂ) • sourceThreeWeightNumerator Ω hτ a x h))
    (hν : IsUnit (1 - (Λ⁻¹ : ℂ) • threeWeightReference (a.symbol.operator volume)
      (x.symbol.operator volume) (h.symbol.operator volume)))
    (hG : relativeResolvent ((Λ⁻¹ : ℂ) • threeWeightReference (a.symbol.operator volume)
      (x.symbol.operator volume) (h.symbol.operator volume)) = 1 + v.symbol.operator volume)
    (hF : IsUnit (1 + f.symbol.operator volume))
    (hFi : ‖Ring.inverse (1 + f.symbol.operator volume)‖ ≤ 1)
    (hR : ‖Ring.inverse (1 + f.symbol.operator volume) *
      relativeResolvent ((Λ⁻¹ : ℂ) • sourceThreeWeightNumerator Ω hτ a x h) *
        Ring.inverse (1 + f.symbol.operator volume)‖ ≤ K * u⁻¹) :
    let F := 1 + f.symbol.operator volume
    let D := Ring.inverse F *
      (relativeResolvent ((Λ⁻¹ : ℂ) • sourceThreeWeightNumerator Ω hτ a x h) -
        1 - positionProjection Ω * v.symbol.operator volume) * Ring.inverse F
    IsHilbertSchmidt D ∧ hilbertSchmidtNorm D ≤
      Λ⁻¹ * (2 * Q * K) * (1 + M) ^ 10 * u⁻¹ ^ 11 *
        Real.exp (-sourceColumnWordRate ε * (n : ℝ)) * Real.sqrt (relativeHeatMass Ω hfinite) := by
  have hnorm : ‖(Λ⁻¹ : ℂ)‖ = Λ⁻¹ := by
    simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΛ]
  obtain ⟨hD, hb⟩ := sourceFiniteProductEstimates_weighted_correction Ω hfinite hτ
    a x h f v (mul_nonneg hK (inv_nonneg.mpr hu.le)) he (Λ⁻¹ : ℂ)
    hT hν hG hF hFi hR
  refine ⟨hD, hb.trans_eq ?_⟩
  rw [hnorm]
  ring

set_option maxHeartbeats 1000000 in
theorem uniform_ordinarySigned_weighted_correction (ε : ℝ≥0) {a δ T Λ₀ : ℝ}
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
                                      let F := 1 + (controlledSignedWeightPart ε t).symbol.operator volume
                                      let R := relativeResolvent ((Λ⁻¹ : ℂ) •
                                        sourceThreeWeightNumerator Ω hτ
                                          (controlledSignedEndpoint ε ha t b hM hb hv hd J)
                                          (controlledSignedXEndpoint ε ha t b hM hb hv hd J)
                                          (controlledSignedH ε ha t))
                                      let D := Ring.inverse F *
                                        (R - 1 - positionProjection Ω * v.symbol.operator volume) * Ring.inverse F
                                      IsHilbertSchmidt D ∧ hilbertSchmidtNorm D ≤
                                        Λ⁻¹ * C * (1 + M) ^ 10 * u⁻¹ ^ 11 *
                                          Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
                                            Real.sqrt (relativeHeatMass Ω hfinite) := by
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ :=
    uniform_ordinarySigned_finite_estimates ε ha hδ hT hΛ₀ hε hεδ
  let K : ℝ := (T + 3) ^ 2 / (3 / 50 * δ)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨2 * Q * K, by positivity, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos t l u σ Λ M hδt htT hl hl2 hu hΛ hM
    r hr j hσ huε b hb hv hd hang hsource s w hbs hbw n hns hnw τ hτ
  have hd2 : 2 ≤ d := by omega
  let J := ordinaryInverseRootSourceFactor hd2 ε hδ hδt htT hl hl2 hε hεδ r hr j hσ hu huε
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
  have hweighted : ‖Ring.inverse (1 + (controlledSignedWeightPart ε t).symbol.operator volume) *
      relativeResolvent ((Λ⁻¹ : ℂ) • sourceThreeWeightNumerator Ω hτ
        (controlledSignedEndpoint ε ha t b hM hb hv hd J)
        (controlledSignedXEndpoint ε ha t b hM hb hv hd J) (controlledSignedH ε ha t)) *
          Ring.inverse (1 + (controlledSignedWeightPart ε t).symbol.operator volume)‖ ≤ K * u⁻¹ := by
    apply hR.2.trans
    have hsq : (t + 3) ^ 2 ≤ (T + 3) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc
      _ ≤ (T + 3) ^ 2 / (3 / 50 * δ * u) :=
        div_le_div_of_nonneg_right hsq (by positivity)
      _ = K * u⁻¹ := by simp only [K, div_eq_mul_inv, mul_inv_rev]; ring
  have hFi : ‖Ring.inverse (1 + (controlledSignedWeightPart (d := d) ε t).symbol.operator volume)‖ ≤ 1 := by
    rw [controlledSignedWeightPart_operator]
    exact originalAnalyticWeight_inverse_norm_le_one ε _ t
  exact sourceFiniteProductEstimates_uniform_weighted_correction Ω hfinite hτ
    (controlledSignedEndpoint ε ha t b hM hb hv hd J)
    (controlledSignedXEndpoint ε ha t b hM hb hv hd J)
    (controlledSignedH ε ha t) (controlledSignedWeightPart ε t) v (hΛ₀.trans_le hΛ)
    hK hu n he hR.1 hscalar.1 hscalar.2 (controlledSignedWeight_isUnit ε t) hFi hweighted

set_option maxHeartbeats 1000000 in
theorem uniform_centralSigned_weighted_correction (ε : ℝ≥0) {a δ T Λ₀ : ℝ}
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
                                    let F := 1 + (controlledSignedWeightPart ε t).symbol.operator volume
                                    let R := relativeResolvent ((Λ⁻¹ : ℂ) • sourceThreeWeightNumerator Ω hτ
                                      (controlledSignedEndpoint ε ha t b hM hb hv hd J)
                                      (controlledSignedXEndpoint ε ha t b hM hb hv hd J)
                                      (controlledSignedH ε ha t))
                                    let D := Ring.inverse F *
                                      (R - 1 - positionProjection Ω * z.symbol.operator volume) * Ring.inverse F
                                    IsHilbertSchmidt D ∧ hilbertSchmidtNorm D ≤
                                      Λ⁻¹ * C * (1 + M) ^ 10 * u⁻¹ ^ 11 *
                                        Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
                                          Real.sqrt (relativeHeatMass Ω hfinite) := by
  have hε1 : (ε : ℝ) ≤ 1 := hε.trans (by norm_num)
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ := uniform_centralSigned_finite_estimates ε ha hδ hT hΛ₀ hε1
  let K : ℝ := (T + 3) ^ 2
  have hK : 0 ≤ K := sq_nonneg _
  refine ⟨2 * Q * K, by positivity, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos t s u Λ M hδt htT hs hs2 hu hu2 hΛ hM
    r hr b hb hv hd hang hsource v w hbv hbw n hnv hnw τ hτ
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
  have hweighted : ‖Ring.inverse (1 + (controlledSignedWeightPart ε t).symbol.operator volume) *
      relativeResolvent ((Λ⁻¹ : ℂ) • sourceThreeWeightNumerator Ω hτ
        (controlledSignedEndpoint ε ha t b hM hb hv hd J)
        (controlledSignedXEndpoint ε ha t b hM hb hv hd J) (controlledSignedH ε ha t)) *
          Ring.inverse (1 + (controlledSignedWeightPart ε t).symbol.operator volume)‖ ≤ K * u⁻¹ := by
    apply hR.2.trans
    have hsq : (t + 3) ^ 2 ≤ (T + 3) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    exact (div_le_div_of_nonneg_right hsq hu.le).trans_eq
      (by simp only [K, div_eq_mul_inv])
  have hFi : ‖Ring.inverse (1 + (controlledSignedWeightPart (d := d) ε t).symbol.operator volume)‖ ≤ 1 := by
    rw [controlledSignedWeightPart_operator]
    exact originalAnalyticWeight_inverse_norm_le_one ε _ t
  exact sourceFiniteProductEstimates_uniform_weighted_correction Ω hfinite hτ
    (controlledSignedEndpoint ε ha t b hM hb hv hd J)
    (controlledSignedXEndpoint ε ha t b hM hb hv hd J)
    (controlledSignedH ε ha t) (controlledSignedWeightPart ε t) z (hΛ₀.trans_le hΛ)
    hK hu n he hR.1 hscalar.1 hscalar.2 (controlledSignedWeight_isUnit ε t) hFi hweighted

end HighDimensionalNeumannPolya
