module

public import HighDimensionalNeumannPolya.SharedSignedAngularEstimates
public import HighDimensionalNeumannPolya.ShiftedOrdinaryResolventTrace

/-!
Shared scalar reference for shifted ordinary columns with angular weight
`b * g`. The frozen translation is unchanged and the derivative budget is
`M + M'`; constants precede the dimension and all angular parameters.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

set_option maxHeartbeats 1000000

theorem uniform_ordinaryShiftedSigned_shared_angular_estimates (ε : ℝ≥0)
    {a δ T Λ₀ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (hΛ₀ : 0 < Λ₀)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, ∃ hd₀ : 4 ≤ d₀,
      ∀ d : ℕ, ∀ hdim : d₀ ≤ d,
        ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
          0 < volume (Ω : Set (Point d)) →
            ∀ t l x u σ Λ M M' : ℝ, ∀ hδt : δ ≤ t, ∀ htT : t ≤ T,
              ∀ hl : 0 ≤ l, ∀ hl2 : l ≤ 2, ∀ hu : 0 < u,
                ∀ hΛ : Λ₀ ≤ Λ, ∀ hM : 0 ≤ M, ∀ hM' : 0 ≤ M',
                  ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
                    ∀ j : Fin d, ∀ hσ : |σ| = 1,
                      ∀ hx : |x| ≤ ε * decayWeight j.val,
                        ∀ huε : u ≤ ε * decayWeight j.val,
                          ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b,
                            ∀ hvb : ∀ y, |b y| ≤ 1, ∀ hdb : ∀ y, ‖fderiv ℝ b y‖ ≤ M,
                              ∀ hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j,
                                ∀ g : Point d → ℝ, ∀ hg : ContDiff ℝ 1 g,
                                  ∀ hvg : ∀ y, |g y| ≤ 1,
                                    ∀ hdg : ∀ y, ‖fderiv ℝ g y‖ ≤ M',
                                      ∀ v w : Finset (Fin d), PhysicalBandSupported v b →
                                        PhysicalBandSupported w b →
                                          ∀ n : ℕ, n ≤ v.card → n ≤ w.card →
                                            ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                                              let hd2 : 2 ≤ d := by omega
                                              let J := ordinaryShiftedInverseRootSourceFactor hd2 ε
                                                hδ hδt htT hl hl2 hε hεδ r hr j hσ hx hu huε
                                              let z := ordinaryShiftedSignedHPartSourceFactor hd2 ε ha
                                                hδ hδt htT hl hl2 hε hεδ hΛ₀ hΛ hM
                                                  r hr j hσ hx hu huε b hb hvb hdb hang
                                              SourceFiniteProductEstimates Ω hfinite hτ
                                                (controlledSignedEndpoint ε ha t (fun y => b y * g y)
                                                  (add_nonneg hM hM') (hb.mul hg)
                                                    (angularProduct_abs_le_one hvb hvg)
                                                    (angularProduct_fderiv_le hb hg hdb hdg hvb hvg) J)
                                                (controlledSignedXEndpoint ε ha t (fun y => b y * g y)
                                                  (add_nonneg hM hM') (hb.mul hg)
                                                    (angularProduct_abs_le_one hvb hvg)
                                                    (angularProduct_fderiv_le hb hg hdb hdg hvb hvg) J)
                                                (controlledSignedH ε ha t) (controlledSignedWeightPart ε t) z
                                                (Q * (1 + (M + M')) ^ 10 * u⁻¹ ^ 10 *
                                                  Real.exp (-sourceColumnWordRate ε * (n : ℝ))) := by
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ := uniform_controlledSigned_parameter_estimates ε ha
    (by positivity : 0 < δ / 2) (sourceOrdinaryShiftedDenominatorConstant_nonneg ε T)
    (by positivity : 0 < 3 / 50 * δ) hΛ₀ hT
  refine ⟨Q, hQ, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos t l x u σ Λ M M' hδt htT hl hl2 hu hΛ hM hM'
    r hr j hσ hx huε b hb hvb hdb hang g hg hvg hdg v w hbv hbw n hnv hnw τ hτ
  have hd2 : 2 ≤ d := by omega
  have hu1 : u ≤ 1 := (huε.trans ((mul_le_mul_of_nonneg_left
    (decayWeight_le_one j.val) ε.coe_nonneg).trans_eq (mul_one _))).trans
      (hε.trans (by norm_num))
  let J := ordinaryShiftedInverseRootSourceFactor hd2 ε hδ hδt htT hl hl2 hε hεδ
    r hr j hσ hx hu huε
  let z := ordinaryShiftedSignedHPartSourceFactor hd2 ε ha hδ hδt htT hl hl2 hε hεδ
    hΛ₀ hΛ hM r hr j hσ hx hu huε b hb hvb hdb hang
  have hz : z.factor.bound ≤ signedScalarRelativeControlConstant ε a ha (M + M') (δ / 2)
      (sourceOrdinaryShiftedDenominatorConstant ε T) ((3 / 50 * δ) * u) Λ₀ + 1 := by
    change signedScalarRelativeControlConstant ε a ha M _ _ _ _ + 1 ≤ _
    exact add_le_add (signedScalarRelativeControlConstant_mono ha hM
      (le_add_of_nonneg_right hM') (by positivity)
        (sourceOrdinaryShiftedDenominatorConstant_nonneg ε T) hΛ₀) le_rfl
  exact h₀ d hdim Ω hfinite hpos t (hδ.le.trans hδt) htT (M + M') u
    (add_nonneg hM hM') hu hu1 (fun y => b y * g y) (hb.mul hg)
      (angularProduct_abs_le_one hvb hvg) (angularProduct_fderiv_le hb hg hdb hdg hvb hvg)
      J (by norm_num [J, ordinaryShiftedInverseRootSourceFactor]) le_rfl z
      (by norm_num [z, ordinaryShiftedSignedHPartSourceFactor]) hz v w (hbv.mul_right g)
      (ordinaryShiftedSignedHPartSourceFactor_band hd2 ε ha hδ hδt htT hl hl2 hε hεδ
        hΛ₀ hΛ hM r hr j hσ hx hu huε b hb hvb hdb hang hbw) n hnv hnw τ hτ

end HighDimensionalNeumannPolya
