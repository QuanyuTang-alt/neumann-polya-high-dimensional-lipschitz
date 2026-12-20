module

public import HighDimensionalNeumannPolya.ShiftedOrdinaryResolventTrace
public import HighDimensionalNeumannPolya.OriginalSignedResolventCorrection
public import HighDimensionalNeumannPolya.CutoffSourceParameterBounds

/-!
The ordinary strip keeps its original frozen translation at nonzero
real active parameters. The inverse-root and scalar budgets and the
uncompressed weighted correction are uniform over that entire strip.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem ordinaryShiftedInverseRootSourceFactor_bound_eq (hdim : 2 ≤ d) (ε : ℝ≥0)
    {δ t T l s u σ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hε : (ε : ℝ) ≤ 1 / 1000)
    (hεδ : (ε : ℝ) ≤ δ / 1000) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val) :
    (ordinaryShiftedInverseRootSourceFactor hdim ε hδ hδt htT hl hl2 hε hεδ
      r hr j hσ hs hu huε).bound =
      signedSourceInverseRootBudget (δ / 2) (sourceOrdinaryShiftedDenominatorConstant ε T) := rfl

theorem ordinaryShiftedSignedHPartSourceFactor_parameter_bound (hdim : 2 ≤ d) (ε : ℝ≥0)
    {a δ t T l s u σ Λ Λ₀ M : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (htT : t ≤ T) (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ) (hM : 0 ≤ M)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (hu : 0 < u) (hu1 : u ≤ 1) (huε : u ≤ ε * decayWeight j.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j) :
    (ordinaryShiftedSignedHPartSourceFactor hdim ε ha hδ hδt htT hl hl2 hε hεδ
      hΛ₀ hΛ hM r hr j hσ hs hu huε b hb hv hd hang).factor.bound ≤
      signedRelativeParameterConstant ε ha (δ / 2)
        (sourceOrdinaryShiftedDenominatorConstant ε T) (3 / 50 * δ) Λ₀ *
          (1 + M) ^ 2 * u⁻¹ ^ 2 :=
  signedScalarRelativeControlConstant_parameter_bound ε ha hM
    (sourceOrdinaryShiftedDenominatorConstant_nonneg ε T) (by positivity) hu hu1 hΛ₀

set_option maxHeartbeats 1000000 in
theorem uniform_ordinaryShiftedSigned_weighted_correction (ε : ℝ≥0) {a δ T Λ₀ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (hΛ₀ : 0 < Λ₀)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, ∃ hd₀ : 4 ≤ d₀,
      ∀ d : ℕ, ∀ hdim : d₀ ≤ d,
        ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
          0 < volume (Ω : Set (Point d)) →
            ∀ t l s u σ Λ M : ℝ, ∀ hδt : δ ≤ t, ∀ htT : t ≤ T,
              ∀ hl : 0 ≤ l, ∀ hl2 : l ≤ 2, ∀ hu : 0 < u,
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
                                        let hd2 : 2 ≤ d := by omega
                                        let J := ordinaryShiftedInverseRootSourceFactor hd2 ε hδ hδt
                                          htT hl hl2 hε hεδ r hr j hσ hs hu huε
                                        let z := ordinaryShiftedSignedHPartSourceFactor hd2 ε ha hδ hδt
                                          htT hl hl2 hε hεδ hΛ₀ hΛ hM r hr j hσ hs hu huε b hb hv hd hang
                                        let F := 1 + (controlledSignedWeightPart ε t).symbol.operator volume
                                        let R := relativeResolvent ((Λ⁻¹ : ℂ) • sourceThreeWeightNumerator Ω hτ
                                          (controlledSignedEndpoint ε ha t b hM hb hv hd J)
                                          (controlledSignedXEndpoint ε ha t b hM hb hv hd J)
                                          (controlledSignedH ε ha t))
                                        let E := Ring.inverse F *
                                          (R - 1 - positionProjection Ω * z.symbol.operator volume) * Ring.inverse F
                                        IsHilbertSchmidt E ∧ hilbertSchmidtNorm E ≤
                                          Λ⁻¹ * C * (1 + M) ^ 10 * u⁻¹ ^ 11 *
                                            Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
                                              Real.sqrt (relativeHeatMass Ω hfinite) := by
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ :=
    uniform_ordinaryShiftedSigned_finite_estimates ε ha hδ hT hΛ₀ hε hεδ
  let K : ℝ := (T + 3) ^ 2 / (3 / 50 * δ)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨2 * Q * K, by positivity, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos t l s u σ Λ M hδt htT hl hl2 hu hΛ hM
    r hr j hσ hs huε b hb hv hd hang hsource v w hbv hbw n hnv hnw τ hτ
  have hd2 : 2 ≤ d := by omega
  let J := ordinaryShiftedInverseRootSourceFactor hd2 ε hδ hδt htT hl hl2 hε hεδ
    r hr j hσ hs hu huε
  let z := ordinaryShiftedSignedHPartSourceFactor hd2 ε ha hδ hδt htT hl hl2 hε hεδ
    hΛ₀ hΛ hM r hr j hσ hs hu huε b hb hv hd hang
  have he := h₀ d hdim Ω hfinite hpos t l s u σ Λ M hδt htT hl hl2 hu hΛ hM
    r hr j hσ hs huε b hb hv hd hang v w hbv hbw n hnv hnw τ hτ
  have hscalar := ordinaryShiftedSignedHPartSourceFactor_relativeResolvent hd2 ε ha hδ hδt
    htT hl hl2 hε hεδ hΛ₀ hΛ hM r hr j hσ hs hu huε b hb hv hd hang
  dsimp only at hscalar
  rw [controlledSignedNu_operator] at hscalar
  have hR := controlledOrdinaryShiftedSignedNumerator_resolvent hd2 Ω hfinite hτ ε ha hδ hδt
    htT hl hl2 (hΛ₀.trans_le hΛ) hε hεδ hM r hr j hσ hs hu huε b hb hv hd hsource hang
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
    (controlledSignedH ε ha t) (controlledSignedWeightPart ε t) z (hΛ₀.trans_le hΛ)
    hK hu n he hR.1 hscalar.1 hscalar.2 (controlledSignedWeight_isUnit ε t) hFi hweighted

theorem ordinaryShiftedFixedNumerator_weighted_resolvent (ε : ℝ≥0)
    {δ t l s u σ Λ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hang : ∀ ξ, b.symbol ξ ≠ 0 → 1 / 25 ≤ σ * physicalMomentum ξ j)
    (Z : FreeL2 d →L[ℂ] FreeL2 d) (hZ : IsSelfAdjoint Z) :
    let J := (ordinaryShiftedUpperInverseRootSymbol ε hδ hδt hl hε hεδ
      r hr j hσ hs hu.le huε).operator volume
    let w := b.operator volume * J
    let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
    IsUnit (1 - (Λ⁻¹ : ℂ) • (w * Z * w)) ∧
      ‖Ring.inverse F * relativeResolvent ((Λ⁻¹ : ℂ) • (w * Z * w)) *
        Ring.inverse F‖ ≤ (t + 3) ^ 2 / (3 / 50 * δ * u) := by
  have hΛ : IsSelfAdjoint (Λ⁻¹ : ℂ) := by simp [isSelfAdjoint_iff]
  have hh := ordinary_shifted_originalAngularResolvent_bound ε hδ hδt hl hl2 hε hεδ
    r hr j hσ hs hu huε b hb hbreal hang ((Λ⁻¹ : ℂ) • Z) (hΛ.smul hZ)
  dsimp only at hh ⊢
  rw [boundedSymbol_operator_mul_comm volume
    (ordinaryShiftedUpperInverseRootSymbol ε hδ hδt hl hε hεδ r hr j hσ hs hu.le huε) b] at hh
  simpa only [mul_smul_comm, smul_mul_assoc, mul_assoc] using hh

end HighDimensionalNeumannPolya
