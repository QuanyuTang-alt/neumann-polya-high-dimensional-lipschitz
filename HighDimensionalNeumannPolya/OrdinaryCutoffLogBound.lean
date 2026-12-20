module

public import HighDimensionalNeumannPolya.OriginalCutoffTraceAssembly
public import HighDimensionalNeumannPolya.OriginalSignedResolventCorrection

/-!
The literal ordinary continuation has a uniform spatial-cutoff
logarithm bound, including the signed active coordinate. Both cutoff
paths use actual weighted resolvents. No operator estimate is assumed.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

set_option maxHeartbeats 1800000 in
theorem uniform_ordinary_originalCutoff_log_bound (ε : ℝ≥0) {a δ T Λ₀ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (hΛ₀ : 0 < Λ₀)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
          0 < volume (Ω : Set (Point d)) → ∀ L : ℝ, ∀ hL : 0 ≤ L, ∀ f : Point d → ℝ,
            ∀ hf : SpatialCutoffAdmissible Ω L (normalizedHeatLoss Ω hfinite (1 / 4)) f,
              ∀ t l u σ Λ M : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ hl : 0 ≤ l, l ≤ 2 →
                ∀ hu : 0 < u, Λ₀ ≤ Λ → ∀ _hM : 0 ≤ M,
                  ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
                    ∀ j : Fin d, ∀ hσ : |σ| = 1, ∀ huε : u ≤ ε * decayWeight j.val,
                      ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b, ∀ hv : ∀ y, |b y| ≤ 1,
                        (∀ y, ‖fderiv ℝ b y‖ ≤ M) →
                          (∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j) →
                            (∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0) →
                              ∀ v : Finset (Fin d), PhysicalBandSupported v b →
                                ∀ n : ℕ, n ≤ v.card →
                                  let w := (angularBoundedSymbol b hb hv).operator volume *
                                    (ordinaryUpperInverseRootSymbol ε hδ hδt hl hε hεδ
                                      r hr j hσ hu huε).operator volume
                                  ‖originalCutoffTraceLogDifference hf hL hfinite ε ha
                                    (hδ.trans_le hδt) w Λ‖ ≤
                                      Q * cutoffTraceSpatialWeight L * cutoffTraceParameterWeight M u *
                                        Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
                                          relativeHeatMass Ω hfinite := by
  obtain ⟨QP, hQP, dP, hdP, hp⟩ := uniform_original_cutoff_parameter_products ε ha hT 2 12
  obtain ⟨QC, hQC, dC, hdC, hc⟩ :=
    uniform_ordinarySigned_weighted_correction ε ha hδ hT hΛ₀ hε hεδ
  let C := signedSourceInverseRootBudget (δ / 2) (sourceOrdinaryDenominatorConstant ε T)
  let D := signedRelativeParameterConstant ε ha (δ / 2)
    (sourceOrdinaryDenominatorConstant ε T) (3 / 50 * δ) Λ₀
  let K := (T + 3) ^ 2 / (3 / 50 * δ)
  have hC : 0 ≤ C := by
    have hh := sourceOrdinaryDenominatorConstant_nonneg ε T
    dsimp only [C, signedSourceInverseRootBudget]
    positivity
  have hD : 0 ≤ D := signedRelativeParameterConstant_nonneg ε ha
    (sourceOrdinaryDenominatorConstant_nonneg ε T) (by positivity) hΛ₀
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hQ := cutoffTraceUniformConstant_nonneg ε ha hD hQP hQC hK hΛ₀ (C := C)
  refine ⟨2 * Λ₀⁻¹ * cutoffTraceUniformConstant ε ha C D QP QC K Λ₀,
    by positivity, max dP dC, hdP.trans (le_max_left _ _), ?_⟩
  intro d hdim Ω hfinite hpos L hL f hf t l u σ Λ M hδt htT hl hl2 hu hΛ hM
    r hr j hσ huε b hb hv hd hang hsource v hbv n hnv
  have hdP' : dP ≤ d := by omega
  have hdC' : dC ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have ht := hδ.trans_le hδt
  have hu1 : u ≤ 1 := (huε.trans ((mul_le_mul_of_nonneg_left
    (decayWeight_le_one j.val) ε.coe_nonneg).trans_eq (mul_one _))).trans
      (hε.trans (by norm_num))
  let J := ordinaryInverseRootSourceFactor hd2 ε hδ hδt htT hl hl2 hε hεδ r hr j hσ hu huε
  let z := ordinarySignedHPartSourceFactor hd2 ε ha hδ hδt htT hl hl2 hε hεδ
    hΛ₀ hΛ hM r hr j hσ hu huε b hb hv hd hang
  let q := ordinaryUpperInverseRootSymbol ε hδ hδt hl hε hεδ r hr j hσ hu huε
  let w := (originalCutoffAngularInverseSymbol b hb hv q).operator volume
  have hw : w = (angularBoundedSymbol b hb hv).operator volume * q.operator volume := by
    dsimp only [w, originalCutoffAngularInverseSymbol]
    rw [boundedSymbolMul_operator]
  have hq : ∀ ξ, J.value (physicalMomentum ξ) = q.symbol ξ :=
    ordinaryInverseRootSourceFactor_symbol hd2 ε hδ hδt htT hl hl2 hε hεδ r hr j hσ hu huε
  have hJ : J.bound ≤ C := le_of_eq
    (ordinaryInverseRootSourceFactor_bound_eq hd2 ε hδ hδt htT hl hl2 hε hεδ r hr j hσ hu huε)
  have hz : z.factor.bound ≤ D * (1 + M) ^ 2 * u⁻¹ ^ 2 :=
    ordinarySignedHPartSourceFactor_parameter_bound hd2 ε ha hδ hδt htT hl hl2 hε hεδ
      hΛ₀ hΛ hM r hr j hσ hu hu1 huε b hb hv hd hang
  have hproducts := hp d hdP' Ω hfinite hpos L hL f hf t ht htT M C D u hM hC hD hu
    b hb hv hd J (by norm_num [J, ordinaryInverseRootSourceFactor]) hJ q hq z
      (by norm_num [z, ordinarySignedHPartSourceFactor]) hz v hbv n hnv
  have hnum : sourceThreeWeightNumerator Ω (by norm_num : (0 : ℝ≥0) < 1)
      (controlledSignedEndpoint ε ha t b hM hb hv hd J)
      (controlledSignedXEndpoint ε ha t b hM hb hv hd J) (controlledSignedH ε ha t) =
        w * originalSignedNumerator Ω ε ha ht * w := by
    rw [controlledSignedNumerator_operator Ω hfinite (by norm_num : (0 : ℝ≥0) < 1)
      ε ha ht b hM hb hv hd J q hq, hw,
      boundedSymbol_operator_mul_comm volume q (angularBoundedSymbol b hb hv)]
    simp only [mul_assoc]
  have hcorrection := hc d hdC' Ω hfinite hpos t l u σ Λ M hδt htT hl hl2 hu hΛ hM
    r hr j hσ huε b hb hv hd hang hsource v v hbv hbv n hnv hnv 1 (by norm_num)
  dsimp only at hcorrection
  rw [controlledSignedWeightPart_operator, hnum] at hcorrection
  have hB := relativeHeatMass_nonneg Ω hfinite hpos (hdP.trans hdP')
  have hcorr :
      let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
      let E := Ring.inverse F * (relativeResolvent ((Λ⁻¹ : ℂ) •
        (w * originalSignedNumerator Ω ε ha ht * w)) - 1 -
          positionProjection Ω * z.symbol.operator volume) * Ring.inverse F
      IsHilbertSchmidt E ∧ hilbertSchmidtNorm E ≤
        (Λ₀⁻¹ * QC) * (1 + M) ^ 10 * u⁻¹ ^ 11 *
          Real.exp (-sourceColumnWordRate ε * (n : ℝ)) * Real.sqrt (relativeHeatMass Ω hfinite) := by
    refine ⟨hcorrection.1, hcorrection.2.trans ?_⟩
    gcongr
  have hbsource : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 →
      (angularBoundedSymbol b hb hv).symbol ξ = 0 := by
    intro ξ hξ
    change (b (physicalMomentum ξ) : ℂ) = 0
    rw [hsource _ (by rwa [physicalXSymbol_physicalMomentum])]
    rfl
  have hbreal : ∀ ξ, (starRingEnd ℂ) ((angularBoundedSymbol b hb hv).symbol ξ) =
      (angularBoundedSymbol b hb hv).symbol ξ := fun ξ => Complex.conj_ofReal _
  have hbangular : ∀ ξ, (angularBoundedSymbol b hb hv).symbol ξ ≠ 0 →
      1 / 25 ≤ σ * physicalMomentum ξ j := by
    intro ξ hξ
    exact hang _ (by intro he; apply hξ; change (b (physicalMomentum ξ) : ℂ) = 0; rw [he]; rfl)
  have hpaths :
      let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
      ∀ θ ∈ Icc (0 : ℝ) 1, ∀ r₀ : ℝ, 0 < r₀ →
        ∀ Z ∈ ({originalCutoffFirstSegment hf ε ha ht θ,
          originalCutoffSecondSegment hf hL ε ha ht θ} : Set (FreeL2 d →L[ℂ] FreeL2 d)),
          IsUnit (1 - (r₀⁻¹ : ℂ) • (w * Z * w)) ∧
            ‖Ring.inverse F * relativeResolvent ((r₀⁻¹ : ℂ) • (w * Z * w)) *
              Ring.inverse F‖ ≤ K * u⁻¹ := by
    dsimp only
    intro θ _hθ r₀ _hr₀ Z hZ
    have hfixed := originalCutoffInterpolation_fixed_numerators hf hL hfinite ε ha ht θ
    have hSA : IsSelfAdjoint Z := by
      rcases hZ with rfl | hZ
      · exact hfixed.2.1
      · rcases hZ with rfl
        exact hfixed.2.2.2
    have hh := ordinaryFixedNumerator_weighted_resolvent ε hδ hδt hl hl2 hε hεδ
      r hr j hσ hu huε (angularBoundedSymbol b hb hv) hbsource hbreal hbangular Z hSA (Λ := r₀)
    dsimp only at hh
    rw [← hw] at hh
    refine ⟨hh.1, hh.2.trans ?_⟩
    have hsq : (t + 3) ^ 2 ≤ (T + 3) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc
      _ ≤ (T + 3) ^ 2 / (3 / 50 * δ * u) :=
        div_le_div_of_nonneg_right hsq (by positivity)
      _ = K * u⁻¹ := by simp only [K, div_eq_mul_inv, mul_inv_rev]; ring
  have hh := originalCutoffTraceLogDifference_parameter_bound hfinite hf hL ε ha ht hΛ₀ hΛ
    hM hu hu1 hC hD hQP hQC hK hB n w z
    (originalAnalyticWeightSymbol_isUnit ε _ t) hproducts hcorr hpaths
  simpa only [hw, q, mul_assoc] using hh

end HighDimensionalNeumannPolya
