module

public import HighDimensionalNeumannPolya.DiagonalCutoffTraceAssembly
public import HighDimensionalNeumannPolya.ShiftedDiagonalSignedResolvent
public import HighDimensionalNeumannPolya.OrdinaryDiagonalCutoffLogBound
public import HighDimensionalNeumannPolya.SourceSupportedCutoffInterpolation

/-!
The genuine shifted ordinary whole-sum cutoff logarithm has a uniform
bound with quadratic cardinality loss. The frozen translation is fixed
and all interpolation resolvents are supplied by the shifted model.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

set_option maxHeartbeats 1800000 in
theorem uniform_ordinaryShifted_diagonalCutoff_rawAngular_log_bound (ε : ℝ≥0) {a δ T Λ₀ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (hΛ₀ : 0 < Λ₀)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
          0 < volume (Ω : Set (Point d)) → ∀ L : ℝ, ∀ hL : 0 ≤ L, ∀ f : Point d → ℝ,
            ∀ hf : SpatialCutoffAdmissible Ω L (normalizedHeatLoss Ω hfinite (1 / 4)) f,
              ∀ t l x u σ Λ M M' : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ hl : 0 ≤ l, l ≤ 2 →
                ∀ hu : 0 < u, Λ₀ ≤ Λ → ∀ _hM : 0 ≤ M, ∀ _hM' : 0 ≤ M',
                  ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
                    ∀ j : Fin d, ∀ hσ : |σ| = 1, ∀ hx : |x| ≤ ε * decayWeight j.val,
                      ∀ huε : u ≤ ε * decayWeight j.val,
                        ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b, ∀ hvb : ∀ y, |b y| ≤ 1,
                          (∀ y, ‖fderiv ℝ b y‖ ≤ M) →
                            (∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j) →
                                ∀ v : Finset (Fin d), PhysicalBandSupported v b →
                                  ∀ n : ℕ, n ≤ v.card →
                                    ∀ ι : Type*, ∀ s : Finset ι, ∀ g : ι → Point d → ℝ,
                                      ∀ hg : ∀ m, ContDiff ℝ 1 (g m),
                                        ∀ hvg : ∀ m y, |g m y| ≤ 1,
                                          (∀ m y, ‖fderiv ℝ (g m) y‖ ≤ M') →
                                            (∀ y, ∑ m ∈ s, g m y * g m y = 1) →
                                              let w := (angularBoundedSymbol b hb hvb).operator volume *
                                                (ordinaryShiftedUpperInverseRootSymbol ε hδ hδt hl hε hεδ
                                                  r hr j hσ hx hu.le huε).operator volume
                                              let V := fun m => angularBoundedSymbol (g m) (hg m) (hvg m)
                                              ‖diagonalCutoffTraceLogDifference hf hL hfinite ε ha
                                                (hδ.trans_le hδt) s V w Λ‖ ≤
                                                  Q * (1 + (s.card : ℝ)) ^ 2 * cutoffTraceSpatialWeight L *
                                                    cutoffTraceParameterWeight (M + M') u *
                                                      Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
                                                        relativeHeatMass Ω hfinite := by
  obtain ⟨QP, hQP, dP, hdP, hp⟩ := uniform_diagonal_cutoff_parameter_products ε ha hT 2 12
  obtain ⟨QC, QT, hQC, _hQT, dC, hdC, hc⟩ :=
    uniform_ordinaryShiftedDiagonalSigned_rawAngular_resolvent_estimates ε ha hδ hT hΛ₀ hε hεδ
  let C := signedSourceInverseRootBudget (δ / 2) (sourceOrdinaryShiftedDenominatorConstant ε T)
  let D := signedRelativeParameterConstant ε ha (δ / 2)
    (sourceOrdinaryShiftedDenominatorConstant ε T) (3 / 50 * δ) Λ₀
  let K := (T + 3) ^ 2 / (3 / 50 * δ)
  have hC : 0 ≤ C := by
    have hh := sourceOrdinaryShiftedDenominatorConstant_nonneg ε T
    dsimp only [C, signedSourceInverseRootBudget]
    positivity
  have hD : 0 ≤ D := signedRelativeParameterConstant_nonneg ε ha
    (sourceOrdinaryShiftedDenominatorConstant_nonneg ε T) (by positivity) hΛ₀
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hQ := cutoffTraceUniformConstant_nonneg ε ha hD hQP hQC hK hΛ₀ (C := C)
  refine ⟨2 * Λ₀⁻¹ * cutoffTraceUniformConstant ε ha C D QP QC K Λ₀,
    by positivity, max dP dC, hdP.trans (le_max_left _ _), ?_⟩
  intro d hdim Ω hfinite hpos L hL f hf t l x u σ Λ M M' hδt htT hl hl2 hu hΛ hM hM'
    r hr j hσ hx huε b hb hvb hdb hang v hbv n hnv ι s g hg hvg hdg hs
  have hdP' : dP ≤ d := by omega
  have hdC' : dC ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have ht := hδ.trans_le hδt
  have hu1 : u ≤ 1 := (huε.trans ((mul_le_mul_of_nonneg_left
    (decayWeight_le_one j.val) ε.coe_nonneg).trans_eq (mul_one _))).trans
      (hε.trans (by norm_num))
  let J := ordinaryShiftedInverseRootSourceFactor hd2 ε hδ hδt htT hl hl2 hε hεδ
    r hr j hσ hx hu huε
  let z := ordinaryShiftedSignedHPartSourceFactor hd2 ε ha hδ hδt htT hl hl2 hε hεδ
    hΛ₀ hΛ hM r hr j hσ hx hu huε b hb hvb hdb hang
  let q := ordinaryShiftedUpperInverseRootSymbol ε hδ hδt hl hε hεδ r hr j hσ hx hu.le huε
  let w := (originalCutoffAngularInverseSymbol b hb hvb q).operator volume
  let V := fun m => angularBoundedSymbol (g m) (hg m) (hvg m)
  have hw : w = (angularBoundedSymbol b hb hvb).operator volume * q.operator volume := by
    dsimp only [w, originalCutoffAngularInverseSymbol]
    rw [boundedSymbolMul_operator]
  have hq : ∀ ξ, J.value (physicalMomentum ξ) = q.symbol ξ :=
    ordinaryShiftedInverseRootSourceFactor_symbol hd2 ε hδ hδt htT hl hl2 hε hεδ
      r hr j hσ hx hu huε
  have hJ : J.bound ≤ C := le_of_eq
    (ordinaryShiftedInverseRootSourceFactor_bound_eq hd2 ε hδ hδt htT hl hl2 hε hεδ
      r hr j hσ hx hu huε)
  have hz : z.factor.bound ≤ D * (1 + (M + M')) ^ 2 * u⁻¹ ^ 2 := by
    apply (ordinaryShiftedSignedHPartSourceFactor_parameter_bound hd2 ε ha hδ hδt htT hl hl2
      hε hεδ hΛ₀ hΛ hM r hr j hσ hx hu hu1 huε b hb hvb hdb hang).trans
    gcongr
    linarith only [hM']
  have hproducts := hp d hdP' Ω hfinite hpos L hL f hf t ht htT M M' C D u hM hM' hC hD hu
    b hb hvb hdb J (by norm_num [J, ordinaryShiftedInverseRootSourceFactor]) hJ q hq z
      (by norm_num [z, ordinaryShiftedSignedHPartSourceFactor]) hz v hbv n hnv ι s g hg hvg hdg
  have hcorrection := (hc d hdC' Ω hfinite hpos t l x u σ Λ M M' hδt htT hl hl2 hu hΛ hM hM'
    r hr j hσ hx huε b hb hvb hdb hang v v hbv hbv n hnv hnv ι s g hg hvg hdg hs).1
  rw [← hw] at hcorrection
  have hB := relativeHeatMass_nonneg Ω hfinite hpos (hdP.trans hdP')
  have hcorr :
      let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
      let E := Ring.inverse F * (relativeResolvent ((Λ⁻¹ : ℂ) •
        (w * finiteDiagonalConjugation s (fun m => (V m).operator volume)
          (originalSignedNumerator Ω ε ha ht) * w)) - 1 -
            positionProjection Ω * z.symbol.operator volume) * Ring.inverse F
      IsHilbertSchmidt E ∧ hilbertSchmidtNorm E ≤
        (Λ₀⁻¹ * (s.card * QC)) * (1 + (M + M')) ^ 10 * u⁻¹ ^ 11 *
          Real.exp (-sourceColumnWordRate ε * (n : ℝ)) * Real.sqrt (relativeHeatMass Ω hfinite) := by
    refine ⟨hcorrection.1, hcorrection.2.trans ?_⟩
    calc
      _ = Λ⁻¹ * (s.card * QC) * (1 + (M + M')) ^ 10 * u⁻¹ ^ 11 *
          Real.exp (-sourceColumnWordRate ε * (n : ℝ)) * Real.sqrt (relativeHeatMass Ω hfinite) := by ring
      _ ≤ _ := by gcongr
  have hbangular := angularBoundedSymbol_ordinary_support b hb hvb j σ hang
  have hpaths :
      let F := (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume
      ∀ θ ∈ Icc (0 : ℝ) 1, ∀ r₀ : ℝ, 0 < r₀ →
        ∀ Z ∈ ({originalCutoffFirstSegment hf ε ha ht θ,
          originalCutoffSecondSegment hf hL ε ha ht θ} : Set (FreeL2 d →L[ℂ] FreeL2 d)),
          IsUnit (1 - (r₀⁻¹ : ℂ) • (w * finiteDiagonalConjugation s
            (fun m => (V m).operator volume) Z * w)) ∧
            ‖Ring.inverse F * relativeResolvent ((r₀⁻¹ : ℂ) •
              (w * finiteDiagonalConjugation s (fun m => (V m).operator volume) Z * w)) *
                Ring.inverse F‖ ≤ K * u⁻¹ := by
    dsimp only
    intro θ _hθ r₀ _hr₀ Z hZ
    have hfixed := originalCutoffInterpolation_fixed_numerators hf hL hfinite ε ha ht θ
    have hSA : IsSelfAdjoint Z := by
      rcases hZ with rfl | hZ
      · exact hfixed.2.1
      · rcases hZ with rfl
        exact hfixed.2.2.2
    have hsum := finiteDiagonalConjugation_selfAdjoint s (fun m => (V m).operator volume) Z
      (fun _ _ => BoundedSymbol.operator_selfAdjoint _ volume (fun _ => Complex.conj_ofReal _)) hSA
    have hsource : (radialSourceMaskSymbol ε a t).operator volume * Z = Z := by
      rcases hZ with rfl | hZ
      · exact radialSourceMaskSymbol_mul_cutoffFirstSegment hf ε ha ht θ
      · rcases hZ with rfl
        exact radialSourceMaskSymbol_mul_cutoffSecondSegment hf hL ε ha ht θ
    have hh := ordinaryShiftedFixedNumerator_sourceSupported_weighted_resolvent ε ha
      hδ hδt hl hl2 hε hεδ r hr j hσ hx hu huε (angularBoundedSymbol b hb hvb)
      (angularBoundedSymbol_real b hb hvb) hbangular
      (finiteDiagonalConjugation s (fun m => (V m).operator volume) Z) hsum
      (sourceMask_mul_finiteDiagonal _ _ s _ hsource
        (fun m _ => boundedSymbol_operator_mul_comm volume _ (V m))) (Λ := r₀)
    dsimp only at hh
    rw [← hw] at hh
    refine ⟨hh.1, hh.2.trans ?_⟩
    calc
      _ ≤ (T + 3) ^ 2 / (3 / 50 * δ * u) :=
        div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by positivity)
      _ = K * u⁻¹ := by simp only [K, div_eq_mul_inv, mul_inv_rev]; ring
  have hh := diagonalCutoffTraceLogDifference_parameter_bound hfinite hf hL ε ha ht hΛ₀ hΛ
    (add_nonneg hM hM') hu hu1 hC hD (mul_nonneg (Nat.cast_nonneg _) hQP)
    (mul_nonneg (Nat.cast_nonneg _) hQC) hK hB n s V w z
    (originalAnalyticWeightSymbol_isUnit ε _ t) hproducts hcorr hpaths
  have hscale := cutoffTraceUniformConstant_cardinality_le ε ha (C := C) hD hQP hQC hK hΛ₀
    (Nat.cast_nonneg s.card)
  have hsp := cutoffTraceSpatialWeight_nonneg hL
  have hweight := cutoffTraceParameterWeight_nonneg (M + M') u hu
  have hfinal :
      ‖diagonalCutoffTraceLogDifference hf hL hfinite ε ha ht s V w Λ‖ ≤
        (2 * Λ₀⁻¹ * cutoffTraceUniformConstant ε ha C D QP QC K Λ₀) *
          (1 + (s.card : ℝ)) ^ 2 * cutoffTraceSpatialWeight L *
            cutoffTraceParameterWeight (M + M') u * Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
              relativeHeatMass Ω hfinite := by
    apply hh.trans
    calc
      _ ≤ 2 * Λ₀⁻¹ * ((1 + (s.card : ℝ)) ^ 2 *
          cutoffTraceUniformConstant ε ha C D QP QC K Λ₀) * cutoffTraceSpatialWeight L *
            cutoffTraceParameterWeight (M + M') u * Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
              relativeHeatMass Ω hfinite := by gcongr
      _ = _ := by ring
  simpa only [hw, q, V] using hfinal

theorem uniform_ordinaryShifted_diagonalCutoff_log_bound (ε : ℝ≥0) {a δ T Λ₀ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hT : 0 ≤ T) (hΛ₀ : 0 < Λ₀)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
          0 < volume (Ω : Set (Point d)) → ∀ L : ℝ, ∀ hL : 0 ≤ L, ∀ f : Point d → ℝ,
            ∀ hf : SpatialCutoffAdmissible Ω L (normalizedHeatLoss Ω hfinite (1 / 4)) f,
              ∀ t l x u σ Λ M M' : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ hl : 0 ≤ l, l ≤ 2 →
                ∀ hu : 0 < u, Λ₀ ≤ Λ → ∀ _hM : 0 ≤ M, ∀ _hM' : 0 ≤ M',
                  ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
                    ∀ j : Fin d, ∀ hσ : |σ| = 1, ∀ hx : |x| ≤ ε * decayWeight j.val,
                      ∀ huε : u ≤ ε * decayWeight j.val,
                        ∀ b : Point d → ℝ, ∀ hb : ContDiff ℝ 1 b, ∀ hvb : ∀ y, |b y| ≤ 1,
                          (∀ y, ‖fderiv ℝ b y‖ ≤ M) →
                            (∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j) →
                              (∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0) →
                                ∀ v : Finset (Fin d), PhysicalBandSupported v b →
                                  ∀ n : ℕ, n ≤ v.card →
                                    ∀ ι : Type*, ∀ s : Finset ι, ∀ g : ι → Point d → ℝ,
                                      ∀ hg : ∀ m, ContDiff ℝ 1 (g m),
                                        ∀ hvg : ∀ m y, |g m y| ≤ 1,
                                          (∀ m y, ‖fderiv ℝ (g m) y‖ ≤ M') →
                                            (∀ y, ∑ m ∈ s, g m y * g m y = 1) →
                                              let w := (angularBoundedSymbol b hb hvb).operator volume *
                                                (ordinaryShiftedUpperInverseRootSymbol ε hδ hδt hl hε hεδ
                                                  r hr j hσ hx hu.le huε).operator volume
                                              let V := fun m => angularBoundedSymbol (g m) (hg m) (hvg m)
                                              ‖diagonalCutoffTraceLogDifference hf hL hfinite ε ha
                                                (hδ.trans_le hδt) s V w Λ‖ ≤
                                                  Q * (1 + (s.card : ℝ)) ^ 2 * cutoffTraceSpatialWeight L *
                                                    cutoffTraceParameterWeight (M + M') u *
                                                      Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
                                                        relativeHeatMass Ω hfinite := by
  obtain ⟨Q, hQ, d₀, hd₀, h₀⟩ :=
    uniform_ordinaryShifted_diagonalCutoff_rawAngular_log_bound ε ha hδ hT hΛ₀ hε hεδ
  refine ⟨Q, hQ, d₀, hd₀, ?_⟩
  intro d hdim Ω hfinite hpos L hL f hf t l x u σ Λ M M' hδt htT hl hl2 hu hΛ hM hM'
    r hr j hσ hx huε b hb hvb hdb hang _hsource v hbv n hnv ι s g hg hvg hdg hs
  exact h₀ d hdim Ω hfinite hpos L hL f hf t l x u σ Λ M M' hδt htT hl hl2 hu hΛ hM hM'
    r hr j hσ hx huε b hb hvb hdb hang v hbv n hnv ι s g hg hvg hdg hs

end HighDimensionalNeumannPolya
