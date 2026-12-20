module

public import HighDimensionalNeumannPolya.WholeSpaceFourierTrial
public import HighDimensionalNeumannPolya.OriginalCutoffSpectralCount

/-!
The original cutoff trials and their literal real localized families
are bounded by the actual full-space cutoff index, rather than merely
by the Neumann count. The ordinary modulation shift is retained.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 1200000

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}

theorem spatialCutoffFrozen_index_le_wholeSpaceCutoffIndex
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (R : ℝ≥0) (k g mc : FrequencyWeight d R) (p t l : ℝ)
    (hl : 0 ≤ l) (hmc : ∀ ξ, 0 ≤ mc.symbol ξ) (r : Point d) :
    operatorPositiveIndex (spatialCutoffFrozenNumerator hf hL R k g p t -
      frozenDenominator R g t r * frozenDenominator R g t r - (l : ℂ) • mc.operator) ≤
        wholeSpaceCutoffIndex hf hL p := by
  apply operatorIndex_le_wholeSpaceCutoffIndex_of_domination hf hL p _
    (wholeSpaceFrozenTrialLinear R k r)
  intro u
  rw [wholeSpaceCutoffForm, wholeSpaceCutoffTrialLinear_frozen hf hL hfinite]
  have hs := spatialCutoffFrozen_square_completion hf hL hfinite R k g p t r u
  have hp0 := mul_nonneg hl (mc.operator_nonnegative hmc u)
  have hn := sq_nonneg ‖FrozenTrial.gram (spatialCutoffWeightedRestriction hf R k) u -
    frozenDenominator R g t r u‖
  rw [sub_apply, inner_sub_right, Complex.sub_re, hs, smul_apply, inner_smul_right]
  change _ - ((l : ℂ) * ⟪u, mc.operator u⟫_ℂ).re ≤ _
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  linarith only [hp0, hn]

theorem spatialCutoffNormalized_index_le_wholeSpaceCutoffIndex
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0)
    (k : FrequencyWeight d R) (ε : ℝ≥0) (p t l : ℝ) (hl : 0 ≤ l)
    (r : Point d) (hB : IsStrictlyPositive (sourceDenominatorSquare ε R p t l r)) :
    operatorPositiveIndex (normalizedNumerator
      (spatialCutoffFrozenNumerator hf hL R k (regularizationWeight ε R) p t)
      (sourceDenominatorSquare ε R p t l r) - 1) ≤ wholeSpaceCutoffIndex hf hL p := by
  let Z := spatialCutoffFrozenNumerator hf hL R k (regularizationWeight ε R) p t
  let B := sourceDenominatorSquare ε R p t l r
  have hn := normalizedNumerator_index_le Z B hB
  have he : Z - B = Z - frozenDenominator R (regularizationWeight ε R) t r *
      frozenDenominator R (regularizationWeight ε R) t r -
        (l : ℂ) • (centralCutoffWeight (d := d) p R).operator :=
    sub_add_eq_sub_sub Z _ _
  exact hn.trans ((congrArg operatorPositiveIndex he).le.trans
    (spatialCutoffFrozen_index_le_wholeSpaceCutoffIndex hf hL hfinite R k _ _ p t l hl
      (fun ξ => FrozenTrial.centralCutoff_nonneg _) r))

theorem sourceSpatialCutoffNormalizedTrial_index_le_wholeSpaceCutoffIndex
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) (p t a l : ℝ) (ht : 0 < t) (hl : 0 ≤ l)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    operatorPositiveIndex (sourceSpatialCutoffNormalizedTrial hf hL ε p t a l r - 1) ≤
      wholeSpaceCutoffIndex hf hL p :=
  spatialCutoffNormalized_index_le_wholeSpaceCutoffIndex hf hL hfinite _ _ ε p t l hl r
    (sourceDenominatorSquare_strictlyPositive ε _ p t l ht hl r hr)

theorem liftedSpatialCutoffNormalizedTrial_index_le_wholeSpaceCutoffIndex
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (ε : ℝ≥0) (p t a l : ℝ) (ht : 0 < t) (hl : 0 ≤ l)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    let R := frozenFrequencyRadius ε p t
    operatorPositiveIndex (frequencyLift R
      (sourceSpatialCutoffNormalizedTrial hf hL ε p t a l r) - 1) ≤
        wholeSpaceCutoffIndex hf hL p :=
  (operatorPositiveIndex_frequencyLift_sub_one_le _ _).trans
    (sourceSpatialCutoffNormalizedTrial_index_le_wholeSpaceCutoffIndex
      hf hL hfinite ε p t a l ht hl r hr)

theorem ordinaryCutoffSignedAnalyticFamily_real_index_le_wholeSpaceCutoffIndex
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l s σ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hbn : ∀ ξ, ‖b.symbol ξ‖ ≤ 1) :
    operatorPositiveIndex ((ordinaryCutoffSignedAnalyticFamily hf hL hfinite ε ha
      (hδ.trans_le hδt) l r j σ b (s : ℂ)).operator - 1) ≤
        wholeSpaceCutoffIndex hf hL ((d : ℝ) / 2) := by
  rw [ordinaryCutoffSignedAnalyticFamily_real_eq_liftNormalized hf hL hfinite ε ha hδ hδt hl
    hε hεδ r hr j hσ hs b hb]
  apply (operatorPositiveIndex_frequencyLift_sub_one_le _ _).trans
  apply (operatorPositiveIndex_contraction_sub_one_le _ _
    (coefficientSymbolMultiplier_selfAdjoint _ b hbreal)
    (norm_coefficientSymbolMultiplier_apply_le _ b hbn)).trans
  apply spatialCutoffNormalized_index_le_wholeSpaceCutoffIndex hf hL hfinite _ _ ε
    ((d : ℝ) / 2) t l hl _
  exact sourceDenominatorSquare_strictlyPositive_of_symbol_lower ε _ _ _ _ _
    (sq_pos_of_pos (by linarith : 0 < δ / 2))
    (ordinary_real_sourceDenominatorSquare_lower ε hδ hδt hl hε hεδ r hr j hσ hs _)

theorem centralCutoffSignedAnalyticFamily_real_index_le_wholeSpaceCutoffIndex
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t s : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hs : 0 ≤ s)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hbn : ∀ ξ, ‖b.symbol ξ‖ ≤ 1) :
    operatorPositiveIndex ((centralCutoffSignedAnalyticFamily hf hL hfinite ε ha
      (hδ.trans_le hδt) r b (s : ℂ)).operator - 1) ≤
        wholeSpaceCutoffIndex hf hL ((d : ℝ) / 2) := by
  rw [centralCutoffSignedAnalyticFamily_real_eq_liftNormalized hf hL hfinite ε ha hδ hδt hs
    r hr b hb]
  apply (operatorPositiveIndex_frequencyLift_sub_one_le _ _).trans
  apply (operatorPositiveIndex_contraction_sub_one_le _ _
    (coefficientSymbolMultiplier_selfAdjoint _ b hbreal)
    (norm_coefficientSymbolMultiplier_apply_le _ b hbn)).trans
  exact spatialCutoffNormalized_index_le_wholeSpaceCutoffIndex hf hL hfinite _ _ ε
    ((d : ℝ) / 2) t s hs r
    (sourceDenominatorSquare_strictlyPositive ε _ _ t s (hδ.trans_le hδt) hs r hr)

theorem ordinaryCutoffSignedAnalyticFamily_real_spectralDimension_le_wholeSpaceCutoffIndex
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l s σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hbn : ∀ ξ, ‖b.symbol ξ‖ ≤ 1) (hΛ : 1 ≤ Λ) :
    extendedDimension (positiveSpectralSubspace
      ((ordinaryCutoffSignedAnalyticFamily hf hL hfinite ε ha (hδ.trans_le hδt)
        l r j σ b (s : ℂ)).operator - (Λ : ℂ) • 1)) ≤
          wholeSpaceCutoffIndex hf hL ((d : ℝ) / 2) := by
  exact (strictSpectralDimension_scalarShift_le_one _
    (ordinaryCutoffSignedAnalyticFamily_real_selfAdjoint hf hL hfinite ε ha
      (hδ.trans_le hδt) l r j σ s b hbreal) hΛ).trans
    (ordinaryCutoffSignedAnalyticFamily_real_index_le_wholeSpaceCutoffIndex hf hL hfinite ε
      ha hδ hδt hl hε hεδ r hr j hσ hs b hb hbreal hbn)

theorem centralCutoffSignedAnalyticFamily_real_spectralDimension_le_wholeSpaceCutoffIndex
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t s Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hs : 0 ≤ s)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hbn : ∀ ξ, ‖b.symbol ξ‖ ≤ 1) (hΛ : 1 ≤ Λ) :
    extendedDimension (positiveSpectralSubspace
      ((centralCutoffSignedAnalyticFamily hf hL hfinite ε ha (hδ.trans_le hδt)
        r b (s : ℂ)).operator - (Λ : ℂ) • 1)) ≤
          wholeSpaceCutoffIndex hf hL ((d : ℝ) / 2) := by
  exact (strictSpectralDimension_scalarShift_le_one _
    (centralCutoffSignedAnalyticFamily_real_selfAdjoint hf hL hfinite ε ha
      (hδ.trans_le hδt) r s b hbreal) hΛ).trans
    (centralCutoffSignedAnalyticFamily_real_index_le_wholeSpaceCutoffIndex hf hL hfinite ε
      ha hδ hδt hs r hr b hb hbreal hbn)

end HighDimensionalNeumannPolya
