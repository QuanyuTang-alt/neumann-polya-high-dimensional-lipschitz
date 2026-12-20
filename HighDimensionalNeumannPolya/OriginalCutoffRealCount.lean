module

public import HighDimensionalNeumannPolya.OriginalRealCoefficientNormalization
public import HighDimensionalNeumannPolya.OriginalRealSelfAdjoint

/-!
The literal ordinary and central spatial-cutoff quantum counts are
bounded by the actual Neumann variational count. Real angular weights
are contractions; the ordinary trial uses the genuinely shifted
modulation vector, whose denominator positivity is proved separately.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 1200000

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem coefficientSymbolMultiplier_commute (R : ℝ≥0)
    (b m : BoundedSymbol (Point d)) :
    Commute (coefficientSymbolMultiplier R b) (coefficientSymbolMultiplier R m) :=
  frequencyMultiplier_commute R _ _ b.measurable m.measurable b.bound m.bound
    (fun ξ _ => b.norm_le ξ) (fun ξ _ => m.norm_le ξ)

theorem coefficientSymbolMultiplier_selfAdjoint (R : ℝ≥0)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ) :
    IsSelfAdjoint (coefficientSymbolMultiplier R b) :=
  frequencyMultiplier_selfAdjoint R b.symbol b.measurable b.bound
    (fun ξ _ => b.norm_le ξ) hb

theorem norm_coefficientSymbolMultiplier_apply_le (R : ℝ≥0)
    (b : BoundedSymbol (Point d)) (hb : ∀ ξ, ‖b.symbol ξ‖ ≤ 1)
    (u : frequencySpace (d := d) R) : ‖coefficientSymbolMultiplier R b u‖ ≤ ‖u‖ := by
  change ‖(coefficientSymbolMultiplier R b u).val‖ ≤ ‖u.val‖
  have h : ‖(coefficientSymbolMultiplier R b u).val‖ ≤ 1 * ‖u.val‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [coefficientSymbolMultiplier_coeFn R b u] with ξ hξ
    rw [hξ, norm_mul]
    exact mul_le_mul_of_nonneg_right (hb ξ) (norm_nonneg _)
  simpa only [one_mul] using h

theorem product_sandwich_commute {A : Type*} [Ring A] (C W Z : A) (hc : Commute C W) :
    (C * W) * Z * (C * W) = C * (W * Z * W) * C := by
  calc
    _ = (C * W) * Z * (W * C) := congrArg (fun T => (C * W) * Z * T) hc.eq
    _ = _ := by noncomm_ring

variable {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}

theorem originalCutoffSandwich_eq_liftNormalized
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L) (ε : ℝ≥0)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (b m : BoundedSymbol (Point d))
    (B : frequencySpace (d := d) (frozenFrequencyRadius ε ((d : ℝ) / 2) t) →L[ℂ]
      frequencySpace (d := d) (frozenFrequencyRadius ε ((d : ℝ) / 2) t))
    (hm : coefficientSymbolMultiplier (frozenFrequencyRadius ε ((d : ℝ) / 2) t) m =
      inverseDenominatorSqrt B) :
    let R := frozenFrequencyRadius ε ((d : ℝ) / 2) t
    let C := coefficientSymbolMultiplier R b
    let Z := spatialCutoffFrozenNumerator hf hL R
      (cutoffRootWeight ε ((d : ℝ) / 2) t a R) (regularizationWeight ε R) ((d : ℝ) / 2) t
    (b.operator volume * m.operator volume) * originalCutoffNumerator hf hL ε ha ht *
      (b.operator volume * m.operator volume) =
        frequencyLift R (C * normalizedNumerator Z B * C) := by
  dsimp only
  rw [originalCutoffNumerator_eq_coefficientLift, ← boundedSymbolMul_operator,
    multiplier_sandwich_frequencyLift]
  have hmul : coefficientSymbolMultiplier (frozenFrequencyRadius ε ((d : ℝ) / 2) t)
      (boundedSymbolMul b m) = coefficientSymbolMultiplier _ b * coefficientSymbolMultiplier _ m :=
    (frequencyCompression_multiplier _ _).symm.trans
      ((congrArg (frequencyCompression _) (boundedSymbolMul_operator volume b m)).trans
        (frequencyCompression_multiplier_product _ b m))
  rw [hmul]
  let R := frozenFrequencyRadius ε ((d : ℝ) / 2) t
  let C := coefficientSymbolMultiplier R b
  let W := coefficientSymbolMultiplier R m
  let Z := spatialCutoffFrozenNumerator hf hL R
    (cutoffRootWeight ε ((d : ℝ) / 2) t a R) (regularizationWeight ε R) ((d : ℝ) / 2) t
  change frequencyLift R ((C * W) * Z * (C * W)) =
    frequencyLift R (C * normalizedNumerator Z B * C)
  apply congrArg (frequencyLift R)
  refine (product_sandwich_commute C W Z (coefficientSymbolMultiplier_commute R b m)).trans ?_
  change C * (W * Z * W) * C = C * normalizedNumerator Z B * C
  change W = inverseDenominatorSqrt B at hm
  rw [hm]
  rfl

theorem spatialCutoffNormalized_index_le_count_of_positive_denominator
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0)
    (k : FrequencyWeight d R) (ε : ℝ≥0) (p t l : ℝ) (hp : 0 < p) (hl : 0 ≤ l)
    (r : Point d) (hB : IsStrictlyPositive (sourceDenominatorSquare ε R p t l r)) :
    operatorPositiveIndex (normalizedNumerator
      (spatialCutoffFrozenNumerator hf hL R k (regularizationWeight ε R) p t)
      (sourceDenominatorSquare ε R p t l r) - 1) ≤ count Ω p := by
  let Z := spatialCutoffFrozenNumerator hf hL R k (regularizationWeight ε R) p t
  let B := sourceDenominatorSquare ε R p t l r
  have hn := normalizedNumerator_index_le Z B hB
  have he : Z - B = Z - frozenDenominator R (regularizationWeight ε R) t r *
      frozenDenominator R (regularizationWeight ε R) t r -
        (l : ℂ) • (centralCutoffWeight (d := d) p R).operator :=
    sub_add_eq_sub_sub Z _ _
  exact hn.trans ((congrArg operatorPositiveIndex he).le.trans
    (spatialCutoffFrozen_index_le_count hf hL hfinite R k _ _ p t l hp hl
      (fun ξ => FrozenTrial.centralCutoff_nonneg _) r))

theorem ordinaryCutoffSignedAnalyticFamily_real_eq_liftNormalized
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l s σ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0) :
    let R := frozenFrequencyRadius ε ((d : ℝ) / 2) t
    let C := coefficientSymbolMultiplier R b
    let Z := spatialCutoffFrozenNumerator hf hL R
      (cutoffRootWeight ε ((d : ℝ) / 2) t a R) (regularizationWeight ε R) ((d : ℝ) / 2) t
    (ordinaryCutoffSignedAnalyticFamily hf hL hfinite ε ha (hδ.trans_le hδt)
      l r j σ b (s : ℂ)).operator =
        frequencyLift R (C * normalizedNumerator Z
          (sourceDenominatorSquare ε R ((d : ℝ) / 2) t l (realCoordinateShift r j σ s)) * C) := by
  have he := ordinaryCutoffSignedAnalyticFamily_shifted_eq hf hL hfinite ε ha hδ hδt hl
    hε hεδ r hr j hσ hs (le_refl (0 : ℝ))
    (mul_nonneg ε.coe_nonneg (decayWeight_pos j.val).le) b hb
  simp only [Complex.ofReal_zero, mul_zero, add_zero] at he
  dsimp only at he ⊢
  rw [he]
  exact originalCutoffSandwich_eq_liftNormalized hf hL ε ha (hδ.trans_le hδt) b _
    _ (coefficient_ordinaryRealInverseRoot ε hδ hδt hl hε hεδ r hr j hσ hs _)

theorem centralCutoffSignedAnalyticFamily_real_eq_liftNormalized
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t s : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hs : 0 ≤ s)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0) :
    let R := frozenFrequencyRadius ε ((d : ℝ) / 2) t
    let C := coefficientSymbolMultiplier R b
    let Z := spatialCutoffFrozenNumerator hf hL R
      (cutoffRootWeight ε ((d : ℝ) / 2) t a R) (regularizationWeight ε R) ((d : ℝ) / 2) t
    (centralCutoffSignedAnalyticFamily hf hL hfinite ε ha (hδ.trans_le hδt)
      r b (s : ℂ)).operator =
        frequencyLift R (C * normalizedNumerator Z
          (sourceDenominatorSquare ε R ((d : ℝ) / 2) t s r) * C) := by
  have he := centralCutoffSignedAnalyticFamily_eq hf hL hfinite ε ha hδ hδt hs r hr b 0 hb
  simp only [Complex.ofReal_zero, mul_zero, add_zero] at he
  dsimp only at he ⊢
  rw [he]
  exact originalCutoffSandwich_eq_liftNormalized hf hL ε ha (hδ.trans_le hδt) b _
    _ (coefficient_centralRealInverseRoot ε hδ hδt hs r hr _)

theorem ordinaryCutoffSignedAnalyticFamily_real_index_le_count
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hd : 0 < d) (ε : ℝ≥0)
    {a δ t l s σ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hbn : ∀ ξ, ‖b.symbol ξ‖ ≤ 1) :
    operatorPositiveIndex ((ordinaryCutoffSignedAnalyticFamily hf hL hfinite ε ha
      (hδ.trans_le hδt) l r j σ b (s : ℂ)).operator - 1) ≤ count Ω ((d : ℝ) / 2) := by
  rw [ordinaryCutoffSignedAnalyticFamily_real_eq_liftNormalized hf hL hfinite ε ha hδ hδt hl
    hε hεδ r hr j hσ hs b hb]
  apply (operatorPositiveIndex_frequencyLift_sub_one_le _ _).trans
  apply (operatorPositiveIndex_contraction_sub_one_le _ _
    (coefficientSymbolMultiplier_selfAdjoint _ b hbreal)
    (norm_coefficientSymbolMultiplier_apply_le _ b hbn)).trans
  apply spatialCutoffNormalized_index_le_count_of_positive_denominator hf hL hfinite _ _ ε
    ((d : ℝ) / 2) t l (div_pos (by exact_mod_cast hd) (by norm_num)) hl _
  exact sourceDenominatorSquare_strictlyPositive_of_symbol_lower ε _ _ _ _ _
    (sq_pos_of_pos (by linarith : 0 < δ / 2))
    (ordinary_real_sourceDenominatorSquare_lower ε hδ hδt hl hε hεδ r hr j hσ hs _)

theorem centralCutoffSignedAnalyticFamily_real_index_le_count
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hd : 0 < d) (ε : ℝ≥0)
    {a δ t s : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hs : 0 ≤ s)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0)
    (hbreal : ∀ ξ, (starRingEnd ℂ) (b.symbol ξ) = b.symbol ξ)
    (hbn : ∀ ξ, ‖b.symbol ξ‖ ≤ 1) :
    operatorPositiveIndex ((centralCutoffSignedAnalyticFamily hf hL hfinite ε ha
      (hδ.trans_le hδt) r b (s : ℂ)).operator - 1) ≤ count Ω ((d : ℝ) / 2) := by
  rw [centralCutoffSignedAnalyticFamily_real_eq_liftNormalized hf hL hfinite ε ha hδ hδt hs r hr b hb]
  apply (operatorPositiveIndex_frequencyLift_sub_one_le _ _).trans
  apply (operatorPositiveIndex_contraction_sub_one_le _ _
    (coefficientSymbolMultiplier_selfAdjoint _ b hbreal)
    (norm_coefficientSymbolMultiplier_apply_le _ b hbn)).trans
  apply spatialCutoffNormalized_index_le_count_of_positive_denominator hf hL hfinite _ _ ε
    ((d : ℝ) / 2) t s (div_pos (by exact_mod_cast hd) (by norm_num)) hs r
  exact sourceDenominatorSquare_strictlyPositive ε _ _ t s (hδ.trans_le hδt) hs r hr

end HighDimensionalNeumannPolya
