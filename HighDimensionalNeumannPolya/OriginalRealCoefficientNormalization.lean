module

public import HighDimensionalNeumannPolya.PositiveIndexPullback
public import HighDimensionalNeumannPolya.CutoffSignedAnalyticFamilies
public import HighDimensionalNeumannPolya.SourceInverseDenominator

/-!
The actual real ordinary and central localized inverse-root operators
compress to the angular multiplier times the actual inverse denominator
square root. Ordinary real variation changes the trial modulation vector,
while retaining the original regularization and numerator.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 1200000

open MeasureTheory Set TopologicalSpace ComplexOrder
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def realCoordinateShift (r : Point d) (j : Fin d) (σ s : ℝ) : Point d :=
  WithLp.toLp 2 (fun i => r i + if i = j then σ * s else 0)

theorem analyticCoordinateShift_real (r : Point d) (j : Fin d) (σ s : ℝ) :
    analyticCoordinateShift r j σ (s : ℂ) =
      fun i => (realCoordinateShift r j σ s i : ℂ) := by
  funext i
  change (r i : ℂ) + (if i = j then (σ : ℂ) * (s : ℂ) else 0) =
    (r i + if i = j then σ * s else 0 : ℝ)
  by_cases hij : i = j <;>
    simp only [hij,
      ↓reduceIte, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_zero]

theorem ordinaryFrozenDenominator_real_shift (ε : ℝ≥0) (t l : ℝ)
    (r ξ : Point d) (j : Fin d) {σ : ℝ} (hσ : |σ| = 1) (s : ℝ) :
    ordinaryFrozenDenominatorPolynomial ε t l r ξ j σ (s : ℂ) =
      (((frozenDSymbol ε t (realCoordinateShift r j σ s) ξ) ^ 2 +
        l * FrozenTrial.centralCutoff (‖physicalMomentum ξ‖ ^ 2 / ((d : ℝ) / 2)) : ℝ) : ℂ) := by
  rw [← analyticFrozenDenominator_coordinateShift ε t l r ξ j hσ,
    analyticFrozenDenominator, analyticCoordinateShift_real, analyticFrozenD_real]
  simp only [physicalCentralCutoff, Complex.ofReal_add, Complex.ofReal_pow]

theorem centralFrozenDenominator_real (ε : ℝ≥0) (t : ℝ) (r ξ : Point d) (s : ℝ) :
    centralFrozenDenominatorPolynomial ε t r ξ (s : ℂ) =
      (((frozenDSymbol ε t r ξ) ^ 2 +
        s * FrozenTrial.centralCutoff (‖physicalMomentum ξ‖ ^ 2 / ((d : ℝ) / 2)) : ℝ) : ℂ) := by
  rw [centralFrozenDenominatorPolynomial, centralDenominatorPolynomial_real]
  rfl

theorem sourceDenominatorSquare_strictlyPositive_of_symbol_lower
    (ε : ℝ≥0) (R : ℝ≥0) (p t l : ℝ) (r : Point d)
    {δ : ℝ} (hδ : 0 < δ)
    (hlo : ∀ ξ, δ ≤ (sourceDenominatorSquareWeight ε R p t l r).symbol ξ) :
    IsStrictlyPositive (sourceDenominatorSquare ε R p t l r) := by
  rw [← sourceDenominatorSquareWeight_operator]
  let A := sourceDenominatorSquareWeight (d := d) ε R p t l r
  apply operator_strictlyPositive_of_lower_bound A.operator A.operator_selfAdjoint hδ
  intro u
  rw [coefficient_symbol_inner_eq_integral A.operator A.symbol u (A.operator_coeFn u),
    ← coefficient_norm_sq_integral u, ← integral_const_mul]
  apply integral_mono ((coefficient_norm_sq_integrable u).const_mul δ)
    (coefficient_symbol_inner_integrable A.operator A.symbol u (A.operator_coeFn u))
  intro ξ
  exact mul_le_mul_of_nonneg_right (hlo ξ) (sq_nonneg _)

theorem coefficient_inversePrincipalRoot_eq (R : ℝ≥0)
    (a : FrequencyWeight d R) (m : BoundedSymbol (Point d)) {δ : ℝ}
    (hδ : 0 < δ) (ha : ∀ ξ, δ ≤ a.symbol ξ)
    (hm : ∀ ξ, m.symbol ξ = (Complex.sqrt (a.symbol ξ : ℂ))⁻¹) :
    coefficientSymbolMultiplier R m = inverseDenominatorSqrt a.operator := by
  rw [a.inverseSqrt_operator δ hδ ha]
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [coefficientSymbolMultiplier_coeFn R m u,
    (a.inverseSqrt δ hδ ha).operator_coeFn u] with ξ h₁ h₂
  rw [h₁, h₂, hm]
  have hn : (0 : ℂ) ≤ (a.symbol ξ : ℂ) :=
    RCLike.nonneg_iff.mpr ⟨(hδ.trans_le (ha ξ)).le, Complex.ofReal_im (a.symbol ξ)⟩
  rw [Complex.sqrt_of_nonneg hn]
  simp only [FrequencyWeight.inverseSqrt, Complex.ofReal_re, Complex.ofReal_inv]

theorem frequencyCompression_multiplier_product (R : ℝ≥0)
    (b m : BoundedSymbol (Point d)) :
    frequencyCompression R (b.operator volume * m.operator volume) =
      coefficientSymbolMultiplier R b * coefficientSymbolMultiplier R m := by
  change frequencyCompression R ((b.operator volume).comp (m.operator volume)) = _
  rw [frequencyCompression_multiplier_left, frequencyCompression_multiplier]
  rfl

theorem ordinary_real_sourceDenominatorSquare_lower (ε : ℝ≥0)
    {δ t l s σ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val) (R : ℝ≥0) (ξ : Point d) :
    (δ / 2) ^ 2 ≤ (sourceDenominatorSquareWeight ε R ((d : ℝ) / 2) t l
      (realCoordinateShift r j σ s)).symbol ξ := by
  have hh := ordinaryFrozenDenominator_shifted_re_lower ε hδ hδt hl hε hεδ
    r ξ hr j hσ hs (le_refl (0 : ℝ))
    (mul_nonneg ε.coe_nonneg (decayWeight_pos j.val).le)
  simp only [Complex.ofReal_zero, mul_zero, add_zero] at hh
  rw [ordinaryFrozenDenominator_real_shift ε t l r ξ j hσ s, Complex.ofReal_re] at hh
  simpa only [sourceDenominatorSquareWeight_symbol] using hh

theorem coefficient_ordinaryRealInverseRoot (ε : ℝ≥0)
    {δ t l s σ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val) (R : ℝ≥0) :
    coefficientSymbolMultiplier R
      (ordinaryShiftedUpperInverseRootSymbol ε hδ hδt hl hε hεδ r hr j hσ hs
        (le_refl (0 : ℝ)) (mul_nonneg ε.coe_nonneg (decayWeight_pos j.val).le)) =
      inverseDenominatorSqrt (sourceDenominatorSquare ε R ((d : ℝ) / 2) t l
        (realCoordinateShift r j σ s)) := by
  rw [← sourceDenominatorSquareWeight_operator]
  apply coefficient_inversePrincipalRoot_eq R _ _ (sq_pos_of_pos (by linarith : 0 < δ / 2))
    (ordinary_real_sourceDenominatorSquare_lower ε hδ hδt hl hε hεδ r hr j hσ hs R)
  intro ξ
  change (Complex.sqrt (ordinaryFrozenDenominatorPolynomial ε t l r ξ j σ
    ((s : ℂ) + Complex.I * 0)))⁻¹ = _
  rw [mul_zero, add_zero, ordinaryFrozenDenominator_real_shift ε t l r ξ j hσ s,
    sourceDenominatorSquareWeight_symbol]

theorem coefficient_centralRealInverseRoot (ε : ℝ≥0)
    {δ t s : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (hs : 0 ≤ s)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (R : ℝ≥0) :
    coefficientSymbolMultiplier R (centralUpperInverseRootSymbol ε hδ hδt hs r hr 0) =
      inverseDenominatorSqrt (sourceDenominatorSquare ε R ((d : ℝ) / 2) t s r) := by
  rw [← sourceDenominatorSquareWeight_operator]
  apply coefficient_inversePrincipalRoot_eq R _ _ (sq_pos_of_pos (hδ.trans_le hδt))
    (sourceDenominatorSquareWeight_ge ε R ((d : ℝ) / 2) t s (hδ.trans_le hδt).le hs r hr)
  intro ξ
  change (Complex.sqrt (centralFrozenDenominatorPolynomial ε t r ξ
    ((s : ℂ) + Complex.I * 0)))⁻¹ = _
  rw [mul_zero, add_zero, centralFrozenDenominator_real,
    sourceDenominatorSquareWeight_symbol]

theorem frequencyCompression_ordinaryLocalizedAnalyticFamily_real (ε : ℝ≥0)
    {δ t l s σ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0) :
    let R := frozenFrequencyRadius ε ((d : ℝ) / 2) t
    frequencyCompression R (ordinaryLocalizedAnalyticFamily ε t l r j σ b (s : ℂ)) =
      coefficientSymbolMultiplier R b * inverseDenominatorSqrt
        (sourceDenominatorSquare ε R ((d : ℝ) / 2) t l (realCoordinateShift r j σ s)) := by
  have he := ordinaryLocalizedAnalyticFamily_shifted_eq ε hδ hδt hl hε hεδ
    r hr j hσ hs (le_refl (0 : ℝ))
    (mul_nonneg ε.coe_nonneg (decayWeight_pos j.val).le) b hb
  simp only [Complex.ofReal_zero, mul_zero, add_zero] at he
  dsimp only
  rw [he, frequencyCompression_multiplier_product,
    coefficient_ordinaryRealInverseRoot ε hδ hδt hl hε hεδ r hr j hσ hs]

theorem frequencyCompression_centralLocalizedAnalyticFamily_real (ε : ℝ≥0)
    {δ t s : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (hs : 0 ≤ s)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : BoundedSymbol (Point d))
    (hb : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ 0 → b.symbol ξ = 0) :
    let R := frozenFrequencyRadius ε ((d : ℝ) / 2) t
    frequencyCompression R (centralLocalizedAnalyticFamily ε t r b (s : ℂ)) =
      coefficientSymbolMultiplier R b * inverseDenominatorSqrt
        (sourceDenominatorSquare ε R ((d : ℝ) / 2) t s r) := by
  have he := centralLocalizedAnalyticFamily_eq ε hδ hδt hs r hr b 0 hb
  simp only [Complex.ofReal_zero, mul_zero, add_zero] at he
  dsimp only
  rw [he, frequencyCompression_multiplier_product,
    coefficient_centralRealInverseRoot ε hδ hδt hs r hr]

end HighDimensionalNeumannPolya
