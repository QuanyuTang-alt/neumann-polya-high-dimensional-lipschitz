module

public import HighDimensionalNeumannPolya.RawConvexHighXProfiles

/-!
Exact high-shell prefix merging for all raw product powers. In particular
the initial index may have both interpolation powers equal to zero.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def rawHighXPrefixBudget (R : ℝ) (C : ConvexRetainedPowers → ℝ) :
    ConvexRetainedPowers → List FixedProductPowers → ℝ
  | _, [] => 0
  | z, u :: us => C z * rawCoefficientNormBound (2 * R) u * rawWordProductBudget R us +
      rawHighXPrefixBudget R C (z.advance u) us

def rawHighXOpenBudget (a : ℝ) (ha : 0 < a) (R : ℝ) (z : ConvexRetainedPowers)
    (us : List FixedProductPowers) (v : FixedProductPowers) : ℝ :=
  let C := rawHighXCommutatorConstant a ha
  (rawHighXPrefixBudget R C z us + C (us.foldl ConvexRetainedPowers.advance z) +
    C z * rawWordProductBudget R us) * rawCoefficientNormBound (2 * R) v +
    C ((us.foldl ConvexRetainedPowers.advance z).advance v)

theorem rawWordProductBudget_nonneg {R : ℝ} (hR : 0 ≤ R) (us : List FixedProductPowers) :
    0 ≤ rawWordProductBudget R us := by
  induction us with
  | nil => norm_num [rawWordProductBudget]
  | cons u us ih =>
    exact mul_nonneg (rawCoefficientNormBound_pos (by positivity : 0 ≤ 2 * R) u).le ih

theorem rawHighXPrefixBudget_nonneg {R : ℝ} (hR : 0 ≤ R)
    (C : ConvexRetainedPowers → ℝ) (hC : ∀ z, 0 ≤ C z)
    (z : ConvexRetainedPowers) (us : List FixedProductPowers) :
    0 ≤ rawHighXPrefixBudget R C z us := by
  induction us generalizing z with
  | nil => exact le_refl 0
  | cons u us ih =>
    exact add_nonneg (mul_nonneg (mul_nonneg (hC z)
      (rawCoefficientNormBound_pos (by positivity : 0 ≤ 2 * R) u).le)
      (rawWordProductBudget_nonneg hR us)) (ih (z.advance u))

theorem rawHighXOpenBudget_nonneg {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R)
    (z : ConvexRetainedPowers) (us : List FixedProductPowers) (v : FixedProductPowers) :
    0 ≤ rawHighXOpenBudget a ha R z us v :=
  add_nonneg (mul_nonneg (add_nonneg (add_nonneg
    (rawHighXPrefixBudget_nonneg hR _ (fun _ => Real.sqrt_nonneg _) z us)
    (Real.sqrt_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _) (rawWordProductBudget_nonneg hR us)))
    (rawCoefficientNormBound_pos (by positivity : 0 ≤ 2 * R) v).le) (Real.sqrt_nonneg _)

theorem cutoffPolynomial_rawHighXPrefix (C : ConvexRetainedPowers → ℝ)
    (z : ConvexRetainedPowers) (us : List FixedProductPowers) :
    CutoffPolynomialBound (fun R => rawHighXPrefixBudget R C z us) := by
  induction us generalizing z with
  | nil => exact CutoffPolynomialBound.const 0
  | cons u us ih =>
    exact (((CutoffPolynomialBound.const (C z)).mul
      (cutoffPolynomial_rawCoefficientNormBound u).double).mul
      (cutoffPolynomial_rawWordProduct us)).add (ih (z.advance u))

theorem cutoffPolynomial_rawHighXOpen (a : ℝ) (ha : 0 < a)
    (z : ConvexRetainedPowers) (us : List FixedProductPowers) (v : FixedProductPowers) :
    CutoffPolynomialBound (fun R => rawHighXOpenBudget a ha R z us v) := by
  let C := rawHighXCommutatorConstant a ha
  exact ((((cutoffPolynomial_rawHighXPrefix C z us).add
    (CutoffPolynomialBound.const (C (us.foldl ConvexRetainedPowers.advance z)))).add
    ((CutoffPolynomialBound.const (C z)).mul (cutoffPolynomial_rawWordProduct us))).mul
    (cutoffPolynomial_rawCoefficientNormBound v).double).add
    (CutoffPolynomialBound.const (C ((us.foldl ConvexRetainedPowers.advance z).advance v)))

variable {d : ℕ}

theorem rawHighXPrefix_budget {a R s : ℝ} (ha : 0 < a)
    (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) (C : ConvexRetainedPowers → ℝ)
    (z : ConvexRetainedPowers) (us : List FixedProductPowers) :
    prefixHilbertSchmidtBudget ConvexRetainedPowers.advance C
      (rawConvexCoefficientLetter (d := d) ha hR hs hs1) z us =
        rawHighXPrefixBudget R C z us := by
  induction us generalizing z with
  | nil => rfl
  | cons u us ih =>
    simp only [prefixHilbertSchmidtBudget, rawHighXPrefixBudget,
      rawConvexCoefficientLetter_bound, rawConvexWord_productBudget, ih]

theorem rawHighX_openWord_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R s : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) (H : ℝ)
    (z : ConvexRetainedPowers) (us : List FixedProductPowers) (v : FixedProductPowers) :
    let P := positionProjection Ω
    let M (z : ConvexRetainedPowers) := (rawHighXSymbol (d := d) ha R s H z).operator volume
    let letter := rawConvexCoefficientLetter (d := d) ha hR hs hs1
    let final := (us.foldl ConvexRetainedPowers.advance z).advance v
    IsHilbertSchmidt (M z * projectionWord P (us.map letter) * (letter v).operator - M final * P) ∧
      hilbertSchmidtNorm (M z * projectionWord P (us.map letter) * (letter v).operator - M final * P) ≤
        fixedProductMarkGain 0 .highX H * rawHighXOpenBudget a ha R z us v *
          Real.sqrt (relativeHeatMass Ω hfinite) := by
  let letter := rawConvexCoefficientLetter (d := d) ha hR hs hs1
  let M (z : ConvexRetainedPowers) := (rawHighXSymbol (d := d) ha R s H z).operator volume
  let C := rawHighXCommutatorConstant a ha
  have hm (z : ConvexRetainedPowers) (u : FixedProductPowers) :
      M (z.advance u) = M z * (letter u).operator := by
    dsimp only [M]
    rw [rawConvexCoefficientLetter_operator, ← rawConvexCoefficientOperator_symbol]
    exact (rawHighXSymbol_mul_letter ha R s H z u).symm
  have hc := rawConvexCoefficientLetter_controlled Ω hfinite hpos hd ha hR hs hs1
  have h := projectionPrefix_open_reduction (positionProjection Ω)
    (positionProjection_idempotent Ω) (norm_positionProjection_le Ω)
    (relativeHeatMass_nonneg Ω hfinite hpos hd) (fixedProductMarkGain_pos 0 .highX _).le
    M ConvexRetainedPowers.advance C (fun _ => Real.sqrt_nonneg _) letter us v
    (fun z u _ => hm z u) (fun z => hm z v)
    (rawHighX_commutator_control Ω hfinite hpos hd ha R H hs hs1)
    (fun u _ => hc u) (hc v).1 z
  have hb := rawHighXPrefix_budget (d := d) ha hR hs hs1 C z us
  dsimp only [prefixOpenHilbertSchmidtBudget, letter] at h
  simp only [hb, rawConvexWord_productBudget, rawConvexCoefficientLetter_bound] at h
  simpa only [rawHighXOpenBudget, C] using h

def rawDampedCoefficientNormBound (R : ℝ) (τ : ℝ≥0) : ℝ :=
  rawCoefficientNormBound (2 * R) fixedLowXRootPowers ^ 2 * (2 / (τ : ℝ))

theorem rawDampedCoefficientNormBound_nonneg {R : ℝ} (_hR : 0 ≤ R) (τ : ℝ≥0) :
    0 ≤ rawDampedCoefficientNormBound R τ := by
  unfold rawDampedCoefficientNormBound
  positivity

theorem cutoffPolynomial_rawDampedCoefficientNorm (τ : ℝ≥0) :
    CutoffPolynomialBound (fun R => rawDampedCoefficientNormBound R τ) :=
  (((cutoffPolynomial_rawCoefficientNormBound fixedLowXRootPowers).double).pow 2).mul
    (CutoffPolynomialBound.const (2 / (τ : ℝ)))

theorem norm_rawDampedCoefficient_le (Ω : Opens (Point d)) {a R s : ℝ} (ha : 0 < a)
    (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) (τ : ℝ≥0) (hτ : 0 < τ) :
    let U := rawConvexCoefficientOperator (d := d) ha R fixedLowXRootPowers s
    ‖U * dampedPositionOperator Ω τ hτ * U‖ ≤ rawDampedCoefficientNormBound R τ := by
  have hn := rawConvexCoefficientOperator_norm_le (d := d) ha hR hs hs1 fixedLowXRootPowers
  dsimp only
  apply (norm_mul_le _ _).trans
  apply (mul_le_mul (by
    exact (norm_mul_le _ _).trans (mul_le_mul hn (norm_dampedPositionOperator_le Ω hτ)
      (norm_nonneg _) (rawCoefficientNormBound_pos (by positivity) _).le)) hn
    (norm_nonneg _) (mul_nonneg
      (rawCoefficientNormBound_pos (by positivity : 0 ≤ 2 * R) _).le
      (div_nonneg (by norm_num) τ.coe_nonneg))).trans_eq
  unfold rawDampedCoefficientNormBound
  ring

end HighDimensionalNeumannPolya
