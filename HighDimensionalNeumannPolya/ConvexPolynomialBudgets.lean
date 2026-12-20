module

public import HighDimensionalNeumannPolya.CutoffPolynomialBounds
public import HighDimensionalNeumannPolya.ConvexDerivativeTaylor
public import HighDimensionalNeumannPolya.ConvexVariationComparison

/-!
Polynomial bounds for the literal scalar budgets of the convex cutoff
comparison. The only varying argument is the retained radius.
-/

@[expose] public noncomputable section

open scoped NNReal

namespace HighDimensionalNeumannPolya

theorem cutoffPolynomial_fixedProductLowXBound (δ : ℝ) (z : FixedProductPowers) :
    CutoffPolynomialBound (fun R => fixedProductLowXBound δ R z) := by
  unfold fixedProductLowXBound
  have h := CutoffPolynomialBound.id.add (CutoffPolynomialBound.const 1)
  exact ((h.pow z.m).mul (h.sqrt.pow (z.n + 1))).mul (CutoffPolynomialBound.const _)

theorem cutoffPolynomial_productBudget (δ : ℝ) (ρ : ℝ → ℝ)
    (hρ : ∀ z, CutoffPolynomialBound (fun R => fixedProductLowXBound δ (ρ R) z))
    (us : List FixedProductPowers) :
    CutoffPolynomialBound (fun R => fixedLowXProductBudget δ (ρ R) us) := by
  induction us with
  | nil => exact CutoffPolynomialBound.const 1
  | cons u us ih => exact (hρ u).mul ih

theorem cutoffPolynomial_prefixTrace {α : Type*}
    (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ T : ℝ) (ρ : ℝ → ℝ)
    (hρ : ∀ z, CutoffPolynomialBound (fun R => fixedProductLowXBound δ (ρ R) z))
    (advance : α → FixedProductPowers → α) (C : α → ℝ → ℝ)
    (hC : ∀ z, CutoffPolynomialBound (C z)) (z : α) (us : List FixedProductPowers) :
    CutoffPolynomialBound (fun R =>
      fixedLowXPrefixTraceBudget ε a ha δ T (ρ R) advance (fun v => C v R) z us) := by
  induction us generalizing z with
  | nil => exact CutoffPolynomialBound.const 0
  | cons u us ih =>
    exact (((hC z).mul (CutoffPolynomialBound.const _)).mul
      (cutoffPolynomial_productBudget δ ρ hρ us)).add (ih (advance z u))

theorem cutoffPolynomial_prefixHilbertSchmidt {α : Type*}
    (δ : ℝ) (ρ : ℝ → ℝ)
    (hρ : ∀ z, CutoffPolynomialBound (fun R => fixedProductLowXBound δ (ρ R) z))
    (advance : α → FixedProductPowers → α) (C : α → ℝ → ℝ)
    (hC : ∀ z, CutoffPolynomialBound (C z)) (z : α) (us : List FixedProductPowers) :
    CutoffPolynomialBound (fun R =>
      fixedLowXPrefixHilbertSchmidtBudget δ (ρ R) advance (fun v => C v R) z us) := by
  induction us generalizing z with
  | nil => exact CutoffPolynomialBound.const 0
  | cons u us ih =>
    exact (((hC z).mul (hρ u)).mul
      (cutoffPolynomial_productBudget δ ρ hρ us)).add (ih (advance z u))

theorem cutoffPolynomial_referenceNorm (δ : ℝ) :
    CutoffPolynomialBound (fun R => fixedLowXReferenceNormBound δ R) := by
  have h := cutoffPolynomial_productBudget δ (fun R => R)
    (cutoffPolynomial_fixedProductLowXBound δ)
  exact ((h _).add (h _)).add (h _)

theorem cutoffPolynomial_numeratorDefect (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ T : ℝ) :
    CutoffPolynomialBound (fun R => fixedLowXNumeratorDefectConstant ε a ha δ T R) := by
  have hu := cutoffPolynomial_fixedProductLowXBound δ fixedLowXRootPowers
  have hv := cutoffPolynomial_fixedProductLowXBound δ fixedLowXXRootPowers
  have hk := cutoffPolynomial_fixedProductLowXBound δ fixedLowXSquarePowers
  exact ((((hu.mul hk).add hv).mul (CutoffPolynomialBound.const _)).add
    (hu.mul (CutoffPolynomialBound.const _)) |>.add
      ((hu.pow 2).mul (CutoffPolynomialBound.const _))).add (CutoffPolynomialBound.const _)

theorem cutoffPolynomial_referenceCommutator (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ T : ℝ) :
    CutoffPolynomialBound (fun R => fixedLowXReferenceCommutatorConstant ε a ha δ T R) := by
  have hu := cutoffPolynomial_fixedProductLowXBound δ fixedLowXRootPowers
  have hv := cutoffPolynomial_fixedProductLowXBound δ fixedLowXXRootPowers
  have hk := cutoffPolynomial_fixedProductLowXBound δ fixedLowXSquarePowers
  exact (((CutoffPolynomialBound.const 2).mul
    ((hv.mul (CutoffPolynomialBound.const _)).add (hu.mul (CutoffPolynomialBound.const _)))).add
      ((((CutoffPolynomialBound.const 2).mul hu).mul hk).mul (CutoffPolynomialBound.const _))).add
        ((hu.pow 2).mul (CutoffPolynomialBound.const _))

theorem cutoffPolynomial_convexOpen (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ T : ℝ)
    (k : FixedProductMarkKind) (z : ConvexRetainedPowers)
    (us : List FixedProductPowers) (v : FixedProductPowers) :
    CutoffPolynomialBound (fun R => convexRetainedMarkedOpenBudget ε a ha δ T R k z us v) := by
  let C := convexRetainedMarkedCommutatorConstant ε a ha δ T k
  have hρ (u : FixedProductPowers) :=
    (cutoffPolynomial_fixedProductLowXBound δ u).double
  have hprefix := cutoffPolynomial_prefixHilbertSchmidt δ (fun R => 2 * R) hρ
    ConvexRetainedPowers.advance (fun z _ => C z) (fun _ => CutoffPolynomialBound.const _) z us
  exact (((hprefix.add (CutoffPolynomialBound.const _)).add
    ((CutoffPolynomialBound.const _).mul
      (cutoffPolynomial_productBudget δ (fun R => 2 * R) hρ us))).mul (hρ v)).add
        (CutoffPolynomialBound.const _)

theorem cutoffPolynomial_dampedOperatorNorm (δ : ℝ) (v w : FixedProductPowers) (τ : ℝ≥0) :
    CutoffPolynomialBound (fun R => fixedLowXDampedOperatorNormBound δ R v w τ) :=
  (((cutoffPolynomial_fixedProductLowXBound δ v).mul (CutoffPolynomialBound.const _)).mul
    (cutoffPolynomial_fixedProductLowXBound δ w))

theorem cutoffPolynomial_convexMarkedDefect (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ T : ℝ)
    (k : FixedProductMarkKind) (z : ConvexRetainedPowers) (τ : ℝ≥0) :
    CutoffPolynomialBound (fun R => convexRetainedMarkedDefectConstant ε a ha δ T R k z τ) := by
  have h := cutoffPolynomial_convexOpen ε a ha δ T k z
  exact (((h _ _).add (h _ _)).add (h _ _)).add
    ((CutoffPolynomialBound.const _).mul ((cutoffPolynomial_dampedOperatorNorm δ _ _ τ).double))

theorem cutoffPolynomial_convexWeightedReference (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ T : ℝ)
    (k : FixedProductMarkKind) (z : ConvexRetainedPowers) :
    CutoffPolynomialBound (fun R =>
      convexRetainedMarkedWeightedReferenceConstant ε a ha δ T R k z) :=
  (CutoffPolynomialBound.const _).add
    ((cutoffPolynomial_referenceNorm δ).double.mul (CutoffPolynomialBound.const _))

theorem cutoffPolynomial_convexMarkedDerivative (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ T : ℝ)
    (k : FixedProductMarkKind) (z : ConvexRetainedPowers) (q : ℝ≥0) (f : ℝ → ℂ) :
    CutoffPolynomialBound (fun R =>
      convexRetainedMarkedDerivativeConstant ε a ha δ T R k z q f) :=
  ((CutoffPolynomialBound.const _).mul (CutoffPolynomialBound.const _)).add
    ((CutoffPolynomialBound.const _).mul
      (cutoffPolynomial_convexWeightedReference ε a ha δ T k z))

theorem cutoffPolynomial_convexLinearTrace (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ T : ℝ)
    (k : FixedProductMarkKind) (z : ConvexRetainedPowers) (q : ℝ≥0) (f : ℝ → ℂ) :
    CutoffPolynomialBound (fun R =>
      convexRetainedMarkedLinearTraceConstant ε a ha δ T R k z q f) := by
  let C z R := convexRetainedMarkedDerivativeConstant ε a ha δ T R k z q f
  have hC : ∀ z, CutoffPolynomialBound (C z) :=
    fun z => cutoffPolynomial_convexMarkedDerivative ε a ha δ T k z q f
  have hρ (u : FixedProductPowers) :=
    (cutoffPolynomial_fixedProductLowXBound δ u).double
  have h := cutoffPolynomial_prefixTrace ε a ha δ T (fun R => 2 * R) hρ
    ConvexRetainedPowers.advance C hC z
  exact ((((h _).add (h _)).add (h _)).add (CutoffPolynomialBound.const _)).add
    ((hC z).mul (CutoffPolynomialBound.const _))

theorem cutoffPolynomial_convexDerivativeNorm (δ : ℝ) :
    CutoffPolynomialBound (fun R => convexDerivativeNormBound δ R) :=
  ((CutoffPolynomialBound.const 4).mul
    ((cutoffPolynomial_fixedProductLowXBound δ _).double)).add
      ((CutoffPolynomialBound.const 3).mul ((cutoffPolynomial_fixedProductLowXBound δ _).double))

theorem cutoffPolynomial_convexDerivativeLinearTrace (ε : ℝ≥0)
    (a : ℝ) (ha : 0 < a) (δ T : ℝ) (q : ℝ≥0) (f : ℝ → ℂ) :
    CutoffPolynomialBound (fun R =>
      convexDerivativeLinearTraceConstant ε a ha δ T R q f) :=
  ((CutoffPolynomialBound.const 4).mul (cutoffPolynomial_convexLinearTrace ε a ha δ T _ _ q f)).add
    ((CutoffPolynomialBound.const 3).mul (cutoffPolynomial_convexLinearTrace ε a ha δ T _ _ q f))

theorem cutoffPolynomial_convexVariation (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ T : ℝ) :
    CutoffPolynomialBound (fun R => convexVariationPolynomialConstant ε a ha δ T R) := by
  have hD (w us v) := cutoffPolynomial_convexOpen ε a ha δ T .highX (convexIncrementPowers w) us v
  have hb := (cutoffPolynomial_fixedProductLowXBound δ fixedLowXRootPowers).double
  let C := convexRetainedMarkedCommutatorConstant ε a ha δ T .highX
  have h₁ := ((CutoffPolynomialBound.const 2).mul
    (hD fixedLowXXRootPowers [] fixedLowXRootPowers)).add
      (CutoffPolynomialBound.const (C ((convexIncrementPowers fixedLowXXRootPowers).advance
        fixedLowXRootPowers)))
  have h₂ := ((CutoffPolynomialBound.const 2).mul
    (hD fixedLowXRootPowers [] fixedLowXXRootPowers)).add
      (CutoffPolynomialBound.const (C ((convexIncrementPowers fixedLowXRootPowers).advance
        fixedLowXXRootPowers)))
  have h₃ := ((CutoffPolynomialBound.const 2).mul
    (hD fixedLowXRootPowers [fixedLowXSquarePowers] fixedLowXRootPowers)).add
      (CutoffPolynomialBound.const (C (((convexIncrementPowers fixedLowXRootPowers).advance
        fixedLowXSquarePowers).advance fixedLowXRootPowers)))
  have h₄ := ((hb.pow 2).mul (CutoffPolynomialBound.const
    (C (convexIncrementPowers fixedLowXSquarePowers)))).add
      (hb.mul (hD fixedLowXSquarePowers [] fixedLowXRootPowers))
  simpa only [convexVariationPolynomialConstant, convexIncrementOpenBudget, C, add_assoc] using
    ((h₁.add h₂).add h₃).add h₄

end HighDimensionalNeumannPolya
