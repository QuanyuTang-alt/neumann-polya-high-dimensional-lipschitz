module

public import HighDimensionalNeumannPolya.ConvexRetainedProfiles
public import HighDimensionalNeumannPolya.BoundedSymbolScaling
public import HighDimensionalNeumannPolya.LowXReferenceSymbol
public import Mathlib.Analysis.Complex.RealDeriv

/-!
The actual numerator along the convex cutoff interpolation, including
the damped term. The free derivative is a signed sum of two literal
increment products, with an explicit dimension-independent bound and
high-frequency support.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def convexLowXOperator (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ t l R : ℝ)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (w : FixedProductPowers) (s : ℝ) : FreeL2 d →L[ℂ] FreeL2 d :=
  ((1 - s : ℝ) : ℂ) • (fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr w).operator volume +
    (s : ℂ) • (fixedProductLowXSymbol ε a ha δ t l (2 * R) hδ hδt hl
      (by positivity) r hr w).operator volume

def convexLowXIncrementOperator (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ t l R : ℝ)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (w : FixedProductPowers) : FreeL2 d →L[ℂ] FreeL2 d :=
  (fixedProductLowXSymbol ε a ha δ t l (2 * R) hδ hδt hl
    (by positivity) r hr w).operator volume -
      (fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr w).operator volume

theorem convexLowXOperator_symbol (ε : ℝ≥0) {a δ t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (w : FixedProductPowers) :
    (convexRetainedSymbol ε a ha δ t l R s hδ hδt hl hR hs hs1 r hr
      ⟨w, 1, 0⟩ (by norm_num)).operator volume =
        convexLowXOperator ε a ha δ t l R hδ hδt hl hR r hr w s := by
  rw [convexLowXOperator, ← boundedSymbolRealScale_operator, ← boundedSymbolRealScale_operator,
    ← boundedSymbolAdd_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  simp only [convexRetainedSymbol, physicalConvexRetainedProduct, physicalConvexIncrementPower,
    physicalConvexLowXPower, physicalConvexLowXMark, physicalConvexIncrement, physicalRealSymbol,
    boundedSymbolAdd, boundedSymbolRealScale, fixedProductLowXSymbol, physicalLowXCutoff,
    radialCutoffInterpolation, radialRetainedCutoff, physicalHighMark, pow_zero, pow_one, mul_one]
  push_cast
  ring

theorem convexLowXOperator_zero (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (w : FixedProductPowers) :
    convexLowXOperator ε a ha δ t l R hδ hδt hl hR r hr w 0 =
      (fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr w).operator volume := by
  rw [← convexLowXOperator_symbol ε ha hδ hδt hl hR (by norm_num) (by norm_num) r hr w]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  simp only [convexRetainedSymbol, physicalRealSymbol, physicalConvexRetainedProduct,
    physicalConvexIncrementPower, physicalConvexLowXPower, physicalConvexLowXMark,
    radialCutoffInterpolation_zero, radialRetainedCutoff, physicalHighMark,
    fixedProductLowXSymbol, physicalLowXCutoff, pow_one, pow_zero, mul_one]

theorem convexLowXOperator_one (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (w : FixedProductPowers) :
    convexLowXOperator ε a ha δ t l R hδ hδt hl hR r hr w 1 =
      (fixedProductLowXSymbol ε a ha δ t l (2 * R) hδ hδt hl
        (by positivity) r hr w).operator volume := by
  rw [← convexLowXOperator_symbol ε ha hδ hδt hl hR (by norm_num) (by norm_num) r hr w]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  simp only [convexRetainedSymbol, physicalRealSymbol, physicalConvexRetainedProduct,
    physicalConvexIncrementPower, physicalConvexLowXPower, physicalConvexLowXMark,
    radialCutoffInterpolation_one, radialRetainedCutoff, physicalHighMark,
    fixedProductLowXSymbol, physicalLowXCutoff, pow_one, pow_zero, mul_one]

theorem convexLowXOperator_selfAdjoint (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (w : FixedProductPowers) (s : ℝ) :
    IsSelfAdjoint (convexLowXOperator ε a ha δ t l R hδ hδt hl hR r hr w s) := by
  have hc : IsSelfAdjoint ((1 - s : ℝ) : ℂ) := Complex.conj_ofReal _
  have hs : IsSelfAdjoint (s : ℂ) := Complex.conj_ofReal _
  have hsmall := fixedProductLowXSymbol_selfAdjoint ε ha hδ hδt hl hR r hr w
  have hlarge := fixedProductLowXSymbol_selfAdjoint ε ha hδ hδt hl (by positivity : 0 ≤ 2 * R) r hr w
  have h₁ : IsSelfAdjoint (((1 - s : ℝ) : ℂ) •
      (fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr w).operator volume) := hc.smul hsmall
  have h₂ : IsSelfAdjoint ((s : ℂ) •
      (fixedProductLowXSymbol ε a ha δ t l (2 * R) hδ hδt hl (by positivity) r hr w).operator volume) :=
    hs.smul hlarge
  rw [isSelfAdjoint_iff]
  change (((1 - s : ℝ) : ℂ) •
      (fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr w).operator volume +
    (s : ℂ) • (fixedProductLowXSymbol ε a ha δ t l (2 * R) hδ hδt hl
      (by positivity) r hr w).operator volume).adjoint = _
  rw [map_add, h₁.adjoint_eq, h₂.adjoint_eq]
  rfl

theorem hasDerivAt_convexLowXOperator (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (w : FixedProductPowers) (s : ℝ) :
    HasDerivAt (convexLowXOperator ε a ha δ t l R hδ hδt hl hR r hr w)
      (convexLowXIncrementOperator ε a ha δ t l R hδ hδt hl hR r hr w) s := by
  have h := ((((hasDerivAt_const s 1).sub (hasDerivAt_id s)).ofReal_comp).smul_const
    ((fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr w).operator volume)).add
      (((hasDerivAt_id s).ofReal_comp).smul_const
        ((fixedProductLowXSymbol ε a ha δ t l (2 * R) hδ hδt hl (by positivity) r hr w).operator volume))
  change HasDerivAt (convexLowXOperator ε a ha δ t l R hδ hδt hl hR r hr w) _ s at h
  simpa only [zero_sub, Complex.ofReal_neg, Complex.ofReal_one,
    one_smul, neg_smul, neg_add_eq_sub, convexLowXIncrementOperator] using h

def convexDampedNumerator (Ω : Opens (Point d)) (ε : ℝ≥0)
    (a : ℝ) (ha : 0 < a) (δ t l R : ℝ)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) (s : ℝ) : FreeL2 d →L[ℂ] FreeL2 d :=
  let w := convexLowXOperator ε a ha δ t l R hδ hδt hl hR r hr
  let U := w fixedLowXRootPowers s
  threeWeightNumerator (positionProjection Ω) U (w fixedLowXXRootPowers s)
    (w fixedLowXSquarePowers s) (U * dampedPositionOperator Ω τ hτ * U)

def convexReference (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ t l R : ℝ)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (s : ℝ) : FreeL2 d →L[ℂ] FreeL2 d :=
  let w := convexLowXOperator ε a ha δ t l R hδ hδt hl hR r hr
  threeWeightReference (w fixedLowXRootPowers s) (w fixedLowXXRootPowers s)
    (w fixedLowXSquarePowers s)

theorem convexDampedNumerator_selfAdjoint (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) (s : ℝ) :
    IsSelfAdjoint (convexDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ s) := by
  have h := convexLowXOperator_selfAdjoint ε ha hδ hδt hl hR r hr
  exact threeWeightNumerator_selfAdjoint (positionProjection_selfAdjoint Ω) (h _ s) (h _ s) (h _ s)
    ((dampedPositionOperator_selfAdjoint Ω hτ).conjugate_self (h _ s))

theorem convexReference_selfAdjoint (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (s : ℝ) :
    IsSelfAdjoint (convexReference ε a ha δ t l R hδ hδt hl hR r hr s) := by
  have h := convexLowXOperator_selfAdjoint ε ha hδ hδt hl hR r hr
  exact threeWeightReference_selfAdjoint (h _ s) (h _ s) (h _ s)

theorem convexDampedNumerator_endpoints (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    convexDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ 0 =
      fixedLowXDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ ∧
    convexDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ 1 =
      fixedLowXDampedNumerator Ω ε a ha δ t l (2 * R) hδ hδt hl (by positivity) r hr τ hτ := by
  constructor
  · dsimp only [convexDampedNumerator, fixedLowXDampedNumerator]
    simp only [convexLowXOperator_zero, fixedProductLowXDampedOperator]
  · dsimp only [convexDampedNumerator, fixedLowXDampedNumerator]
    simp only [convexLowXOperator_one, fixedProductLowXDampedOperator]

theorem convexReference_endpoints (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    convexReference ε a ha δ t l R hδ hδt hl hR r hr 0 =
      fixedLowXReference ε a ha δ t l R hδ hδt hl hR r hr ∧
    convexReference ε a ha δ t l R hδ hδt hl hR r hr 1 =
      fixedLowXReference ε a ha δ t l (2 * R) hδ hδt hl (by positivity) r hr := by
  constructor
  · dsimp only [convexReference, fixedLowXReference]
    simp only [convexLowXOperator_zero]
  · dsimp only [convexReference, fixedLowXReference]
    simp only [convexLowXOperator_one]

def convexClassicalValue (ε : ℝ≥0) (a t l R s : ℝ) (r ξ : Point d) : ℝ :=
  let x := frozenXSymbol ε ((d : ℝ) / 2) t ξ
  let k := frozenRootSymbol ε a t ξ
  let i := frozenInverseSymbol ε ((d : ℝ) / 2) t l r ξ
  let ρ := radialCutoffInterpolation R s x
  2 * x * k ^ 2 * i ^ 2 * ρ ^ 2 - k ^ 4 * i ^ 2 * ρ ^ 3

def convexClassicalDerivative (ε : ℝ≥0) (a t l R s : ℝ) (r ξ : Point d) : ℝ :=
  let x := frozenXSymbol ε ((d : ℝ) / 2) t ξ
  let k := frozenRootSymbol ε a t ξ
  let i := frozenInverseSymbol ε ((d : ℝ) / 2) t l r ξ
  let ρ := radialCutoffInterpolation R s x
  let Δ := radialCutoffIncrement R x
  4 * x * k ^ 2 * i ^ 2 * ρ * Δ - 3 * k ^ 4 * i ^ 2 * ρ ^ 2 * Δ

theorem hasDerivAt_convexClassicalValue (ε : ℝ≥0) (a t l R s : ℝ) (r ξ : Point d) :
    HasDerivAt (fun v => convexClassicalValue ε a t l R v r ξ)
      (convexClassicalDerivative ε a t l R s r ξ) s := by
  have h := (((hasDerivAt_radialCutoffInterpolation R s
    (frozenXSymbol ε ((d : ℝ) / 2) t ξ)).pow 2).const_mul
      (2 * frozenXSymbol ε ((d : ℝ) / 2) t ξ * frozenRootSymbol ε a t ξ ^ 2 *
        frozenInverseSymbol ε ((d : ℝ) / 2) t l r ξ ^ 2)).sub
          (((hasDerivAt_radialCutoffInterpolation R s
            (frozenXSymbol ε ((d : ℝ) / 2) t ξ)).pow 3).const_mul
              (frozenRootSymbol ε a t ξ ^ 4 * frozenInverseSymbol ε ((d : ℝ) / 2) t l r ξ ^ 2))
  change HasDerivAt (fun v => convexClassicalValue ε a t l R v r ξ) _ s at h
  convert h using 1
  simp only [convexClassicalDerivative, Nat.reduceSub, Nat.cast_ofNat, pow_one]
  ring

def convexReferenceSymbol (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ t l R s : ℝ)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) : BoundedSymbol (Point d) :=
  let w (u : FixedProductPowers) := convexRetainedSymbol ε a ha δ t l R s hδ hδt hl hR hs hs1 r hr
    ⟨u, 1, 0⟩ (by norm_num)
  boundedSymbolSub
    (boundedSymbolAdd (boundedSymbolMul (w fixedLowXXRootPowers) (w fixedLowXRootPowers))
      (boundedSymbolMul (w fixedLowXRootPowers) (w fixedLowXXRootPowers)))
    (boundedSymbolMul (boundedSymbolMul (w fixedLowXRootPowers) (w fixedLowXSquarePowers))
      (w fixedLowXRootPowers))

theorem convexReferenceSymbol_operator (ε : ℝ≥0) {a δ t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    (convexReferenceSymbol ε a ha δ t l R s hδ hδt hl hR hs hs1 r hr).operator volume =
      convexReference ε a ha δ t l R hδ hδt hl hR r hr s := by
  simp only [convexReferenceSymbol, boundedSymbolSub_operator, boundedSymbolAdd_operator,
    boundedSymbolMul_operator, convexLowXOperator_symbol, convexReference, threeWeightReference]

theorem convexReferenceSymbol_value (ε : ℝ≥0) {a δ t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (ξ : Point d) :
    (convexReferenceSymbol ε a ha δ t l R s hδ hδt hl hR hs hs1 r hr).symbol ξ =
      (convexClassicalValue ε a t l R s r ξ : ℂ) := by
  simp only [convexReferenceSymbol, boundedSymbolSub, boundedSymbolAdd, boundedSymbolMul,
    convexRetainedSymbol, physicalConvexRetainedProduct, physicalConvexIncrementPower,
    physicalConvexLowXPower, physicalConvexLowXMark, physicalRealSymbol, physicalFixedProduct,
    physicalXSymbol_physicalMomentum, physicalRootSymbol_physicalMomentum,
    physicalInverseSymbol_physicalMomentum, fixedLowXRootPowers, fixedLowXXRootPowers,
    fixedLowXSquarePowers, convexClassicalValue, pow_zero, pow_one, mul_one]
  push_cast
  ring

def convexDerivativeQuadraticPowers : ConvexRetainedPowers := ⟨⟨1, 1, 2⟩, 1, 1⟩
def convexDerivativeQuarticPowers : ConvexRetainedPowers := ⟨⟨0, 3, 2⟩, 2, 1⟩

def convexDerivativeSymbol (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ t l R s : ℝ)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) : BoundedSymbol (Point d) :=
  boundedSymbolSub
    (boundedSymbolRealScale 4 (convexRetainedSymbol ε a ha δ t l R s hδ hδt hl hR hs hs1 r hr
      convexDerivativeQuadraticPowers (by norm_num [convexDerivativeQuadraticPowers])))
    (boundedSymbolRealScale 3 (convexRetainedSymbol ε a ha δ t l R s hδ hδt hl hR hs hs1 r hr
      convexDerivativeQuarticPowers (by norm_num [convexDerivativeQuarticPowers])))

def convexDerivativeNormBound (δ R : ℝ) : ℝ :=
  4 * fixedProductLowXBound δ (2 * R) convexDerivativeQuadraticPowers.powers +
    3 * fixedProductLowXBound δ (2 * R) convexDerivativeQuarticPowers.powers

theorem convexDerivativeSymbol_value (ε : ℝ≥0) {a δ t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (ξ : Point d) :
    (convexDerivativeSymbol ε a ha δ t l R s hδ hδt hl hR hs hs1 r hr).symbol ξ =
      (convexClassicalDerivative ε a t l R s r ξ : ℂ) := by
  simp only [convexDerivativeSymbol, boundedSymbolSub, boundedSymbolRealScale, convexRetainedSymbol,
    physicalConvexRetainedProduct, physicalConvexIncrementPower, physicalConvexLowXPower,
    physicalConvexLowXMark, physicalConvexIncrement, physicalRealSymbol, physicalFixedProduct,
    physicalXSymbol_physicalMomentum, physicalRootSymbol_physicalMomentum,
    physicalInverseSymbol_physicalMomentum, convexDerivativeQuadraticPowers,
    convexDerivativeQuarticPowers, convexClassicalDerivative, pow_zero, pow_one]
  push_cast
  ring

theorem convexDerivativeSymbol_norm_le (ε : ℝ≥0) {a δ t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    ‖(convexDerivativeSymbol ε a ha δ t l R s hδ hδt hl hR hs hs1 r hr).operator volume‖ ≤
      convexDerivativeNormBound δ R := by
  have h := (convexDerivativeSymbol ε a ha δ t l R s hδ hδt hl hR hs hs1 r hr).norm_operator_le volume
  apply h.trans_eq
  change |(4 : ℝ)| * fixedProductLowXBound δ (2 * R) convexDerivativeQuadraticPowers.powers +
    |(3 : ℝ)| * fixedProductLowXBound δ (2 * R) convexDerivativeQuarticPowers.powers = _
  norm_num only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), convexDerivativeNormBound]

theorem convexDerivativeSymbol_high_supported (ε : ℝ≥0) {a δ t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (ξ : Point d)
    (hx : frozenXSymbol ε ((d : ℝ) / 2) t ξ ≤ R) :
    (convexDerivativeSymbol ε a ha δ t l R s hδ hδt hl hR hs hs1 r hr).symbol ξ = 0 := by
  rw [convexDerivativeSymbol_value ε ha hδ hδt hl hR hs hs1 r hr]
  simp only [convexClassicalDerivative, radialCutoffIncrement_eq_zero hR hx, mul_zero,
    sub_self, Complex.ofReal_zero]

theorem convexDerivativeSymbol_supported (ε : ℝ≥0) {a δ t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (ξ : Point d)
    (hξ : (frozenFrequencyRadius ε ((d : ℝ) / 2) t : ℝ) < ‖ξ‖) :
    (convexDerivativeSymbol ε a ha δ t l R s hδ hδt hl hR hs hs1 r hr).symbol ξ = 0 := by
  have hquadratic := convexRetainedSymbol_supported ε ha hδ hδt hl hR hs hs1 r hr
    convexDerivativeQuadraticPowers (by norm_num [convexDerivativeQuadraticPowers]) ξ hξ
  have hquartic := convexRetainedSymbol_supported ε ha hδ hδt hl hR hs hs1 r hr
    convexDerivativeQuarticPowers (by norm_num [convexDerivativeQuarticPowers]) ξ hξ
  dsimp only [convexDerivativeSymbol, boundedSymbolSub, boundedSymbolRealScale]
  rw [hquadratic, hquartic, mul_zero, mul_zero, sub_self]

end HighDimensionalNeumannPolya
