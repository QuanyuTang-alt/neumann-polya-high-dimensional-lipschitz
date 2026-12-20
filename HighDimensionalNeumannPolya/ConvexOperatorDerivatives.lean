module

public import HighDimensionalNeumannPolya.ConvexNumerator

/-!
Norm-topology differentiation of the actual cutoff interpolation.
The derivative of the free operator is exactly the signed high-factor
multiplier, rather than a separately postulated exterior weight.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def threeWeightReferenceVariation (U V K U' V' K' : H →L[ℂ] H) : H →L[ℂ] H :=
  V' * U + V * U' + U' * V + U * V' - (U' * K * U + U * K' * U + U * K * U')

def threeWeightDampedVariation (P S U V K U' V' K' : H →L[ℂ] H) : H →L[ℂ] H :=
  V' * P * U + V * P * U' + U' * P * V + U * P * V' -
    (U' * P * K * P * U + U * P * K' * P * U + U * P * K * P * U') +
      U' * S * U + U * S * U'

theorem hasDerivAt_threeWeightReference {U V K : ℝ → H →L[ℂ] H}
    {U' V' K' : H →L[ℂ] H} {s : ℝ} (hU : HasDerivAt U U' s)
    (hV : HasDerivAt V V' s) (hK : HasDerivAt K K' s) :
    HasDerivAt (fun v => threeWeightReference (U v) (V v) (K v))
      (threeWeightReferenceVariation (U s) (V s) (K s) U' V' K') s := by
  have h := ((hV.mul hU).add (hU.mul hV)).sub ((hU.mul hK).mul hU)
  change HasDerivAt (fun v => threeWeightReference (U v) (V v) (K v)) _ s at h
  convert h using 1
  unfold threeWeightReferenceVariation
  noncomm_ring

theorem hasDerivAt_threeWeightDamped (P S : H →L[ℂ] H) {U V K : ℝ → H →L[ℂ] H}
    {U' V' K' : H →L[ℂ] H} {s : ℝ} (hU : HasDerivAt U U' s)
    (hV : HasDerivAt V V' s) (hK : HasDerivAt K K' s) :
    HasDerivAt (fun v => threeWeightNumerator P (U v) (V v) (K v) (U v * S * U v))
      (threeWeightDampedVariation P S (U s) (V s) (K s) U' V' K') s := by
  have h := ((((hV.mul_const P).mul hU).add ((hU.mul_const P).mul hV)).sub
    (((((hU.mul_const P).mul hK).mul_const P).mul hU))).add ((hU.mul_const S).mul hU)
  change HasDerivAt
    (fun v => threeWeightNumerator P (U v) (V v) (K v) (U v * S * U v)) _ s at h
  convert h using 1
  simp only [threeWeightDampedVariation, Pi.mul_apply, add_mul, mul_assoc]
  noncomm_ring

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem convexLowXIncrementOperator_symbol (ε : ℝ≥0) {a δ t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (w : FixedProductPowers) :
    (convexRetainedSymbol ε a ha δ t l R s hδ hδt hl hR hs hs1 r hr
      ⟨w, 0, 1⟩ (by norm_num)).operator volume =
        convexLowXIncrementOperator ε a ha δ t l R hδ hδt hl hR r hr w := by
  rw [convexLowXIncrementOperator, ← boundedSymbolSub_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  simp only [convexRetainedSymbol, physicalConvexRetainedProduct, physicalConvexIncrementPower,
    physicalConvexLowXPower, physicalConvexIncrement, physicalRealSymbol,
    boundedSymbolSub, fixedProductLowXSymbol, physicalLowXCutoff, radialCutoffIncrement,
    radialRetainedCutoff, physicalHighMark, pow_zero, pow_one, mul_one]
  push_cast
  ring

theorem convexReferenceVariation_eq_derivativeSymbol (ε : ℝ≥0) {a δ t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    let w := convexLowXOperator ε a ha δ t l R hδ hδt hl hR r hr
    let v := convexLowXIncrementOperator ε a ha δ t l R hδ hδt hl hR r hr
    threeWeightReferenceVariation (w fixedLowXRootPowers s) (w fixedLowXXRootPowers s)
      (w fixedLowXSquarePowers s) (v fixedLowXRootPowers) (v fixedLowXXRootPowers)
        (v fixedLowXSquarePowers) =
          (convexDerivativeSymbol ε a ha δ t l R s hδ hδt hl hR hs hs1 r hr).operator volume := by
  let W (u : FixedProductPowers) :=
    convexRetainedSymbol ε a ha δ t l R s hδ hδt hl hR hs hs1 r hr ⟨u, 1, 0⟩ (by norm_num)
  let D (u : FixedProductPowers) :=
    convexRetainedSymbol ε a ha δ t l R s hδ hδt hl hR hs hs1 r hr ⟨u, 0, 1⟩ (by norm_num)
  let U := W fixedLowXRootPowers
  let V := W fixedLowXXRootPowers
  let K := W fixedLowXSquarePowers
  let U' := D fixedLowXRootPowers
  let V' := D fixedLowXXRootPowers
  let K' := D fixedLowXSquarePowers
  let n := boundedSymbolSub
    (boundedSymbolAdd (boundedSymbolAdd (boundedSymbolAdd (boundedSymbolMul V' U)
      (boundedSymbolMul V U')) (boundedSymbolMul U' V)) (boundedSymbolMul U V'))
    (boundedSymbolAdd (boundedSymbolAdd (boundedSymbolMul (boundedSymbolMul U' K) U)
      (boundedSymbolMul (boundedSymbolMul U K') U)) (boundedSymbolMul (boundedSymbolMul U K) U'))
  have he : threeWeightReferenceVariation (U.operator volume) (V.operator volume) (K.operator volume)
      (U'.operator volume) (V'.operator volume) (K'.operator volume) = n.operator volume := by
    simp only [n, boundedSymbolSub_operator, boundedSymbolAdd_operator, boundedSymbolMul_operator,
      threeWeightReferenceVariation]
  have hsymbol : n.operator volume =
      (convexDerivativeSymbol ε a ha δ t l R s hδ hδt hl hR hs hs1 r hr).operator volume := by
    apply BoundedSymbol.operator_eq_of_symbol_eq
    intro ξ
    rw [convexDerivativeSymbol_value ε ha hδ hδt hl hR hs hs1 r hr]
    simp only [n, U, V, K, U', V', K', W, D, boundedSymbolSub, boundedSymbolAdd, boundedSymbolMul,
      convexRetainedSymbol, physicalConvexRetainedProduct, physicalConvexIncrementPower,
      physicalConvexLowXPower, physicalConvexLowXMark, physicalConvexIncrement, physicalRealSymbol,
      physicalFixedProduct, physicalXSymbol_physicalMomentum, physicalRootSymbol_physicalMomentum,
      physicalInverseSymbol_physicalMomentum, fixedLowXRootPowers, fixedLowXXRootPowers,
      fixedLowXSquarePowers, convexClassicalDerivative, pow_zero, pow_one, mul_one]
    push_cast
    ring
  dsimp only
  rw [← convexLowXOperator_symbol ε ha hδ hδt hl hR hs hs1 r hr,
    ← convexLowXOperator_symbol ε ha hδ hδt hl hR hs hs1 r hr,
    ← convexLowXOperator_symbol ε ha hδ hδt hl hR hs hs1 r hr,
    ← convexLowXIncrementOperator_symbol ε ha hδ hδt hl hR hs hs1 r hr,
    ← convexLowXIncrementOperator_symbol ε ha hδ hδt hl hR hs hs1 r hr,
    ← convexLowXIncrementOperator_symbol ε ha hδ hδt hl hR hs hs1 r hr]
  exact he.trans hsymbol

theorem hasDerivAt_convexReference (ε : ℝ≥0) {a δ t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    HasDerivAt (convexReference ε a ha δ t l R hδ hδt hl hR r hr)
      ((convexDerivativeSymbol ε a ha δ t l R s hδ hδt hl hR hs hs1 r hr).operator volume) s := by
  have h := hasDerivAt_convexLowXOperator ε ha hδ hδt hl hR r hr
  have hreference := hasDerivAt_threeWeightReference (h fixedLowXRootPowers s)
    (h fixedLowXXRootPowers s) (h fixedLowXSquarePowers s)
  rw [convexReferenceVariation_eq_derivativeSymbol ε ha hδ hδt hl hR hs hs1 r hr] at hreference
  exact hreference

def convexNumeratorVariation (Ω : Opens (Point d)) (ε : ℝ≥0)
    (a : ℝ) (ha : 0 < a) (δ t l R : ℝ)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) (s : ℝ) : FreeL2 d →L[ℂ] FreeL2 d :=
  let w := convexLowXOperator ε a ha δ t l R hδ hδt hl hR r hr
  let v := convexLowXIncrementOperator ε a ha δ t l R hδ hδt hl hR r hr
  threeWeightDampedVariation (positionProjection Ω) (dampedPositionOperator Ω τ hτ)
    (w fixedLowXRootPowers s) (w fixedLowXXRootPowers s) (w fixedLowXSquarePowers s)
    (v fixedLowXRootPowers) (v fixedLowXXRootPowers) (v fixedLowXSquarePowers)

theorem hasDerivAt_convexDampedNumerator (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) (s : ℝ) :
    HasDerivAt (convexDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ)
      (convexNumeratorVariation Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ s) s := by
  have h := hasDerivAt_convexLowXOperator ε ha hδ hδt hl hR r hr
  exact hasDerivAt_threeWeightDamped (positionProjection Ω) (dampedPositionOperator Ω τ hτ)
    (h fixedLowXRootPowers s) (h fixedLowXXRootPowers s) (h fixedLowXSquarePowers s)

end HighDimensionalNeumannPolya
