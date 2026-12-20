module

public import HighDimensionalNeumannPolya.SupportedSquareShellIndependence
public import HighDimensionalNeumannPolya.OriginalSignedEndpointModels

/-!
Supported literal endpoint models k b J, X k b J, h and F-1.
Their scalar reference is the original nu, and their full numerator
is the original signed numerator sandwiched by b J.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def controlledSignedEndpoint (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) (t : ℝ)
    (b : Point d → ℝ) {M : ℝ} (hM : 0 ≤ M) (hb : ContDiff ℝ 1 b)
    (hv : ∀ y, |b y| ≤ 1) (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (J : ComplexSourceFactor ε t d) : SupportedComplexSourceFactor ε t d :=
  ⟨physicalSignedEndpointFactor ε ha t b hM hb hv hd J,
    physicalSignedEndpoint_sourceSupported ε ha t b J.value⟩

def controlledSignedXEndpoint (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) (t : ℝ)
    (b : Point d → ℝ) {M : ℝ} (hM : 0 ≤ M) (hb : ContDiff ℝ 1 b)
    (hv : ∀ y, |b y| ≤ 1) (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (J : ComplexSourceFactor ε t d) : SupportedComplexSourceFactor ε t d :=
  ⟨physicalSignedXEndpointFactor ε ha t b hM hb hv hd J,
    physicalSignedXEndpoint_sourceSupported ε ha t b J.value⟩

def controlledSignedH (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    SupportedComplexSourceFactor ε t d :=
  ⟨physicalSourceHFactor ε ha t, physicalSourceHFactor_sourceSupported ε ha t⟩

def controlledSignedWeightPart (ε : ℝ≥0) (t : ℝ) : SupportedComplexSourceFactor ε t d :=
  ⟨physicalSourceWeightPartFactor ε t, physicalSourceWeightPartFactor_sourceSupported ε t⟩

def controlledSignedNu (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) (t : ℝ)
    (b : Point d → ℝ) {M : ℝ} (hM : 0 ≤ M) (hb : ContDiff ℝ 1 b)
    (hv : ∀ y, |b y| ≤ 1) (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (J : ComplexSourceFactor ε t d) : SupportedComplexSourceFactor ε t d where
  factor := {
    value := physicalSignedNu b J.value ε a t
    degree := 2 * J.degree + 4
    bound := sourceSignedNuConstant ε a ha M J.bound
    bound_nonneg := by
      unfold sourceSignedNuConstant
      exact mul_nonneg (by positivity) (sourceSignedNumeratorConstant_nonneg ε ha)
    smooth := contDiff_physicalSignedNu ε ha t hb J.smooth
    control := complexSourcePolynomialControl_signedNu ε ha t hM J.bound_nonneg
      (hb.differentiable (by norm_num)) (J.smooth.differentiable (by norm_num)) hv hd J.control }
  source := physicalSignedNu_supported ε ha t

theorem controlledSignedEndpoint_band (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) (t : ℝ)
    (b : Point d → ℝ) {M : ℝ} (hM : 0 ≤ M) (hb : ContDiff ℝ 1 b)
    (hv : ∀ y, |b y| ≤ 1) (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (J : ComplexSourceFactor ε t d) {s : Finset (Fin d)} (hbs : PhysicalBandSupported s b) :
    ComplexPhysicalBandSupported s (controlledSignedEndpoint ε ha t b hM hb hv hd J).factor.value :=
  physicalSignedEndpoint_bandSupported ε a t J.value hbs

theorem controlledSignedEndpoint_frozenSupported (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (b : Point d → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M) (J : ComplexSourceFactor ε t d)
    (ξ : Point d) (hξ : frozenXSymbol ε ((d : ℝ) / 2) t ξ < 0) :
    (controlledSignedEndpoint ε ha t b hM hb hv hd J).symbol.symbol ξ = 0 := by
  change physicalSignedEndpoint ε a t b J.value (physicalMomentum ξ) = 0
  rw [physicalSignedEndpoint_symbol ε ha ht,
    originalSignedProductSymbol_frozenSupported ε ha ht 0 0 ξ hξ, zero_mul, zero_mul]

theorem controlledSignedWeightPart_operator (ε : ℝ≥0) (t : ℝ) :
    1 + (controlledSignedWeightPart (d := d) ε t).symbol.operator volume =
      (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).operator volume := by
  rw [← boundedSymbolOne_operator volume, ← boundedSymbolAdd_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  change 1 + (physicalSourceWeightPartFactor ε t).value (physicalMomentum ξ) = _
  rw [physicalSourceWeightPartFactor_literal]
  ring

theorem controlledSignedH_operator (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (controlledSignedH (d := d) ε ha t).symbol.operator volume =
      (originalSignedProductSymbol ε ha ht 0 1).operator volume := by
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  change (physicalSourceH ε a t (physicalMomentum ξ) : ℂ) = _
  rw [physicalSourceH, physicalRootSymbol_physicalMomentum, originalSignedProductSymbol_symbol]
  simp only [pow_zero, one_mul, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

theorem controlledSignedNu_operator (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) (t : ℝ)
    (b : Point d → ℝ) {M : ℝ} (hM : 0 ≤ M) (hb : ContDiff ℝ 1 b)
    (hv : ∀ y, |b y| ≤ 1) (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (J : ComplexSourceFactor ε t d) :
    (controlledSignedNu ε ha t b hM hb hv hd J).symbol.operator volume =
      threeWeightReference
        ((controlledSignedEndpoint ε ha t b hM hb hv hd J).symbol.operator volume)
        ((controlledSignedXEndpoint ε ha t b hM hb hv hd J).symbol.operator volume)
        ((controlledSignedH ε ha t).symbol.operator volume) := by
  unfold threeWeightReference
  rw [← boundedSymbolMul_operator, ← boundedSymbolMul_operator,
    ← boundedSymbolMul_operator, ← boundedSymbolMul_operator,
    ← boundedSymbolAdd_operator, ← boundedSymbolSub_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  change physicalSignedNu b J.value ε a t (physicalMomentum ξ) =
    physicalSignedXEndpoint ε a t b J.value (physicalMomentum ξ) *
      physicalSignedEndpoint ε a t b J.value (physicalMomentum ξ) +
    physicalSignedEndpoint ε a t b J.value (physicalMomentum ξ) *
      physicalSignedXEndpoint ε a t b J.value (physicalMomentum ξ) -
    (physicalSignedEndpoint ε a t b J.value (physicalMomentum ξ) *
      (physicalSourceH ε a t (physicalMomentum ξ) : ℂ)) *
        physicalSignedEndpoint ε a t b J.value (physicalMomentum ξ)
  simp only [physicalSignedNu, physicalSignedScalarNumerator, physicalSourceH,
    physicalSignedXEndpoint, physicalSignedEndpoint, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  ring

section Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem controlledSigned_sandwich_algebra (P K X H₀ L B : H →L[ℂ] H)
    (hBK : B * K = K * B) (hBX : B * X = X * B) :
    threeWeightNumerator P (K * B) (X * B) H₀ ((K * B) * L * (K * B)) =
      B * threeWeightNumerator P K X H₀ (K * L * K) * B := by
  have he : B * threeWeightNumerator P K X H₀ (K * L * K) * B =
      (B * X) * P * (K * B) + (B * K) * P * (X * B) -
        (B * K) * P * H₀ * P * (K * B) + (B * K) * L * (K * B) := by
    simp only [threeWeightNumerator, mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
  rw [he, hBK, hBX]
  rfl

end Algebra

theorem controlledSignedNumerator_operator (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (b : Point d → ℝ) {M : ℝ} (hM : 0 ≤ M) (hb : ContDiff ℝ 1 b)
    (hv : ∀ y, |b y| ≤ 1) (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (J : ComplexSourceFactor ε t d) (q : BoundedSymbol (Point d))
    (hq : ∀ ξ, J.value (physicalMomentum ξ) = q.symbol ξ) :
    sourceThreeWeightNumerator Ω hτ
      (controlledSignedEndpoint ε ha t b hM hb hv hd J)
      (controlledSignedXEndpoint ε ha t b hM hb hv hd J) (controlledSignedH ε ha t) =
      q.operator volume * (angularBoundedSymbol b hb hv).operator volume *
        originalSignedNumerator Ω ε ha ht *
          (angularBoundedSymbol b hb hv).operator volume * q.operator volume := by
  let K : FreeL2 d →L[ℂ] FreeL2 d := (originalSignedProductSymbol ε ha ht 0 0).operator volume
  let X : FreeL2 d →L[ℂ] FreeL2 d := (originalSignedProductSymbol ε ha ht 1 0).operator volume
  let H : FreeL2 d →L[ℂ] FreeL2 d := (originalSignedProductSymbol ε ha ht 0 1).operator volume
  let B := (angularBoundedSymbol b hb hv).operator volume * q.operator volume
  let L := shellDoubleCommutator Ω (supportedMomentumShellTime (d := d) ε t)
  let A := controlledSignedEndpoint ε ha t b hM hb hv hd J
  have hA : A.symbol.operator volume = K * B := by
    exact (controlledSignedEndpoint_operator ε ha ht b hM hb hv hd J q hq).trans
      (mul_assoc _ _ _)
  have hX : (controlledSignedXEndpoint ε ha t b hM hb hv hd J).symbol.operator volume = X * B := by
    exact (controlledSignedXEndpoint_operator ε ha ht b hM hb hv hd J q hq).trans
      (mul_assoc _ _ _)
  have hS : complexSourcePositionOperator Ω hτ A.factor.smooth A.factor.smooth
      A.source A.source .square = (K * B) * L * (K * B) := by
    change A.symbol.operator volume *
      (shellDoubleCommutator Ω (supportedMomentumShellTime (d := d) ε (t + 1)) *
        A.symbol.operator volume) = _
    rw [← mul_assoc, frozenSupported_squareSandwich_shell_add_one Ω hfinite ε t A.symbol A.symbol
      (controlledSignedEndpoint_frozenSupported ε ha ht b hM hb hv hd J)
      (controlledSignedEndpoint_frozenSupported ε ha ht b hM hb hv hd J), hA]
  have hBK : B * K = K * B := by
    dsimp only [B, K]
    rw [mul_assoc, boundedSymbol_operator_mul_comm volume q,
      ← mul_assoc, boundedSymbol_operator_mul_comm volume (angularBoundedSymbol b hb hv), mul_assoc]
  have hBX : B * X = X * B := by
    dsimp only [B, X]
    rw [mul_assoc, boundedSymbol_operator_mul_comm volume q,
      ← mul_assoc, boundedSymbol_operator_mul_comm volume (angularBoundedSymbol b hb hv), mul_assoc]
  change threeWeightNumerator (positionProjection Ω) (A.symbol.operator volume)
    _ _ (complexSourcePositionOperator Ω hτ A.factor.smooth A.factor.smooth
      A.source A.source .square) = _
  rw [hA, hX, controlledSignedH_operator ε ha ht, hS,
    controlledSigned_sandwich_algebra _ K X H L B hBK hBX]
  change B * originalSignedNumerator Ω ε ha ht * B = _
  dsimp only [B]
  conv_lhs =>
    lhs
    lhs
    rw [boundedSymbol_operator_mul_comm volume (angularBoundedSymbol b hb hv) q]
  simp only [mul_assoc]

end HighDimensionalNeumannPolya
