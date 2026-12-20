module

public import HighDimensionalNeumannPolya.ComplexSourceWords
public import HighDimensionalNeumannPolya.OriginalSignedNumerator
public import HighDimensionalNeumannPolya.SignedSourceFactors

/-!
The literal endpoint factors k b J and X k b J, together with h and
F - 1. Their source controls concern the actual physical functions.
Evaluation identities connect these functions to the original bounded
momentum multipliers, without changing the unnormalized root k.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def ComplexSourceFactor.ofReal {ε : ℝ≥0} {t : ℝ}
    (f : Point d → ℝ) (N : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ContDiff ℝ 1 f) (hc : SourcePolynomialControl ε t N C f) :
    ComplexSourceFactor ε t d where
  value y := (f y : ℂ)
  degree := N
  bound := C
  bound_nonneg := hC
  smooth := Complex.ofRealCLM.contDiff.comp hf
  control := hc.ofReal (hf.differentiable (by norm_num))

def ComplexSourceFactor.mul {ε : ℝ≥0} {t : ℝ}
    (a b : ComplexSourceFactor ε t d) : ComplexSourceFactor ε t d where
  value y := a.value y * b.value y
  degree := a.degree + b.degree
  bound := 2 * a.bound * b.bound
  bound_nonneg := mul_nonneg (mul_nonneg (by norm_num) a.bound_nonneg) b.bound_nonneg
  smooth := a.smooth.mul b.smooth
  control := a.control.mul (a.smooth.differentiable (by norm_num))
    (b.smooth.differentiable (by norm_num)) a.bound_nonneg b.bound_nonneg b.control

def physicalSourceRootFactor (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ComplexSourceFactor ε t d :=
  .ofReal (physicalRootSymbol ε a t) 1 (sourcePhysicalRootConstant ε a ha)
    (sourcePhysicalRootConstant_nonneg ε ha) (contDiff_physicalRootSymbol ε ha t)
    (sourcePolynomialControl_root ε ha t)

def physicalSourceXFactor (ε : ℝ≥0) (t : ℝ) : ComplexSourceFactor ε t d :=
  .ofReal (physicalXSymbol ε ((d : ℝ) / 2) t) 1 (1 + (40 * ε + 2))
    (by positivity) (contDiff_physicalXSymbol ε _ t) (sourcePolynomialControl_X ε t)

def physicalSourceHFactor (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ComplexSourceFactor ε t d :=
  .ofReal (physicalSourceH ε a t) 2 (2 * sourcePhysicalRootConstant ε a ha ^ 2)
    (by positivity) (contDiff_physicalSourceH ε ha t) (sourcePolynomialControl_h ε ha t)

def physicalSourceWeightPartFactor (ε : ℝ≥0) (t : ℝ) : ComplexSourceFactor ε t d :=
  .ofReal (physicalSourceWeightPart ε t) 2 (sourceWeightPartConstant ε)
    (by
      unfold sourceWeightPartConstant
      have hK := FrozenTrial.transitionDerivativeBound_pos.le
      positivity)
    (contDiff_physicalSourceWeightPart ε t) (sourcePolynomialControl_weightPart ε t)

def physicalAngularFactor (ε : ℝ≥0) (t : ℝ) (b : Point d → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hb : ContDiff ℝ 1 b)
    (hv : ∀ y, |b y| ≤ 1) (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M) :
    ComplexSourceFactor ε t d where
  value y := (b y : ℂ)
  degree := 0
  bound := 1 + M
  bound_nonneg := by positivity
  smooth := Complex.ofRealCLM.contDiff.comp hb
  control := complexSourcePolynomialControl_realAngular ε t hM
    (hb.differentiable (by norm_num)) hv hd

def physicalSignedEndpoint (ε : ℝ≥0) (a t : ℝ)
    (b : Point d → ℝ) (J : Point d → ℂ) (y : Point d) : ℂ :=
  (physicalRootSymbol ε a t y : ℂ) * (b y : ℂ) * J y

def physicalSignedXEndpoint (ε : ℝ≥0) (a t : ℝ)
    (b : Point d → ℝ) (J : Point d → ℂ) (y : Point d) : ℂ :=
  (physicalXSymbol ε ((d : ℝ) / 2) t y : ℂ) * physicalSignedEndpoint ε a t b J y

def physicalSignedEndpointFactor (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) (t : ℝ)
    (b : Point d → ℝ) {M : ℝ} (hM : 0 ≤ M) (hb : ContDiff ℝ 1 b)
    (hv : ∀ y, |b y| ≤ 1) (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (J : ComplexSourceFactor ε t d) : ComplexSourceFactor ε t d :=
  ((physicalSourceRootFactor ε ha t).mul (physicalAngularFactor ε t b hM hb hv hd)).mul J

theorem physicalSignedEndpointFactor_value (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) (t : ℝ)
    (b : Point d → ℝ) {M : ℝ} (hM : 0 ≤ M) (hb : ContDiff ℝ 1 b)
    (hv : ∀ y, |b y| ≤ 1) (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (J : ComplexSourceFactor ε t d) :
    (physicalSignedEndpointFactor ε ha t b hM hb hv hd J).value =
      physicalSignedEndpoint ε a t b J.value := rfl

def physicalSignedXEndpointFactor (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) (t : ℝ)
    (b : Point d → ℝ) {M : ℝ} (hM : 0 ≤ M) (hb : ContDiff ℝ 1 b)
    (hv : ∀ y, |b y| ≤ 1) (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (J : ComplexSourceFactor ε t d) : ComplexSourceFactor ε t d :=
  (physicalSourceXFactor ε t).mul (physicalSignedEndpointFactor ε ha t b hM hb hv hd J)

theorem physicalSignedXEndpointFactor_value (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) (t : ℝ)
    (b : Point d → ℝ) {M : ℝ} (hM : 0 ≤ M) (hb : ContDiff ℝ 1 b)
    (hv : ∀ y, |b y| ≤ 1) (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (J : ComplexSourceFactor ε t d) :
    (physicalSignedXEndpointFactor ε ha t b hM hb hv hd J).value =
      physicalSignedXEndpoint ε a t b J.value := rfl

theorem physicalRootSymbol_source_zero (ε : ℝ≥0) {a : ℝ} (ha : 0 < a)
    (t : ℝ) (y : Point d) (hy : physicalXSymbol ε ((d : ℝ) / 2) t y < -1) :
    physicalRootSymbol ε a t y = 0 := by
  exact FrozenTrial.cutoffRoot_zero ha (by
    change physicalXSymbol ε ((d : ℝ) / 2) t y ≤ _
    linarith only [hy, ha])

theorem physicalSignedEndpoint_sourceSupported (ε : ℝ≥0) {a : ℝ}
    (ha : 0 < a) (t : ℝ) (b : Point d → ℝ) (J : Point d → ℂ) :
    ComplexPhysicalSourceSupported ε t (physicalSignedEndpoint ε a t b J) := by
  intro y hy
  simp only [physicalSignedEndpoint, physicalRootSymbol_source_zero ε ha t y hy,
    Complex.ofReal_zero, zero_mul]

theorem physicalSignedXEndpoint_sourceSupported (ε : ℝ≥0) {a : ℝ}
    (ha : 0 < a) (t : ℝ) (b : Point d → ℝ) (J : Point d → ℂ) :
    ComplexPhysicalSourceSupported ε t (physicalSignedXEndpoint ε a t b J) := by
  intro y hy
  rw [physicalSignedXEndpoint, physicalSignedEndpoint_sourceSupported ε ha t b J y hy,
    mul_zero]

theorem physicalSignedEndpoint_bandSupported (ε : ℝ≥0) (a t : ℝ)
    {b : Point d → ℝ} (J : Point d → ℂ) {s : Finset (Fin d)}
    (hb : PhysicalBandSupported s b) :
    ComplexPhysicalBandSupported s (physicalSignedEndpoint ε a t b J) := by
  intro y hy
  simp only [physicalSignedEndpoint, hb y hy, Complex.ofReal_zero, mul_zero, zero_mul]

theorem physicalSignedXEndpoint_bandSupported (ε : ℝ≥0) (a t : ℝ)
    {b : Point d → ℝ} (J : Point d → ℂ) {s : Finset (Fin d)}
    (hb : PhysicalBandSupported s b) :
    ComplexPhysicalBandSupported s (physicalSignedXEndpoint ε a t b J) := by
  intro y hy
  rw [physicalSignedXEndpoint, physicalSignedEndpoint_bandSupported ε a t J hb y hy,
    mul_zero]

theorem physicalSourceHFactor_sourceSupported (ε : ℝ≥0) {a : ℝ}
    (ha : 0 < a) (t : ℝ) :
    ComplexPhysicalSourceSupported ε t (physicalSourceHFactor (d := d) ε ha t).value := by
  intro y hy
  simp only [physicalSourceHFactor, ComplexSourceFactor.ofReal, physicalSourceH,
    physicalRootSymbol_source_zero ε ha t y hy, zero_mul, Complex.ofReal_zero]

theorem physicalSourceWeightPartFactor_sourceSupported (ε : ℝ≥0) (t : ℝ) :
    ComplexPhysicalSourceSupported ε t (physicalSourceWeightPartFactor (d := d) ε t).value := by
  intro y hy
  exact congrArg Complex.ofReal (physicalSourceWeightPart_supported ε t y hy)

theorem physicalSourceWeightPartFactor_literal (ε : ℝ≥0) (t : ℝ) (ξ : Point d) :
    (physicalSourceWeightPartFactor ε t).value (physicalMomentum ξ) =
      (originalAnalyticWeightSymbol ε ((d : ℝ) / 2) t).symbol ξ - 1 := by
  change (physicalSourceWeightPart ε t (physicalMomentum ξ) : ℂ) = _
  rw [physicalSourceWeightPart_literal, Complex.ofReal_sub, Complex.ofReal_one]
  rfl

theorem physicalSignedEndpoint_symbol (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (b : Point d → ℝ) (J : Point d → ℂ)
    (ξ : Point d) :
    physicalSignedEndpoint ε a t b J (physicalMomentum ξ) =
      (originalSignedProductSymbol ε ha ht 0 0).symbol ξ *
        (b (physicalMomentum ξ) : ℂ) * J (physicalMomentum ξ) := by
  rw [physicalSignedEndpoint, physicalRootSymbol_physicalMomentum,
    originalSignedProductSymbol_symbol]
  simp only [pow_zero, Nat.zero_add, pow_one, one_mul]

theorem physicalSignedXEndpoint_symbol (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (b : Point d → ℝ) (J : Point d → ℂ)
    (ξ : Point d) :
    physicalSignedXEndpoint ε a t b J (physicalMomentum ξ) =
      (originalSignedProductSymbol ε ha ht 1 0).symbol ξ *
        (b (physicalMomentum ξ) : ℂ) * J (physicalMomentum ξ) := by
  rw [physicalSignedXEndpoint, physicalXSymbol_physicalMomentum,
    physicalSignedEndpoint_symbol ε ha ht, originalSignedProductSymbol_symbol,
    originalSignedProductSymbol_symbol]
  simp only [pow_zero, Nat.zero_add, pow_one, one_mul, Complex.ofReal_mul]
  ring

end HighDimensionalNeumannPolya
