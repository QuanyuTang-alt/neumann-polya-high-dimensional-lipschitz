module

public import HighDimensionalNeumannPolya.OriginalCutoffWeightedSources

/-!
The remaining literal source endpoints for the complete weighted
ordinary cutoff perturbation: F*b*J*x*k and the original root k.
Their degree and bound are explicit and independent of dimension.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def controlledWeightedSignedXEndpoint (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) (t : ℝ)
    (b : Point d → ℝ) {M : ℝ} (hM : 0 ≤ M) (hb : ContDiff ℝ 1 b)
    (hv : ∀ y, |b y| ≤ 1) (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (J : ComplexSourceFactor ε t d) : SupportedComplexSourceFactor ε t d :=
  (controlledSignedWeightPart ε t).unitMul
    (controlledSignedXEndpoint ε ha t b hM hb hv hd J)

def weightedSignedXEndpointConstant (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) : ℝ :=
  2 * (1 + (40 * ε + 2)) * weightedSignedEndpointConstant ε ha

theorem weightedSignedXEndpointConstant_nonneg (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) :
    0 ≤ weightedSignedXEndpointConstant ε ha := by
  have h := weightedSignedEndpointConstant_nonneg ε ha
  unfold weightedSignedXEndpointConstant
  positivity

theorem controlledWeightedSignedXEndpoint_degree_bound (ε : ℝ≥0) {a : ℝ}
    (ha : 0 < a) (t : ℝ) (b : Point d → ℝ) {M C : ℝ}
    (hM : 0 ≤ M) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M) (J : ComplexSourceFactor ε t d)
    {N : ℕ} (hN : J.degree ≤ N) (hC : J.bound ≤ C) :
    (controlledWeightedSignedXEndpoint ε ha t b hM hb hv hd J).factor.degree ≤ N + 4 ∧
      (controlledWeightedSignedXEndpoint ε ha t b hM hb hv hd J).factor.bound ≤
        weightedSignedXEndpointConstant ε ha * (1 + M) * C := by
  have he := controlledWeightedSignedEndpoint_degree_bound ε ha t b hM hb hv hd J hN hC
  constructor
  · change 2 + (1 + (1 + 0 + J.degree)) ≤ N + 4
    omega
  · have hbound :
        (controlledWeightedSignedXEndpoint ε ha t b hM hb hv hd J).factor.bound =
          2 * (1 + (40 * ε + 2)) *
            (controlledWeightedSignedEndpoint ε ha t b hM hb hv hd J).factor.bound := by
      change 2 * (1 + sourceWeightPartConstant ε) *
        (2 * (1 + (40 * ε + 2)) *
          (2 * (2 * sourcePhysicalRootConstant ε a ha * (1 + M)) * J.bound)) = _
      change _ = 2 * (1 + (40 * ε + 2)) *
        (2 * (1 + sourceWeightPartConstant ε) *
          (2 * (2 * sourcePhysicalRootConstant ε a ha * (1 + M)) * J.bound))
      ring
    rw [hbound]
    exact (mul_le_mul_of_nonneg_left he.2 (by positivity)).trans_eq
      (by unfold weightedSignedXEndpointConstant; ring)

theorem controlledWeightedSignedXEndpoint_band (ε : ℝ≥0) {a : ℝ}
    (ha : 0 < a) (t : ℝ) (b : Point d → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M) (J : ComplexSourceFactor ε t d)
    {s : Finset (Fin d)} (hs : PhysicalBandSupported s b) :
    ComplexPhysicalBandSupported s
      (controlledWeightedSignedXEndpoint ε ha t b hM hb hv hd J).factor.value :=
  SupportedComplexSourceFactor.unitMul_band _ _
    (physicalSignedXEndpoint_bandSupported ε a t J.value hs)

theorem controlledWeightedSignedXEndpoint_operator (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (b : Point d → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M) (J : ComplexSourceFactor ε t d)
    (q : BoundedSymbol (Point d)) (hq : ∀ ξ, J.value (physicalMomentum ξ) = q.symbol ξ) :
    (controlledWeightedSignedXEndpoint ε ha t b hM hb hv hd J).symbol.operator volume =
      (originalCutoffWeightedSymbol ε t b hb hv q).operator volume *
        (originalSignedProductSymbol ε ha ht 1 0).operator volume := by
  rw [← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  change (1 + (physicalSourceWeightPartFactor ε t).value (physicalMomentum ξ)) *
    physicalSignedXEndpoint ε a t b J.value (physicalMomentum ξ) = _
  rw [physicalSourceWeightPartFactor_literal, physicalSignedXEndpoint_symbol ε ha ht, hq]
  simp only [originalCutoffWeightedSymbol, boundedSymbolMul, angularBoundedSymbol]
  ring

theorem controlledWeightedSignedEndpoint_operator (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (b : Point d → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M) (J : ComplexSourceFactor ε t d)
    (q : BoundedSymbol (Point d)) (hq : ∀ ξ, J.value (physicalMomentum ξ) = q.symbol ξ) :
    (controlledWeightedSignedEndpoint ε ha t b hM hb hv hd J).symbol.operator volume =
      (originalCutoffWeightedSymbol ε t b hb hv q).operator volume *
        (originalSignedProductSymbol ε ha ht 0 0).operator volume := by
  rw [← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  exact (controlledWeightedSignedEndpoint_symbol ε ha ht b hM hb hv hd J q hq ξ).symm

def controlledSignedRoot (ε : ℝ≥0) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    SupportedComplexSourceFactor ε t d where
  factor := physicalSourceRootFactor ε ha t
  source := by
    intro y hy
    change (physicalRootSymbol ε a t y : ℂ) = 0
    rw [physicalRootSymbol_source_zero ε ha t y hy, Complex.ofReal_zero]

theorem controlledSignedRoot_operator (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) :
    (controlledSignedRoot (d := d) ε ha t).symbol.operator volume =
      (originalSignedProductSymbol ε ha ht 0 0).operator volume := by
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  change (physicalRootSymbol ε a t (physicalMomentum ξ) : ℂ) = _
  rw [physicalRootSymbol_physicalMomentum, originalSignedProductSymbol_symbol]
  simp only [pow_zero, Nat.zero_add, pow_one, one_mul]

theorem originalSignedProductSymbol_root_square (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) :
    (originalSignedProductSymbol (d := d) ε ha ht 0 0).operator volume *
        (originalSignedProductSymbol ε ha ht 0 0).operator volume =
      (originalSignedProductSymbol ε ha ht 0 1).operator volume := by
  rw [← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  simp only [boundedSymbolMul, originalSignedProductSymbol_symbol, pow_zero, one_mul,
    Nat.zero_add, pow_one]
  norm_num
  ring

end HighDimensionalNeumannPolya
