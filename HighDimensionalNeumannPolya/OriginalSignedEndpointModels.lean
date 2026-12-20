module

public import HighDimensionalNeumannPolya.LiteralSignedSourceFactors
public import HighDimensionalNeumannPolya.OrdinaryCentralScalarH

/-!
Both original continued inverse roots as controlled source factors.
The actual endpoint operators are identified with k b D_*^{-1} and
(X k) b D_*^{-1}. The same physical source factors therefore feed the
finite-word estimates in the ordinary and central cases.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def ordinaryInverseRootSourceFactor (hd : 2 ≤ d) (ε : ℝ≥0)
    {δ t T l u σ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hε : (ε : ℝ) ≤ 1 / 1000)
    (hεδ : (ε : ℝ) ≤ δ / 1000) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val) :
    ComplexSourceFactor ε t d where
  value := physicalOrdinaryInverseRoot ε t l u σ r j
  degree := 2
  bound := (δ / 2)⁻¹ + ((δ / 2)⁻¹) ^ 3 * sourceOrdinaryDenominatorConstant ε T
  bound_nonneg := by
    have hC := sourceOrdinaryDenominatorConstant_nonneg ε T
    positivity
  smooth := contDiff_physicalOrdinaryInverseRoot ε hδ hδt hl hε hεδ r hr j hσ hu huε
  control := complexSourcePolynomialControl_ordinaryInverseRoot hd ε hδ hδt htT
    hl hl2 hε hεδ r hr j hσ hu huε

def centralInverseRootSourceFactor (hd : 2 ≤ d) (ε : ℝ≥0)
    {δ t T s u : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hε : (ε : ℝ) ≤ 1)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (hu : |u| ≤ 1 / 2) : ComplexSourceFactor ε t d where
  value := physicalCentralInverseRoot ε t r ((s : ℂ) + Complex.I * u)
  degree := 2
  bound := δ⁻¹ + (δ⁻¹) ^ 3 * sourceCentralDenominatorConstant ε T
  bound_nonneg := by
    have hC := sourceCentralDenominatorConstant_nonneg ε T
    positivity
  smooth := contDiff_physicalCentralInverseRoot ε hδ hδt hs r hr u
  control := complexSourcePolynomialControl_centralInverseRoot hd ε hδ hδt htT
    hs hs2 hε r hr hu

def angularBoundedSymbol (b : Point d → ℝ) (hb : ContDiff ℝ 1 b)
    (hv : ∀ y, |b y| ≤ 1) : BoundedSymbol (Point d) where
  symbol ξ := (b (physicalMomentum ξ) : ℂ)
  measurable := Complex.measurable_ofReal.comp
    (hb.continuous.measurable.comp (by unfold physicalMomentum; fun_prop))
  bound := 1
  norm_le ξ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hv _

theorem controlledSignedEndpoint_operator (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (b : Point d → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hb : ContDiff ℝ 1 b)
    (hv : ∀ y, |b y| ≤ 1) (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (J : ComplexSourceFactor ε t d) (q : BoundedSymbol (Point d))
    (hq : ∀ ξ, J.value (physicalMomentum ξ) = q.symbol ξ) :
    (complexSourceBoundedSymbol
      (physicalSignedEndpointFactor ε ha t b hM hb hv hd J).smooth
      (physicalSignedEndpoint_sourceSupported ε ha t b J.value)).operator volume =
        (originalSignedProductSymbol ε ha ht 0 0).operator volume *
          (angularBoundedSymbol b hb hv).operator volume * q.operator volume := by
  rw [← boundedSymbolMul_operator, ← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  change physicalSignedEndpoint ε a t b J.value (physicalMomentum ξ) = _
  rw [physicalSignedEndpoint_symbol ε ha ht, hq]
  rfl

theorem controlledSignedXEndpoint_operator (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (b : Point d → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hb : ContDiff ℝ 1 b)
    (hv : ∀ y, |b y| ≤ 1) (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (J : ComplexSourceFactor ε t d) (q : BoundedSymbol (Point d))
    (hq : ∀ ξ, J.value (physicalMomentum ξ) = q.symbol ξ) :
    (complexSourceBoundedSymbol
      (physicalSignedXEndpointFactor ε ha t b hM hb hv hd J).smooth
      (physicalSignedXEndpoint_sourceSupported ε ha t b J.value)).operator volume =
        (originalSignedProductSymbol ε ha ht 1 0).operator volume *
          (angularBoundedSymbol b hb hv).operator volume * q.operator volume := by
  rw [← boundedSymbolMul_operator, ← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  change physicalSignedXEndpoint ε a t b J.value (physicalMomentum ξ) = _
  rw [physicalSignedXEndpoint_symbol ε ha ht, hq]
  rfl

theorem ordinaryInverseRootSourceFactor_symbol (hd : 2 ≤ d) (ε : ℝ≥0)
    {δ t T l u σ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hε : (ε : ℝ) ≤ 1 / 1000)
    (hεδ : (ε : ℝ) ≤ δ / 1000) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (ξ : Point d) :
    (ordinaryInverseRootSourceFactor hd ε hδ hδt htT hl hl2 hε hεδ r hr j hσ hu huε).value
      (physicalMomentum ξ) =
        (ordinaryUpperInverseRootSymbol ε hδ hδt hl hε hεδ r hr j hσ hu huε).symbol ξ :=
  physicalOrdinaryInverseRoot_symbol ε hδ hδt hl hε hεδ r hr j hσ hu huε ξ

theorem centralInverseRootSourceFactor_symbol (hd : 2 ≤ d) (ε : ℝ≥0)
    {δ t T s u : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hε : (ε : ℝ) ≤ 1)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (hu : |u| ≤ 1 / 2) (ξ : Point d) :
    (centralInverseRootSourceFactor hd ε hδ hδt htT hs hs2 hε r hr hu).value
      (physicalMomentum ξ) =
        (centralUpperInverseRootSymbol ε hδ hδt hs r hr u).symbol ξ :=
  physicalCentralInverseRoot_symbol ε hδ hδt hs r hr u ξ

end HighDimensionalNeumannPolya
