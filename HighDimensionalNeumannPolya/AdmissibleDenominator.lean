module

public import HighDimensionalNeumannPolya.AngularClassical
public import HighDimensionalNeumannPolya.OriginalRealCoefficientNormalization
public import HighDimensionalNeumannPolya.RadialMaskedDiagonalFamilies

/-! The actual real multiplier on the probability space agrees
with the real boundary of each localized analytic family. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {ε : ℝ≥0} {t l : ℝ} {A : Set (Point d)}
  {R : ℕ → Quadrature A}
open scoped BoundedContinuousFunction ComplexOrder
variable {a x σ : ℝ} {r : Point d} {j : Fin d}
namespace OrdinaryFrozenParameters
variable (p : OrdinaryFrozenParameters d ε)

def denominator (t : ℝ) (ξ : Point d) :=
  frozenDSymbol ε t p.1.val ξ ^ 2 + p.2.val *
    physicalCentralCutoff ((d:ℝ)/2) (physicalMomentum ξ)

theorem lower (ht : 0 < t) (ξ : Point d) : t^2 ≤ p.denominator t ξ :=
  (pow_le_pow_left₀ ht.le (frozenDSymbol_ge ε t p.1.val ξ p.1.property) 2).trans
    (le_add_of_nonneg_right (mul_nonneg p.2.property.1 (FrozenTrial.centralCutoff_nonneg _)))

theorem ordinary (hσ : |σ| = 1) (he : p.coords = (l,realCoordinateShift r j σ x))
    (t : ℝ) (ξ : Point d) :
    ordinaryFrozenDenominatorPolynomial ε t l r ξ j σ (x:ℂ) = (p.denominator t ξ : ℂ) := by
  rw [ordinaryFrozenDenominator_real_shift _ _ _ _ _ _ hσ,denominator,
    show p.1.val = _ from congrArg Prod.snd he,show p.2.val = _ from congrArg Prod.fst he]
  rfl

theorem central (he : p.coords = (x,r)) (t : ℝ) (ξ : Point d) :
    centralFrozenDenominatorPolynomial ε t r ξ (x:ℂ) = (p.denominator t ξ : ℂ) := by
  rw [centralFrozenDenominator_real,denominator,show p.1.val = _ from congrArg Prod.snd he,
    show p.2.val = _ from congrArg Prod.fst he]
  rfl

theorem localized (ht : 0 < t) (ha : 0 < a) (b : BoundedSymbol (Point d))
    (F : originalAnalyticFrequencySet (d:=d) ε t →ᵇ ℂ)
    (he : ∀ ξ, F ξ = (p.denominator t ξ : ℂ)) :
    localizedCompactMultiplier volume (originalAnalyticFrequencySet ε t)
        (measurableSet_originalAnalyticFrequencySet ε t) (radialMaskedSymbol ε a t b)
        (uniformInversePrincipalRoot F) =
      (radialMaskedSymbol ε a t b).operator volume * (p.inverse ht).operator volume := by
  apply localizedCompactMultiplier_eq _ _ _ _ _ _
    (originalAnalyticFrequencySet_zero _ _ _ (radialMaskedSymbol_source ε ha b))
  have hlo (ξ) : t^2 ≤ (F ξ).re := by rw [he,Complex.ofReal_re]; exact p.lower ht ξ
  intro ξ
  have hn : (0:ℂ) ≤ (p.denominator t ξ : ℂ) :=
    RCLike.nonneg_iff.mpr ⟨(sq_nonneg t).trans (p.lower ht ξ), Complex.ofReal_im (p.denominator t ξ)⟩
  rw [(uniformPrincipalRoot_inverse F ht hlo).2 ξ,he,Complex.sqrt_of_nonneg hn,
    Complex.ofReal_re,← Complex.ofReal_inv]
  rfl

theorem classical (D : AngularCountRow d) (a t : ℝ) (ξ : Point d) :
    D.value p a t ξ = D.b (physicalMomentum ξ)^2 *
      physicalSignedScalarNumerator ε a t (physicalMomentum ξ) / p.denominator t ξ := by
  rw [AngularCountRow.value,fixedClassicalValue,frozenInverseSymbol,physicalCentralCutoff,inv_pow,
    Real.sq_sqrt (add_nonneg (sq_nonneg _)
      (mul_nonneg p.2.property.1 (FrozenTrial.centralCutoff_nonneg _))),
    physicalSignedScalarNumerator_literal,div_eq_mul_inv _ (p.denominator t ξ),← mul_assoc]
  rfl

end OrdinaryFrozenParameters
end HighDimensionalNeumannPolya
