module

public import HighDimensionalNeumannPolya.AngularProductControl
public import HighDimensionalNeumannPolya.ControlledSignedSourceModels
public import HighDimensionalNeumannPolya.FiniteDiagonalConjugation

/-!
The source model with angular weight `b * g` is precisely the diagonal
conjugate of the original model with weight `b`. Summing the squared
real entries fixes its classical reference.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {ι : Type*}

theorem angularProductNumerator_operator
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) {a t M M' : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hM : 0 ≤ M) (hM' : 0 ≤ M')
    (b g : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hg : ContDiff ℝ 1 g)
    (hvb : ∀ y, |b y| ≤ 1) (hvg : ∀ y, |g y| ≤ 1)
    (hdb : ∀ y, ‖fderiv ℝ b y‖ ≤ M) (hdg : ∀ y, ‖fderiv ℝ g y‖ ≤ M')
    (J : ComplexSourceFactor ε t d) (q : BoundedSymbol (Point d))
    (hq : ∀ ξ, J.value (physicalMomentum ξ) = q.symbol ξ) :
    let V := (angularBoundedSymbol g hg hvg).operator volume
    let W := (angularBoundedSymbol b hb hvb).operator volume * q.operator volume
    sourceThreeWeightNumerator Ω hτ
      (controlledSignedEndpoint ε ha t (fun y => b y * g y) (add_nonneg hM hM')
        (hb.mul hg) (angularProduct_abs_le_one hvb hvg)
          (angularProduct_fderiv_le hb hg hdb hdg hvb hvg) J)
      (controlledSignedXEndpoint ε ha t (fun y => b y * g y) (add_nonneg hM hM')
        (hb.mul hg) (angularProduct_abs_le_one hvb hvg)
          (angularProduct_fderiv_le hb hg hdb hdg hvb hvg) J)
      (controlledSignedH ε ha t) =
        V * (W * originalSignedNumerator Ω ε ha ht * W) * V := by
  rw [controlledSignedNumerator_operator Ω hfinite hτ ε ha ht _ _ _ _ _ J q hq,
    angularBoundedSymbol_product_operator hb hg hvb hvg]
  dsimp only
  have hBV := boundedSymbol_operator_mul_comm volume (angularBoundedSymbol b hb hvb)
    (angularBoundedSymbol g hg hvg)
  have hqB := boundedSymbol_operator_mul_comm volume q (angularBoundedSymbol b hb hvb)
  have hqV := boundedSymbol_operator_mul_comm volume q (angularBoundedSymbol g hg hvg)
  have hleft : q.operator volume *
      ((angularBoundedSymbol b hb hvb).operator volume *
        (angularBoundedSymbol g hg hvg).operator volume) =
      (angularBoundedSymbol g hg hvg).operator volume *
        ((angularBoundedSymbol b hb hvb).operator volume * q.operator volume) := by
    rw [← mul_assoc, hqB, mul_assoc, hqV, ← mul_assoc, hBV, mul_assoc]
  have hright :
      ((angularBoundedSymbol b hb hvb).operator volume *
        (angularBoundedSymbol g hg hvg).operator volume) * q.operator volume =
      ((angularBoundedSymbol b hb hvb).operator volume * q.operator volume) *
        (angularBoundedSymbol g hg hvg).operator volume := by
    rw [mul_assoc, ← hqV, ← mul_assoc]
  rw [hleft, mul_assoc _ _ (q.operator volume), hright]
  simp only [mul_assoc]

theorem angularProductNu_operator
    (ε : ℝ≥0) {a t M M' : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hM' : 0 ≤ M')
    (b g : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hg : ContDiff ℝ 1 g)
    (hvb : ∀ y, |b y| ≤ 1) (hvg : ∀ y, |g y| ≤ 1)
    (hdb : ∀ y, ‖fderiv ℝ b y‖ ≤ M) (hdg : ∀ y, ‖fderiv ℝ g y‖ ≤ M')
    (J : ComplexSourceFactor ε t d) :
    let V := (angularBoundedSymbol g hg hvg).operator volume
    (controlledSignedNu ε ha t (fun y => b y * g y) (add_nonneg hM hM')
      (hb.mul hg) (angularProduct_abs_le_one hvb hvg)
        (angularProduct_fderiv_le hb hg hdb hdg hvb hvg) J).symbol.operator volume =
      V * (controlledSignedNu ε ha t b hM hb hvb hdb J).symbol.operator volume * V := by
  dsimp only
  simp_rw [← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  change physicalSignedNu (fun y => b y * g y) J.value ε a t (physicalMomentum ξ) =
    (g (physicalMomentum ξ) : ℂ) * physicalSignedNu b J.value ε a t (physicalMomentum ξ) *
      (g (physicalMomentum ξ) : ℂ)
  simp only [physicalSignedNu, Complex.ofReal_mul]
  ring

theorem angularProductNumerator_sum_operator
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) {a t M M' : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hM : 0 ≤ M) (hM' : 0 ≤ M')
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hvb : ∀ y, |b y| ≤ 1)
    (hdb : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (s : Finset ι) (g : ι → Point d → ℝ)
    (hg : ∀ n, ContDiff ℝ 1 (g n)) (hvg : ∀ n y, |g n y| ≤ 1)
    (hdg : ∀ n y, ‖fderiv ℝ (g n) y‖ ≤ M')
    (J : ComplexSourceFactor ε t d) (q : BoundedSymbol (Point d))
    (hq : ∀ ξ, J.value (physicalMomentum ξ) = q.symbol ξ) :
    let V := fun n => (angularBoundedSymbol (g n) (hg n) (hvg n)).operator volume
    let W := (angularBoundedSymbol b hb hvb).operator volume * q.operator volume
    (∑ n ∈ s, sourceThreeWeightNumerator Ω hτ
      (controlledSignedEndpoint ε ha t (fun y => b y * g n y) (add_nonneg hM hM')
        (hb.mul (hg n)) (angularProduct_abs_le_one hvb (hvg n))
          (angularProduct_fderiv_le hb (hg n) hdb (hdg n) hvb (hvg n)) J)
      (controlledSignedXEndpoint ε ha t (fun y => b y * g n y) (add_nonneg hM hM')
        (hb.mul (hg n)) (angularProduct_abs_le_one hvb (hvg n))
          (angularProduct_fderiv_le hb (hg n) hdb (hdg n) hvb (hvg n)) J)
      (controlledSignedH ε ha t)) =
        W * finiteDiagonalConjugation s V (originalSignedNumerator Ω ε ha ht) * W := by
  dsimp only
  rw [finiteDiagonalConjugation_sandwich s _ _ _ (fun n _ => by
    rw [← boundedSymbolMul_operator]
    exact boundedSymbol_operator_mul_comm volume _ _)]
  apply Finset.sum_congr rfl
  intro n _
  exact angularProductNumerator_operator Ω hfinite hτ ε ha ht hM hM' b (g n) hb (hg n)
    hvb (hvg n) hdb (hdg n) J q hq

theorem angularProductNu_sum_operator
    (ε : ℝ≥0) {a t M M' : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hM' : 0 ≤ M')
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hvb : ∀ y, |b y| ≤ 1)
    (hdb : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (s : Finset ι) (g : ι → Point d → ℝ)
    (hg : ∀ n, ContDiff ℝ 1 (g n)) (hvg : ∀ n y, |g n y| ≤ 1)
    (hdg : ∀ n y, ‖fderiv ℝ (g n) y‖ ≤ M')
    (hs : ∀ y, ∑ n ∈ s, g n y * g n y = 1)
    (J : ComplexSourceFactor ε t d) :
    (∑ n ∈ s, (controlledSignedNu ε ha t (fun y => b y * g n y)
      (add_nonneg hM hM') (hb.mul (hg n)) (angularProduct_abs_le_one hvb (hvg n))
        (angularProduct_fderiv_le hb (hg n) hdb (hdg n) hvb (hvg n)) J).symbol.operator volume) =
      (controlledSignedNu ε ha t b hM hb hvb hdb J).symbol.operator volume := by
  have he (n : ι) :
      (controlledSignedNu ε ha t (fun y => b y * g n y) (add_nonneg hM hM')
        (hb.mul (hg n)) (angularProduct_abs_le_one hvb (hvg n))
          (angularProduct_fderiv_le hb (hg n) hdb (hdg n) hvb (hvg n)) J).symbol.operator volume =
      (angularBoundedSymbol (g n) (hg n) (hvg n)).operator volume *
        (controlledSignedNu ε ha t b hM hb hvb hdb J).symbol.operator volume *
          (angularBoundedSymbol (g n) (hg n) (hvg n)).operator volume :=
    angularProductNu_operator ε ha hM hM' b (g n) hb (hg n) hvb (hvg n) hdb (hdg n) J
  simp_rw [he]
  apply finiteDiagonalConjugation_scalar s
    (fun n => (angularBoundedSymbol (g n) (hg n) (hvg n)).operator volume) _
  · intro n _
    exact boundedSymbol_operator_mul_comm volume _ _
  · simp_rw [← boundedSymbolMul_operator]
    rw [← boundedSymbolFinsetSum_operator, ← boundedSymbolOne_operator volume]
    apply BoundedSymbol.operator_eq_of_symbol_eq
    intro ξ
    change (∑ n ∈ s, (g n (physicalMomentum ξ) : ℂ) * (g n (physicalMomentum ξ) : ℂ)) = 1
    simpa only [← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_one] using
      congrArg Complex.ofReal (hs (physicalMomentum ξ))

end HighDimensionalNeumannPolya
