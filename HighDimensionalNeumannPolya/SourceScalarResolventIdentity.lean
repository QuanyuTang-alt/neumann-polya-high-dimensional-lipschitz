module

public import HighDimensionalNeumannPolya.ControlledSignedSourceModels
public import HighDimensionalNeumannPolya.SignedRelativeSourceFactors
public import HighDimensionalNeumannPolya.BoundedSymbolScaling
public import HighDimensionalNeumannPolya.ResolventCompressionAlgebra

/-!
The actual scalar H is the two-sided operator inverse of 1-nu/Lambda.
The identities use the literal continued source models.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem boundedSymbol_relativeResolvent_eq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (Λ : ℝ) (ν v : BoundedSymbol α)
    (hv : ∀ ξ, 1 + v.symbol ξ = (1 - (Λ : ℂ)⁻¹ * ν.symbol ξ)⁻¹)
    (hn : ∀ ξ, 1 - (Λ : ℂ)⁻¹ * ν.symbol ξ ≠ 0) :
    IsUnit (1 - (Λ⁻¹ : ℂ) • ν.operator μ) ∧
      relativeResolvent ((Λ⁻¹ : ℂ) • ν.operator μ) = 1 + v.operator μ := by
  let S := boundedSymbolSub boundedSymbolOne (boundedSymbolRealScale Λ⁻¹ ν)
  let H := boundedSymbolAdd boundedSymbolOne v
  have hS : S.operator μ = 1 - (Λ⁻¹ : ℂ) • ν.operator μ := by
    rw [boundedSymbolSub_operator, boundedSymbolOne_operator, boundedSymbolRealScale_operator,
      Complex.ofReal_inv]
  have hH : H.operator μ = 1 + v.operator μ := by
    rw [boundedSymbolAdd_operator, boundedSymbolOne_operator]
  have hSH : S.operator μ * H.operator μ = 1 := by
    rw [← boundedSymbolMul_operator, ← boundedSymbolOne_operator]
    apply BoundedSymbol.operator_eq_of_symbol_eq
    intro ξ
    change (1 - ((Λ⁻¹ : ℝ) : ℂ) * ν.symbol ξ) * (1 + v.symbol ξ) = 1
    rw [hv, Complex.ofReal_inv]
    exact mul_inv_cancel₀ (hn ξ)
  have hHS : H.operator μ * S.operator μ = 1 := by
    rw [boundedSymbol_operator_mul_comm μ H S, hSH]
  have hu : IsUnit (S.operator μ) := isUnit_iff_exists.mpr ⟨H.operator μ, hSH, hHS⟩
  have he : Ring.inverse (S.operator μ) = H.operator μ := by
    calc
      _ = Ring.inverse (S.operator μ) * (S.operator μ * H.operator μ) := by rw [hSH, mul_one]
      _ = H.operator μ := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
  rw [hS] at hu he
  exact ⟨hu, he.trans hH⟩

variable {d : ℕ}

theorem ordinarySignedHPartSourceFactor_relativeResolvent (hdim : 2 ≤ d) (ε : ℝ≥0)
    {a δ t T l u σ Λ Λ₀ M : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (htT : t ≤ T) (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ) (hM : 0 ≤ M)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j) :
    let J := ordinaryInverseRootSourceFactor hdim ε hδ hδt htT hl hl2 hε hεδ
      r hr j hσ hu huε
    let ν := controlledSignedNu ε ha t b hM hb hv hd J
    let v := ordinarySignedHPartSourceFactor hdim ε ha hδ hδt htT hl hl2 hε hεδ
      hΛ₀ hΛ hM r hr j hσ hu huε b hb hv hd hang
    IsUnit (1 - (Λ⁻¹ : ℂ) • ν.symbol.operator volume) ∧
      relativeResolvent ((Λ⁻¹ : ℂ) • ν.symbol.operator volume) =
        1 + v.symbol.operator volume := by
  apply boundedSymbol_relativeResolvent_eq
  · intro ξ
    change 1 + (physicalOrdinarySignedH b ε a t l u σ Λ r j (physicalMomentum ξ) - 1) =
      scalarRelativeMultiplier Λ
        (physicalSignedNu b (physicalOrdinaryInverseRoot ε t l u σ r j) ε a t)
        (physicalMomentum ξ)
    rw [physicalOrdinarySignedH]
    ring
  · intro ξ
    exact signedScalarRelative_denominator_ne_zero ε a t Λ
      (by positivity : 0 < 3 / 50 * δ * u)
      (fun y hy => physicalOrdinaryDenominator_im_lower ε hδ hδt hl hε hεδ
        r hr j hσ hu huε y (hang y hy)) (physicalMomentum ξ)

theorem centralSignedHPartSourceFactor_relativeResolvent (hdim : 2 ≤ d) (ε : ℝ≥0)
    {a δ t T s u Λ Λ₀ M : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (htT : t ≤ T) (hs : 0 ≤ s) (hs2 : s ≤ 2) (hu : 0 < u) (hu2 : u ≤ 1 / 2)
    (hε : (ε : ℝ) ≤ 1) (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ) (hM : 0 ≤ M)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (hang : ∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5) :
    let huabs : |u| ≤ 1 / 2 := by rwa [abs_of_pos hu]
    let J := centralInverseRootSourceFactor hdim ε hδ hδt htT hs hs2 hε r hr huabs
    let ν := controlledSignedNu ε ha t b hM hb hv hd J
    let v := centralSignedHPartSourceFactor hdim ε ha hδ hδt htT hs hs2 hu hu2 hε
      hΛ₀ hΛ hM r hr b hb hv hd hang
    IsUnit (1 - (Λ⁻¹ : ℂ) • ν.symbol.operator volume) ∧
      relativeResolvent ((Λ⁻¹ : ℂ) • ν.symbol.operator volume) =
        1 + v.symbol.operator volume := by
  apply boundedSymbol_relativeResolvent_eq
  · intro ξ
    change 1 + (physicalCentralSignedH b ε a t s u Λ r (physicalMomentum ξ) - 1) =
      scalarRelativeMultiplier Λ
        (physicalSignedNu b (physicalCentralInverseRoot ε t r ((s : ℂ) + Complex.I * u)) ε a t)
        (physicalMomentum ξ)
    rw [physicalCentralSignedH]
    ring
  · intro ξ
    apply signedScalarRelative_denominator_ne_zero ε a t Λ hu _ (physicalMomentum ξ)
    intro y hy
    rw [physicalCentralDenominator_im_on_band ε (by omega) t s u r y (hang y hy)]

end HighDimensionalNeumannPolya
