module

public import HighDimensionalNeumannPolya.OriginalCutoffOrdinaryTrace
public import HighDimensionalNeumannPolya.SignedSourceParameterMajorant

/-!
Dimension-independent absorption of the literal source budgets used
in the spatial-cutoff trace. Both continued inverse roots have a fixed
budget, and their scalar resolvents have the same quadratic pole.
-/

@[expose] public noncomputable section

open scoped NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem weightedCutoffSourceBudget_angular_bound (ε : ℝ≥0) {a M C : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (_hC : 0 ≤ C) :
    1 + weightedCutoffSourceBudget ε ha M C ≤
      (1 + weightedCutoffSourceBudget ε ha 0 C) * (1 + M) := by
  have hr := sourcePhysicalRootConstant_nonneg ε ha
  unfold weightedCutoffSourceBudget
  nlinarith only [hM, hr, mul_nonneg hr hM,
    mul_nonneg (sq_nonneg (sourcePhysicalRootConstant ε a ha)) hM]

theorem weightedCutoffSourceBudget_fourth_power (ε : ℝ≥0) {a M C : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (hC : 0 ≤ C) :
    (1 + weightedCutoffSourceBudget ε ha M C) ^ 4 ≤
      (1 + weightedCutoffSourceBudget ε ha 0 C) ^ 4 * (1 + M) ^ 4 := by
  have hb := weightedCutoffSourceBudget_bounds ε ha hM hC
  exact (pow_le_pow_left₀ (by linarith only [hb.1])
    (weightedCutoffSourceBudget_angular_bound ε ha hM hC) 4).trans_eq (by ring)

variable {d : ℕ}

theorem ordinaryInverseRootSourceFactor_bound_eq (hdim : 2 ≤ d) (ε : ℝ≥0)
    {δ t T l u σ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hε : (ε : ℝ) ≤ 1 / 1000)
    (hεδ : (ε : ℝ) ≤ δ / 1000) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val) :
    (ordinaryInverseRootSourceFactor hdim ε hδ hδt htT hl hl2 hε hεδ
      r hr j hσ hu huε).bound =
      signedSourceInverseRootBudget (δ / 2) (sourceOrdinaryDenominatorConstant ε T) := rfl

theorem centralInverseRootSourceFactor_bound_eq (hdim : 2 ≤ d) (ε : ℝ≥0)
    {δ t T s u : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hε : (ε : ℝ) ≤ 1)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (hu : |u| ≤ 1 / 2) :
    (centralInverseRootSourceFactor hdim ε hδ hδt htT hs hs2 hε r hr hu).bound =
      signedSourceInverseRootBudget δ (sourceCentralDenominatorConstant ε T) := rfl

theorem ordinarySignedHPartSourceFactor_parameter_bound (hdim : 2 ≤ d) (ε : ℝ≥0)
    {a δ t T l u σ Λ Λ₀ M : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (htT : t ≤ T) (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ) (hM : 0 ≤ M)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (hu1 : u ≤ 1)
    (huε : u ≤ ε * decayWeight j.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j) :
    (ordinarySignedHPartSourceFactor hdim ε ha hδ hδt htT hl hl2 hε hεδ
      hΛ₀ hΛ hM r hr j hσ hu huε b hb hv hd hang).factor.bound ≤
      signedRelativeParameterConstant ε ha (δ / 2)
        (sourceOrdinaryDenominatorConstant ε T) (3 / 50 * δ) Λ₀ *
          (1 + M) ^ 2 * u⁻¹ ^ 2 :=
  signedScalarRelativeControlConstant_parameter_bound ε ha hM
    (sourceOrdinaryDenominatorConstant_nonneg ε T) (by positivity) hu hu1 hΛ₀

theorem centralSignedHPartSourceFactor_parameter_bound (hdim : 2 ≤ d) (ε : ℝ≥0)
    {a δ t T s u Λ Λ₀ M : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (htT : t ≤ T) (hs : 0 ≤ s) (hs2 : s ≤ 2) (hu : 0 < u) (hu2 : u ≤ 1 / 2)
    (hε : (ε : ℝ) ≤ 1) (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ) (hM : 0 ≤ M)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (hang : ∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5) :
    (centralSignedHPartSourceFactor hdim ε ha hδ hδt htT hs hs2 hu hu2 hε
      hΛ₀ hΛ hM r hr b hb hv hd hang).factor.bound ≤
      signedRelativeParameterConstant ε ha δ
        (sourceCentralDenominatorConstant ε T) 1 Λ₀ * (1 + M) ^ 2 * u⁻¹ ^ 2 := by
  change signedScalarRelativeControlConstant ε a ha M δ
    (sourceCentralDenominatorConstant ε T) u Λ₀ + 1 ≤ _
  simpa only [one_mul] using signedScalarRelativeControlConstant_parameter_bound ε ha hM
    (sourceCentralDenominatorConstant_nonneg ε T) (by norm_num : (0 : ℝ) < 1)
    hu (hu2.trans (by norm_num)) hΛ₀ (η := δ)

end HighDimensionalNeumannPolya
