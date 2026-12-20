module

public import HighDimensionalNeumannPolya.SourceThreeWeightPolynomialBounds
public import HighDimensionalNeumannPolya.OrdinaryCentralScalarH

/-!
The actual signed scalar weight has an explicit quadratic pole and
quadratic dependence on the angular derivative budget. These bounds
can be inserted after the dimension threshold in the finite products.
-/

@[expose] public noncomputable section

open scoped NNReal

namespace HighDimensionalNeumannPolya

theorem sourceSignedNuConstant_angular (ε : ℝ≥0) {a : ℝ} (ha : 0 < a)
    (M C : ℝ) :
    sourceSignedNuConstant ε a ha M C =
      (1 + M) ^ 2 * sourceSignedNuConstant ε a ha 0 C := by
  unfold sourceSignedNuConstant
  ring

def signedRelativeParameterConstant (ε : ℝ≥0) {a : ℝ} (ha : 0 < a)
    (η C k Λ₀ : ℝ) : ℝ :=
  2 * (1 + C / k) + (1 + C / k) ^ 2 * Λ₀⁻¹ *
    sourceSignedNuConstant ε a ha 0 (signedInverseRootControlConstant η C)

theorem signedRelativeParameterConstant_nonneg (ε : ℝ≥0) {a : ℝ}
    (ha : 0 < a) {η C k Λ₀ : ℝ} (hC : 0 ≤ C) (hk : 0 < k) (hΛ₀ : 0 < Λ₀) :
    0 ≤ signedRelativeParameterConstant ε ha η C k Λ₀ := by
  unfold signedRelativeParameterConstant sourceSignedNuConstant
  have hn := sourceSignedNumeratorConstant_nonneg ε ha
  positivity

theorem signedScalarRelativeControlConstant_parameter_bound (ε : ℝ≥0) {a : ℝ}
    (ha : 0 < a) {M η C k u Λ₀ : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hk : 0 < k) (hu : 0 < u) (hu1 : u ≤ 1) (hΛ₀ : 0 < Λ₀) :
    signedScalarRelativeControlConstant ε a ha M η C (k * u) Λ₀ + 1 ≤
      signedRelativeParameterConstant ε ha η C k Λ₀ * (1 + M) ^ 2 * u⁻¹ ^ 2 := by
  let A := 1 + C / (k * u)
  let A₀ := 1 + C / k
  let b := (1 + M) ^ 2
  let y := u⁻¹
  let R := Λ₀⁻¹ * sourceSignedNuConstant ε a ha 0 (signedInverseRootControlConstant η C)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hA₀ : 1 ≤ A₀ := le_add_of_nonneg_right (div_nonneg hC hk.le)
  have hb : 1 ≤ b := by dsimp only [b]; nlinarith only [hM, sq_nonneg M]
  have hy : 1 ≤ y := by
    dsimp only [y]
    simpa only [one_div, inv_one] using one_div_le_one_div_of_le hu hu1
  have hy2 : y ≤ y ^ 2 := by nlinarith only [hy]
  have hy20 : 0 ≤ y ^ 2 := sq_nonneg y
  have hR : 0 ≤ R := by
    dsimp only [R, sourceSignedNuConstant]
    have hn := sourceSignedNumeratorConstant_nonneg ε ha
    positivity
  have hAA : A ≤ A₀ * y := by
    have he : C / (k * u) = C / k * y := by
      dsimp only [y]
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
      ring
    dsimp only [A, A₀]
    rw [he]
    nlinarith only [hy]
  have hAsq := pow_le_pow_left₀ hA hAA 2
  have hlarge : A₀ * y ≤ A₀ * b * y ^ 2 := by
    have h₁ := mul_le_mul_of_nonneg_left hy2 (zero_le_one.trans hA₀)
    have h₂ := mul_le_mul_of_nonneg_right hb (mul_nonneg (zero_le_one.trans hA₀) hy20)
    nlinarith only [h₁, h₂]
  have hone : 1 ≤ A₀ * b * y ^ 2 := by
    have h₁ : 1 ≤ A₀ * y := by
      simpa only [one_mul] using mul_le_mul hA₀ hy zero_le_one (zero_le_one.trans hA₀)
    exact h₁.trans hlarge
  have hlinear : A + 1 ≤ 2 * A₀ * b * y ^ 2 := by
    nlinarith only [hAA.trans hlarge, hone]
  have hquad : A ^ 2 * b * R ≤ A₀ ^ 2 * b * y ^ 2 * R := by
    calc
      A ^ 2 * b * R = A ^ 2 * (b * R) := by ring
      _ ≤ (A₀ * y) ^ 2 * (b * R) :=
        mul_le_mul_of_nonneg_right hAsq (mul_nonneg (zero_le_one.trans hb) hR)
      _ = _ := by ring
  unfold signedScalarRelativeControlConstant signedRelativeParameterConstant
  rw [sourceSignedNuConstant_angular ε ha M]
  change A + A ^ 2 * Λ₀⁻¹ *
    (b * sourceSignedNuConstant ε a ha 0 (signedInverseRootControlConstant η C)) + 1 ≤
      (2 * A₀ + A₀ ^ 2 * Λ₀⁻¹ *
        sourceSignedNuConstant ε a ha 0 (signedInverseRootControlConstant η C)) * b * y ^ 2
  dsimp only [R] at hquad
  nlinarith only [hlinear, hquad]

end HighDimensionalNeumannPolya
