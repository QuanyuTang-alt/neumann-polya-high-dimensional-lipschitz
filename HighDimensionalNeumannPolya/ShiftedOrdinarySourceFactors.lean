module

public import HighDimensionalNeumannPolya.ShiftedOrdinarySourceControl
public import HighDimensionalNeumannPolya.SourceScalarResolventIdentity
public import HighDimensionalNeumannPolya.OrdinaryShiftedLogHolomorphy

/-!
The actual shifted ordinary inverse root and supported scalar H-1.
Every denominator and source bound is proved with the original frozen
translation unchanged, throughout the admissible shifted upper strip.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

set_option maxHeartbeats 800000

def ordinaryShiftedInverseRootSourceFactor (hd : 2 ≤ d) (ε : ℝ≥0)
    {δ t T l s u σ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl₂ : l ≤ 2) (hε : (ε : ℝ) ≤ 1 / 1000)
    (hεδ : (ε : ℝ) ≤ δ / 1000) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val) :
    ComplexSourceFactor ε t d where
  value := physicalOrdinaryShiftedInverseRoot ε t l s u σ r j
  degree := 2
  bound := (δ / 2)⁻¹ + ((δ / 2)⁻¹) ^ 3 * sourceOrdinaryShiftedDenominatorConstant ε T
  bound_nonneg := by
    have hC := sourceOrdinaryShiftedDenominatorConstant_nonneg ε T
    positivity
  smooth := contDiff_physicalOrdinaryShiftedInverseRoot ε hδ hδt hl hε hεδ
    r hr j hσ hs hu.le huε
  control := complexSourcePolynomialControl_ordinaryShiftedInverseRoot hd ε hδ hδt htT
    hl hl₂ hε hεδ r hr j hσ hs hu.le huε

theorem ordinaryShiftedInverseRootSourceFactor_symbol (hd : 2 ≤ d) (ε : ℝ≥0)
    {δ t T l s u σ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl₂ : l ≤ 2) (hε : (ε : ℝ) ≤ 1 / 1000)
    (hεδ : (ε : ℝ) ≤ δ / 1000) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val) (ξ : Point d) :
    (ordinaryShiftedInverseRootSourceFactor hd ε hδ hδt htT hl hl₂ hε hεδ
      r hr j hσ hs hu huε).value (physicalMomentum ξ) =
        (ordinaryShiftedUpperInverseRootSymbol ε hδ hδt hl hε hεδ
          r hr j hσ hs hu.le huε).symbol ξ := by
  change (Complex.sqrt (physicalOrdinaryShiftedDenominator ε t l s u σ r j
    (physicalMomentum ξ)))⁻¹ = _
  rw [physicalOrdinaryShiftedDenominator_literal]
  rfl

theorem physicalOrdinaryShiftedDenominator_im_lower (ε : ℝ≥0)
    {δ t l s u σ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (y : Point d) (hy : 1 / 25 ≤ σ * y j) :
    3 / 50 * δ * u ≤ (physicalOrdinaryShiftedDenominator ε t l s u σ r j y).im := by
  have h := (ordinaryFrozenDenominator_shifted_upper_bounds ε hδ hδt hl hε hεδ
    r (momentumToFrequency y) hr j hσ hs hu.le huε).2
      (by rwa [physicalMomentum_momentumToFrequency])
  rwa [← physicalOrdinaryShiftedDenominator_literal, physicalMomentum_momentumToFrequency] at h

def physicalOrdinaryShiftedSignedH (b : Point d → ℝ) (ε : ℝ≥0)
    (a t l s u σ Λ : ℝ) (r : Point d) (j : Fin d) : Point d → ℂ :=
  scalarRelativeMultiplier Λ
    (physicalSignedNu b (physicalOrdinaryShiftedInverseRoot ε t l s u σ r j) ε a t)

theorem ordinaryShiftedSignedH_contDiff (ε : ℝ≥0)
    {a δ t l s u σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b)
    (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j) :
    ContDiff ℝ 1 (physicalOrdinaryShiftedSignedH b ε a t l s u σ Λ r j) := by
  have hν := contDiff_physicalSignedNu ε ha t hb
    (contDiff_physicalOrdinaryShiftedInverseRoot ε hδ hδt hl hε hεδ r hr j hσ hs hu.le huε)
  exact contDiff_scalarRelativeMultiplier hν
    (signedScalarRelative_denominator_ne_zero ε a t Λ
      (by positivity : 0 < 3 / 50 * δ * u)
      (fun y hy => physicalOrdinaryShiftedDenominator_im_lower ε hδ hδt hl hε hεδ
        r hr j hσ hs hu huε y (hang y hy)))

theorem ordinaryShiftedSignedHPart_control (hdim : 2 ≤ d) (ε : ℝ≥0)
    {a δ t T l s u σ Λ Λ₀ M : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (htT : t ≤ T) (hl : 0 ≤ l) (hl₂ : l ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ) (hM : 0 ≤ M)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j) :
    ComplexSourcePolynomialControl ε t 12
      (signedScalarRelativeControlConstant ε a ha M (δ / 2)
        (sourceOrdinaryShiftedDenominatorConstant ε T) (3 / 50 * δ * u) Λ₀ + 1)
      (fun y => physicalOrdinaryShiftedSignedH b ε a t l s u σ Λ r j y - 1) := by
  exact complexSourcePolynomialControl_signedScalarRelativePart ha hM
    (by positivity : 0 < δ / 2) (sourceOrdinaryShiftedDenominatorConstant_nonneg ε T)
    (by positivity : 0 < 3 / 50 * δ * u) hΛ₀ hΛ hb
    ((contDiff_physicalOrdinaryShiftedDenominator ε t l s u σ r j).differentiable
      (by norm_num)) hv hd
    (physicalOrdinaryShiftedDenominator_re_lower ε hδ hδt hl hε hεδ r hr j hσ hs hu.le huε)
    (fun y hy => physicalOrdinaryShiftedDenominator_im_lower ε hδ hδt hl hε hεδ
      r hr j hσ hs hu huε y (hang y hy))
    (complexSourcePolynomialControl_ordinaryShiftedDenominator hdim ε (hδ.le.trans hδt)
      htT (hε.trans (by norm_num)) hl hl₂ hu.le r hr j hσ hs huε)

def ordinaryShiftedSignedHPartSourceFactor (hdim : 2 ≤ d) (ε : ℝ≥0)
    {a δ t T l s u σ Λ Λ₀ M : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (htT : t ≤ T) (hl : 0 ≤ l) (hl₂ : l ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ) (hM : 0 ≤ M)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j) :
    SupportedComplexSourceFactor ε t d where
  factor := {
    value := fun y => physicalOrdinaryShiftedSignedH b ε a t l s u σ Λ r j y - 1
    degree := 12
    bound := signedScalarRelativeControlConstant ε a ha M (δ / 2)
      (sourceOrdinaryShiftedDenominatorConstant ε T) (3 / 50 * δ * u) Λ₀ + 1
    bound_nonneg := add_nonneg
      (signedScalarRelativeControlConstant_nonneg ha hM (by positivity)
        (sourceOrdinaryShiftedDenominatorConstant_nonneg ε T) (by positivity) hΛ₀) zero_le_one
    smooth := (ordinaryShiftedSignedH_contDiff ε ha hδ hδt hl hε hεδ r hr
      j hσ hs hu huε b hb hang).sub contDiff_const
    control := ordinaryShiftedSignedHPart_control hdim ε ha hδ hδt htT hl hl₂ hε hεδ
      hΛ₀ hΛ hM r hr j hσ hs hu huε b hb hv hd hang }
  source := scalarRelativeMultiplier_sub_one_supported (physicalSignedNu_supported ε ha t)

theorem ordinaryShiftedSignedHPartSourceFactor_band (hdim : 2 ≤ d) (ε : ℝ≥0)
    {a δ t T l s u σ Λ Λ₀ M : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (htT : t ≤ T) (hl : 0 ≤ l) (hl₂ : l ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ) (hM : 0 ≤ M)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j)
    {w : Finset (Fin d)} (hbw : PhysicalBandSupported w b) :
    ComplexPhysicalBandSupported w (ordinaryShiftedSignedHPartSourceFactor hdim ε ha hδ hδt
      htT hl hl₂ hε hεδ hΛ₀ hΛ hM r hr j hσ hs hu huε b hb hv hd hang).factor.value :=
  scalarRelativeMultiplier_sub_one_bandSupported (physicalSignedNu_bandSupported ε a t hbw)

theorem ordinaryShiftedSignedHPartSourceFactor_relativeResolvent (hdim : 2 ≤ d) (ε : ℝ≥0)
    {a δ t T l s u σ Λ Λ₀ M : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (htT : t ≤ T) (hl : 0 ≤ l) (hl₂ : l ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ) (hM : 0 ≤ M)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j) :
    let J := ordinaryShiftedInverseRootSourceFactor hdim ε hδ hδt htT hl hl₂ hε hεδ
      r hr j hσ hs hu huε
    let ν := controlledSignedNu ε ha t b hM hb hv hd J
    let v := ordinaryShiftedSignedHPartSourceFactor hdim ε ha hδ hδt htT hl hl₂ hε hεδ
      hΛ₀ hΛ hM r hr j hσ hs hu huε b hb hv hd hang
    IsUnit (1 - (Λ⁻¹ : ℂ) • ν.symbol.operator volume) ∧
      relativeResolvent ((Λ⁻¹ : ℂ) • ν.symbol.operator volume) =
        1 + v.symbol.operator volume := by
  apply boundedSymbol_relativeResolvent_eq
  · intro ξ
    change 1 + (physicalOrdinaryShiftedSignedH b ε a t l s u σ Λ r j
      (physicalMomentum ξ) - 1) =
        scalarRelativeMultiplier Λ
          (physicalSignedNu b (physicalOrdinaryShiftedInverseRoot ε t l s u σ r j) ε a t)
          (physicalMomentum ξ)
    rw [physicalOrdinaryShiftedSignedH]
    ring
  · intro ξ
    exact signedScalarRelative_denominator_ne_zero ε a t Λ
      (by positivity : 0 < 3 / 50 * δ * u)
      (fun y hy => physicalOrdinaryShiftedDenominator_im_lower ε hδ hδt hl hε hεδ
        r hr j hσ hs hu huε y (hang y hy)) (physicalMomentum ξ)

end HighDimensionalNeumannPolya
