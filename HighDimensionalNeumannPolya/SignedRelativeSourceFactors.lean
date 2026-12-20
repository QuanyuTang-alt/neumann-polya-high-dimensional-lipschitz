module

public import HighDimensionalNeumannPolya.SourceScalarFactors
public import HighDimensionalNeumannPolya.OriginalSignedEndpointModels

/-!
Actual supported H-1 source factors in the ordinary and central
continuations. Their angular support follows from the literal scalar
reference vanishing outside the angular cutoff.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def ordinarySignedHPartSourceFactor (hdim : 2 ≤ d) (ε : ℝ≥0)
    {a δ t T l u σ Λ Λ₀ M : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (htT : t ≤ T) (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ) (hM : 0 ≤ M)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j) :
    SupportedComplexSourceFactor ε t d where
  factor := {
    value := fun y => physicalOrdinarySignedH b ε a t l u σ Λ r j y - 1
    degree := 12
    bound := signedScalarRelativeControlConstant ε a ha M (δ / 2)
      (sourceOrdinaryDenominatorConstant ε T) (3 / 50 * δ * u) Λ₀ + 1
    bound_nonneg := add_nonneg
      (signedScalarRelativeControlConstant_nonneg ha hM (by positivity)
        (sourceOrdinaryDenominatorConstant_nonneg ε T) (by positivity) hΛ₀) zero_le_one
    smooth := (ordinarySignedH_contDiff ε ha hδ hδt hl hε hεδ r hr
      j hσ hu huε b hb hang).sub contDiff_const
    control := (ordinarySignedH_control hdim ε ha hδ hδt htT hl hl2 hε hεδ
      hΛ₀ hΛ hM r hr j hσ hu huε b hb hv hd hang).2 }
  source := scalarRelativeMultiplier_sub_one_supported (physicalSignedNu_supported ε ha t)

def centralSignedHPartSourceFactor (hdim : 2 ≤ d) (ε : ℝ≥0)
    {a δ t T s u Λ Λ₀ M : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (htT : t ≤ T) (hs : 0 ≤ s) (hs2 : s ≤ 2) (hu : 0 < u) (hu2 : u ≤ 1 / 2)
    (hε : (ε : ℝ) ≤ 1) (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ) (hM : 0 ≤ M)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (hang : ∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5) :
    SupportedComplexSourceFactor ε t d where
  factor := {
    value := fun y => physicalCentralSignedH b ε a t s u Λ r y - 1
    degree := 12
    bound := signedScalarRelativeControlConstant ε a ha M δ
      (sourceCentralDenominatorConstant ε T) u Λ₀ + 1
    bound_nonneg := add_nonneg
      (signedScalarRelativeControlConstant_nonneg ha hM hδ
        (sourceCentralDenominatorConstant_nonneg ε T) hu hΛ₀) zero_le_one
    smooth := (centralSignedH_contDiff ε (by omega) ha hδ hδt hs hu r hr b hb hang).sub contDiff_const
    control := (centralSignedH_control hdim ε ha hδ hδt htT hs hs2 hu hu2 hε
      hΛ₀ hΛ hM r hr b hb hv hd hang).2 }
  source := scalarRelativeMultiplier_sub_one_supported (physicalSignedNu_supported ε ha t)

theorem ordinarySignedHPartSourceFactor_band (hdim : 2 ≤ d) (ε : ℝ≥0)
    {a δ t T l u σ Λ Λ₀ M : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (htT : t ≤ T) (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ) (hM : 0 ≤ M)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j)
    {s : Finset (Fin d)} (hbs : PhysicalBandSupported s b) :
    ComplexPhysicalBandSupported s (ordinarySignedHPartSourceFactor hdim ε ha hδ hδt htT
      hl hl2 hε hεδ hΛ₀ hΛ hM r hr j hσ hu huε b hb hv hd hang).factor.value :=
  scalarRelativeMultiplier_sub_one_bandSupported (physicalSignedNu_bandSupported ε a t hbs)

theorem centralSignedHPartSourceFactor_band (hdim : 2 ≤ d) (ε : ℝ≥0)
    {a δ t T s u Λ Λ₀ M : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (htT : t ≤ T) (hs : 0 ≤ s) (hs2 : s ≤ 2) (hu : 0 < u) (hu2 : u ≤ 1 / 2)
    (hε : (ε : ℝ) ≤ 1) (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ) (hM : 0 ≤ M)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (hang : ∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5)
    {w : Finset (Fin d)} (hbw : PhysicalBandSupported w b) :
    ComplexPhysicalBandSupported w (centralSignedHPartSourceFactor hdim ε ha hδ hδt htT
      hs hs2 hu hu2 hε hΛ₀ hΛ hM r hr b hb hv hd hang).factor.value :=
  scalarRelativeMultiplier_sub_one_bandSupported (physicalSignedNu_bandSupported ε a t hbw)

end HighDimensionalNeumannPolya
