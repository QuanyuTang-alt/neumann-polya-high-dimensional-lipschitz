module

public import HighDimensionalNeumannPolya.SignedScalarResolvent

/-!
The scalar resolvents for both original angular continuations, including
the ordinary imaginary-part constant and the central cutoff identity.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

set_option maxHeartbeats 800000

def physicalOrdinarySignedH (b : Point d → ℝ) (ε : ℝ≥0) (a t l u σ Λ : ℝ)
    (r : Point d) (j : Fin d) : Point d → ℂ :=
  scalarRelativeMultiplier Λ (physicalSignedNu b (physicalOrdinaryInverseRoot ε t l u σ r j)
    ε a t)

def physicalCentralSignedH (b : Point d → ℝ) (ε : ℝ≥0) (a t s u Λ : ℝ)
    (r : Point d) : Point d → ℂ :=
  scalarRelativeMultiplier Λ (physicalSignedNu b
    (physicalCentralInverseRoot ε t r ((s : ℂ) + Complex.I * u)) ε a t)

theorem physicalOrdinaryDenominator_im_lower (ε : ℝ≥0) {δ t l u σ : ℝ}
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (y : Point d) (hy : 1 / 25 ≤ σ * y j) :
    3 / 50 * δ * u ≤ (physicalOrdinaryDenominator ε t l u σ r j y).im := by
  have h := (ordinaryFrozenDenominator_upper_bounds ε hδ hδt hl hε hεδ r
    (momentumToFrequency y) hr j hσ hu huε).2
      (by rwa [physicalMomentum_momentumToFrequency])
  rw [← physicalOrdinaryDenominator_literal, physicalMomentum_momentumToFrequency] at h
  exact h

theorem physicalCentralDenominator_im_on_band (ε : ℝ≥0) (hd : 0 < d)
    (t s u : ℝ) (r y : Point d) (hy : ∀ i : Fin d, |y i| ≤ 1 / 5) :
    (physicalCentralDenominator ε t r ((s : ℂ) + Complex.I * u) y).im = u := by
  have h := centralFrozenDenominator_upper_im_on_central ε hd t r (momentumToFrequency y)
    (by intro i; simpa only [physicalMomentum_momentumToFrequency] using hy i) s u
  rw [← physicalCentralDenominator_literal, physicalMomentum_momentumToFrequency] at h
  exact h

theorem sourceOrdinaryDenominatorConstant_nonneg (ε : ℝ≥0) (T : ℝ) :
    0 ≤ sourceOrdinaryDenominatorConstant ε T := by
  unfold sourceOrdinaryDenominatorConstant
  positivity

theorem sourceCentralDenominatorConstant_nonneg (ε : ℝ≥0) (T : ℝ) :
    0 ≤ sourceCentralDenominatorConstant ε T := by
  unfold sourceCentralDenominatorConstant
  positivity

theorem ordinarySignedH_control (hdim : 2 ≤ d) (ε : ℝ≥0)
    {a δ t T l u σ Λ Λ₀ M : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (htT : t ≤ T) (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ) (hM : 0 ≤ M)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j) :
    let C := signedScalarRelativeControlConstant ε a ha M (δ / 2)
      (sourceOrdinaryDenominatorConstant ε T) (3 / 50 * δ * u) Λ₀
    ComplexSourcePolynomialControl ε t 12 C (physicalOrdinarySignedH b ε a t l u σ Λ r j) ∧
      ComplexSourcePolynomialControl ε t 12 (C + 1)
        (fun y => physicalOrdinarySignedH b ε a t l u σ Λ r j y - 1) := by
  have hη : 0 < δ / 2 := by linarith
  have hc : 0 < 3 / 50 * δ * u := by positivity
  have hqc := complexSourcePolynomialControl_ordinaryDenominator hdim ε
    (hδ.le.trans hδt) htT (hε.trans (by norm_num)) hl hl2 hu.le r hr j hσ huε
  have hq := (contDiff_physicalOrdinaryDenominator ε t l u σ r j).differentiable (by norm_num)
  have hreal := physicalOrdinaryDenominator_re_lower ε hδ hδt hl hε hεδ r hr j hσ hu huε
  have him : ∀ y, b y ≠ 0 → 3 / 50 * δ * u ≤
      (physicalOrdinaryDenominator ε t l u σ r j y).im := fun y hy =>
    physicalOrdinaryDenominator_im_lower ε hδ hδt hl hε hεδ r hr j hσ hu huε y (hang y hy)
  have hC := sourceOrdinaryDenominatorConstant_nonneg ε T
  dsimp only
  change ComplexSourcePolynomialControl ε t (4 * 2 + 4)
    (signedScalarRelativeControlConstant ε a ha M (δ / 2)
      (sourceOrdinaryDenominatorConstant ε T) (3 / 50 * δ * u) Λ₀)
    (scalarRelativeMultiplier Λ
      (physicalSignedNu b (fun y => (Complex.sqrt
        (physicalOrdinaryDenominator ε t l u σ r j y))⁻¹) ε a t)) ∧ _
  constructor
  · exact complexSourcePolynomialControl_signedScalarRelative ha hM hη hC hc hΛ₀ hΛ
      hb hq hv hd hreal him hqc
  · exact complexSourcePolynomialControl_signedScalarRelativePart ha hM hη hC hc hΛ₀ hΛ
      hb hq hv hd hreal him hqc

theorem centralSignedH_control (hdim : 2 ≤ d) (ε : ℝ≥0)
    {a δ t T s u Λ Λ₀ M : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (htT : t ≤ T) (hs : 0 ≤ s) (hs2 : s ≤ 2) (hu : 0 < u) (hu2 : u ≤ 1 / 2)
    (hε : (ε : ℝ) ≤ 1) (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ) (hM : 0 ≤ M)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (hang : ∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5) :
    let C := signedScalarRelativeControlConstant ε a ha M δ
      (sourceCentralDenominatorConstant ε T) u Λ₀
    ComplexSourcePolynomialControl ε t 12 C (physicalCentralSignedH b ε a t s u Λ r) ∧
      ComplexSourcePolynomialControl ε t 12 (C + 1)
        (fun y => physicalCentralSignedH b ε a t s u Λ r y - 1) := by
  have hz : ‖(s : ℂ) + Complex.I * u‖ ≤ 3 := by
    calc
      _ ≤ ‖(s : ℂ)‖ + ‖Complex.I * u‖ := norm_add_le _ _
      _ = s + u := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs, abs_of_pos hu]
      _ ≤ _ := by linarith only [hs2, hu2]
  have hqc := complexSourcePolynomialControl_centralDenominator hdim ε
    (hδ.le.trans hδt) htT hε r hr _ hz
  have hq := (contDiff_physicalCentralDenominator ε t r
    ((s : ℂ) + Complex.I * u)).differentiable (by norm_num)
  have hreal := physicalCentralDenominator_re_lower ε hδ hδt hs r hr u
  have him : ∀ y, b y ≠ 0 → u ≤
      (physicalCentralDenominator ε t r ((s : ℂ) + Complex.I * u) y).im := by
    intro y hy
    rw [physicalCentralDenominator_im_on_band ε (by omega) t s u r y (hang y hy)]
  have hC := sourceCentralDenominatorConstant_nonneg ε T
  dsimp only
  change ComplexSourcePolynomialControl ε t (4 * 2 + 4)
    (signedScalarRelativeControlConstant ε a ha M δ
      (sourceCentralDenominatorConstant ε T) u Λ₀)
    (scalarRelativeMultiplier Λ
      (physicalSignedNu b (fun y => (Complex.sqrt
        (physicalCentralDenominator ε t r ((s : ℂ) + Complex.I * u) y))⁻¹) ε a t)) ∧ _
  constructor
  · exact complexSourcePolynomialControl_signedScalarRelative ha hM hδ hC hu hΛ₀ hΛ
      hb hq hv hd hreal him hqc
  · exact complexSourcePolynomialControl_signedScalarRelativePart ha hM hδ hC hu hΛ₀ hΛ
      hb hq hv hd hreal him hqc

theorem ordinarySignedH_contDiff (ε : ℝ≥0)
    {a δ t l u σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b)
    (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j) :
    ContDiff ℝ 1 (physicalOrdinarySignedH b ε a t l u σ Λ r j) := by
  have hν := contDiff_physicalSignedNu ε ha t hb
    (contDiff_physicalOrdinaryInverseRoot ε hδ hδt hl hε hεδ r hr j hσ hu huε)
  exact contDiff_scalarRelativeMultiplier hν
    (signedScalarRelative_denominator_ne_zero ε a t Λ (by positivity : 0 < 3 / 50 * δ * u)
      (fun y hy => physicalOrdinaryDenominator_im_lower ε hδ hδt hl hε hεδ
        r hr j hσ hu huε y (hang y hy)))

theorem centralSignedH_contDiff (ε : ℝ≥0) (hdim : 0 < d)
    {a δ t s u Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hs : 0 ≤ s) (hu : 0 < u) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b)
    (hang : ∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5) :
    ContDiff ℝ 1 (physicalCentralSignedH b ε a t s u Λ r) := by
  have hν := contDiff_physicalSignedNu ε ha t hb
    (contDiff_physicalCentralInverseRoot ε hδ hδt hs r hr u)
  exact contDiff_scalarRelativeMultiplier hν
    (signedScalarRelative_denominator_ne_zero ε a t Λ hu (by
      intro y hy
      rw [physicalCentralDenominator_im_on_band ε hdim t s u r y (hang y hy)]))

end HighDimensionalNeumannPolya
