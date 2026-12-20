module

public import HighDimensionalNeumannPolya.ThreeWeightComparison
public import HighDimensionalNeumannPolya.LowXDampedProfiles

/-!
The actual retained, damped normalized numerator and free multiplier.
All relative and smooth comparison estimates are proved from source
parameters, with explicit dimension/domain/damping-independent constants
at each fixed retained cutoff.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def fixedLowXRootPowers : FixedProductPowers := ⟨0, 0, 1⟩
def fixedLowXXRootPowers : FixedProductPowers := ⟨1, 0, 1⟩
def fixedLowXSquarePowers : FixedProductPowers := ⟨0, 1, 0⟩

variable {d : ℕ}

def fixedLowXDampedNumerator (Ω : Opens (Point d)) (ε : ℝ≥0)
    (a : ℝ) (ha : 0 < a) (δ t l R : ℝ)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) : FreeL2 d →L[ℂ] FreeL2 d :=
  let w := fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr
  threeWeightNumerator (positionProjection Ω) ((w fixedLowXRootPowers).operator volume)
    ((w fixedLowXXRootPowers).operator volume) ((w fixedLowXSquarePowers).operator volume)
    (fixedProductLowXDampedOperator Ω ε a ha δ t l R hδ hδt hl hR r hr
      fixedLowXRootPowers fixedLowXRootPowers τ hτ)

def fixedLowXReference (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ t l R : ℝ)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  let w := fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr
  threeWeightReference ((w fixedLowXRootPowers).operator volume)
    ((w fixedLowXXRootPowers).operator volume) ((w fixedLowXSquarePowers).operator volume)

def fixedLowXNumeratorDefectConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T R : ℝ) : ℝ :=
  let bu := fixedProductLowXBound δ R fixedLowXRootPowers
  let bv := fixedProductLowXBound δ R fixedLowXXRootPowers
  let bk := fixedProductLowXBound δ R fixedLowXSquarePowers
  let cu := fixedProductLowXCommutatorConstant ε a ha δ T fixedLowXRootPowers
  let cv := fixedProductLowXCommutatorConstant ε a ha δ T fixedLowXXRootPowers
  let ck := fixedProductLowXCommutatorConstant ε a ha δ T fixedLowXSquarePowers
  (bu * bk + bv) * cu + bu * cv + bu ^ 2 * ck +
    Real.sqrt (fixedLowXDampedPositionConstant ε a ha δ T fixedLowXRootPowers fixedLowXRootPowers)

def fixedLowXReferenceCommutatorConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T R : ℝ) : ℝ :=
  let bu := fixedProductLowXBound δ R fixedLowXRootPowers
  let bv := fixedProductLowXBound δ R fixedLowXXRootPowers
  let bk := fixedProductLowXBound δ R fixedLowXSquarePowers
  let cu := fixedProductLowXCommutatorConstant ε a ha δ T fixedLowXRootPowers
  let cv := fixedProductLowXCommutatorConstant ε a ha δ T fixedLowXXRootPowers
  let ck := fixedProductLowXCommutatorConstant ε a ha δ T fixedLowXSquarePowers
  2 * (bv * cu + bu * cv) + 2 * bu * bk * cu + bu ^ 2 * ck

theorem fixedLowXNumerator_budgets (ε : ℝ≥0) {a δ T t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    let letter := fixedProductLowXLetter ε a ha δ T t l R hδ hδt hl hR r hr
    threeWeightDefectBudget (letter fixedLowXRootPowers) (letter fixedLowXXRootPowers)
      (letter fixedLowXSquarePowers)
      (Real.sqrt (fixedLowXDampedPositionConstant ε a ha δ T
        fixedLowXRootPowers fixedLowXRootPowers)) = fixedLowXNumeratorDefectConstant ε a ha δ T R ∧
    threeWeightReferenceBudget (letter fixedLowXRootPowers) (letter fixedLowXXRootPowers)
      (letter fixedLowXSquarePowers) = fixedLowXReferenceCommutatorConstant ε a ha δ T R := by
  dsimp only
  constructor
  · simp only [threeWeightDefectBudget, fixedProductLowXLetter_bound,
      fixedProductLowXLetter_commutatorBound, fixedLowXNumeratorDefectConstant]
  · simp only [threeWeightReferenceBudget, projectionCommutatorBudget, projectionProductBudget,
      fixedProductLowXLetter_bound, fixedProductLowXLetter_commutatorBound,
      fixedLowXReferenceCommutatorConstant]
    ring

theorem fixedProductLowXSymbol_selfAdjoint (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (z : FixedProductPowers) :
    IsSelfAdjoint ((fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr z).operator volume) :=
  BoundedSymbol.operator_selfAdjoint _ volume (fun _ => Complex.conj_ofReal _)

theorem fixedLowXDampedNumerator_selfAdjoint (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    IsSelfAdjoint (fixedLowXDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ) := by
  have hs := fixedProductLowXSymbol_selfAdjoint ε ha hδ hδt hl hR r hr
  exact threeWeightNumerator_selfAdjoint (positionProjection_selfAdjoint Ω) (hs _) (hs _) (hs _)
    ((dampedPositionOperator_selfAdjoint Ω hτ).conjugate_self (hs fixedLowXRootPowers))

theorem fixedLowXReference_selfAdjoint (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    IsSelfAdjoint (fixedLowXReference ε a ha δ t l R hδ hδt hl hR r hr) :=
  threeWeightReference_selfAdjoint
    (fixedProductLowXSymbol_selfAdjoint ε ha hδ hδt hl hR r hr _)
    (fixedProductLowXSymbol_selfAdjoint ε ha hδ hδt hl hR r hr _)
    (fixedProductLowXSymbol_selfAdjoint ε ha hδ hδt hl hR r hr _)

theorem fixedLowXDampedNumerator_twoDefect_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    let P := positionProjection Ω
    let A := fixedLowXDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ
    let b := fixedLowXReference ε a ha δ t l R hδ hδt hl hR r hr
    IsHilbertSchmidt (A * P - P * b) ∧ IsHilbertSchmidt (A * (1 - P)) ∧
      hilbertSchmidtNorm (A * P - P * b) + hilbertSchmidtNorm (A * (1 - P)) ≤
        (2 * fixedLowXNumeratorDefectConstant ε a ha δ T R +
          fixedLowXReferenceCommutatorConstant ε a ha δ T R) *
            Real.sqrt (relativeHeatMass Ω hfinite) := by
  have ht : 0 < t := hδ.trans_le hδt
  have hp0 : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht.le]
    have hp' := hp
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)] at hp'
    linarith only [hp', sq_nonneg (ε : ℝ)]
  let letter := fixedProductLowXLetter ε a ha δ T t l R hδ hδt hl hR r hr
  have hc := fixedProductLowXLetter_controlled Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hR hp0 r hr
  have hL := fixedProductLowXDamped_hilbertSchmidt_control Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hR hp r hr fixedLowXRootPowers fixedLowXRootPowers τ hτ
  have h := threeWeight_twoDefect_control (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (norm_positionComplement_le Ω)
    (relativeHeatMass_nonneg Ω hfinite hpos hd)
    (letter fixedLowXRootPowers) (letter fixedLowXXRootPowers) (letter fixedLowXSquarePowers)
    (hc _) (hc _) (hc _) hL.1 hL.2
  have hb := fixedLowXNumerator_budgets ε ha hδ hδt hl hR r hr (T := T)
  dsimp only at hb
  dsimp only [letter] at h
  rw [hb.1, hb.2] at h
  exact h

theorem fixedLowXDampedNumerator_smooth_control {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf₀ : f 0 = 0)
    (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    let P := positionProjection Ω
    let A := fixedLowXDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ
    let b := fixedLowXReference ε a ha δ t l R hδ hδt hl hR r hr
    IsHilbertSchmidt (cfc (fun z : ℂ => f z.re) A - cfc (fun z : ℂ => f z.re) b * P) ∧
      hilbertSchmidtNorm (cfc (fun z : ℂ => f z.re) A -
        cfc (fun z : ℂ => f z.re) b * P) ≤
          (3 * (2 * Real.pi)⁻¹ * (∫ u : ℝ, ‖angularFourierTransform (deriv f) u‖)) *
            (2 * fixedLowXNumeratorDefectConstant ε a ha δ T R +
              fixedLowXReferenceCommutatorConstant ε a ha δ T R) *
                Real.sqrt (relativeHeatMass Ω hfinite) := by
  have hd' := fixedLowXDampedNumerator_twoDefect_control Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hR hp r hr τ hτ
  have h := smoothCfc_twoDefect_control hf hcomp hf₀
    (fixedLowXDampedNumerator_selfAdjoint Ω ε ha hδ hδt hl hR r hr τ hτ)
    (fixedLowXReference_selfAdjoint ε ha hδ hδt hl hR r hr)
    (positionProjection_selfAdjoint Ω) hd'.1 hd'.2.1
  refine ⟨h.1, h.2.trans ?_⟩
  have ht : 0 ≤ 3 * (2 * Real.pi)⁻¹ *
      (∫ u : ℝ, ‖angularFourierTransform (deriv f) u‖) :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left hd'.2.2 ht).trans_eq (by ring)

theorem uniform_fixedLowXDampedNumerator_smooth {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf₀ : f 0 = 0)
    (ε : ℝ≥0) {a δ T : ℝ} (ha : 0 < a) (hδ : 0 < δ) (_hδT : δ ≤ T) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞), 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
          ∀ R : ℝ, ∀ hR : 0 ≤ R, ∀ r : Point d,
            ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
              ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
              let P := positionProjection Ω
              let A := fixedLowXDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ
              let b := fixedLowXReference ε a ha δ t l R hδ hδt hl hR r hr
              IsHilbertSchmidt (cfc (fun z : ℂ => f z.re) A -
                cfc (fun z : ℂ => f z.re) b * P) ∧
                hilbertSchmidtNorm (cfc (fun z : ℂ => f z.re) A -
                  cfc (fun z : ℂ => f z.re) b * P) ≤
                    (3 * (2 * Real.pi)⁻¹ * (∫ u : ℝ, ‖angularFourierTransform (deriv f) u‖)) *
                      (2 * fixedLowXNumeratorDefectConstant ε a ha δ T R +
                        fixedLowXReferenceCommutatorConstant ε a ha δ T R) *
                          Real.sqrt (relativeHeatMass Ω hfinite) := by
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * (T + 40 * ε + 2400 * (ε : ℝ) ^ 2))
  refine ⟨max D 4, ?_⟩
  intro d hd Ω hfinite hpos t hδt htT l hl hl2 R hR r hr τ hτ
  have hd4 : 4 ≤ d := (le_max_right D 4).trans hd
  have hDd : (D : ℝ) ≤ d := by exact_mod_cast (le_max_left D 4).trans hd
  have ht : 0 < t := hδ.trans_le hδt
  have hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)]
    linarith only [hD, hDd, htT]
  exact fixedLowXDampedNumerator_smooth_control hf hcomp hf₀ Ω hfinite hpos hd4 ε ha hδ hδt htT
    hl hl2 hR hp r hr τ hτ

end HighDimensionalNeumannPolya
