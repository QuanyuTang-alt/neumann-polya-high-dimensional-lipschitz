module

public import HighDimensionalNeumannPolya.ConvexSingleTrace
public import HighDimensionalNeumannPolya.ThreeWeightComparison

/-!
The two actual defects and the smooth functional comparison along the
convex cutoff interpolation. The constants are uniform in the interpolation
parameter and use the previously proved cutoff budgets at radius `2 * R`.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem convexNumerator_budgets (ε : ℝ≥0) {a δ T t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    let letter := convexLowXLetter ε a ha δ T t l R s hδ hδt hl hR hs hs1 r hr
    threeWeightDefectBudget (letter fixedLowXRootPowers) (letter fixedLowXXRootPowers)
      (letter fixedLowXSquarePowers)
      (Real.sqrt (fixedLowXDampedPositionConstant ε a ha δ T
        fixedLowXRootPowers fixedLowXRootPowers)) =
          fixedLowXNumeratorDefectConstant ε a ha δ T (2 * R) ∧
    threeWeightReferenceBudget (letter fixedLowXRootPowers) (letter fixedLowXXRootPowers)
      (letter fixedLowXSquarePowers) =
        fixedLowXReferenceCommutatorConstant ε a ha δ T (2 * R) := by
  dsimp only
  constructor
  · simp only [threeWeightDefectBudget, convexLowXLetter_bound,
      convexLowXLetter_commutatorBound, fixedLowXNumeratorDefectConstant]
  · simp only [threeWeightReferenceBudget, projectionCommutatorBudget, projectionProductBudget,
      convexLowXLetter_bound, convexLowXLetter_commutatorBound,
      fixedLowXReferenceCommutatorConstant]
    ring

set_option maxHeartbeats 600000 in
theorem convexDampedNumerator_defect_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    let P := positionProjection Ω
    let A := convexDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ s
    let b := convexReference ε a ha δ t l R hδ hδt hl hR r hr s
    IsHilbertSchmidt (A - b * P) ∧
      hilbertSchmidtNorm (A - b * P) ≤
        fixedLowXNumeratorDefectConstant ε a ha δ T (2 * R) *
          Real.sqrt (relativeHeatMass Ω hfinite) := by
  have ht : 0 < t := hδ.trans_le hδt
  have hp0 : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht.le]
    have hp' := hp
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)] at hp'
    linarith only [hp', sq_nonneg (ε : ℝ)]
  let letter := convexLowXLetter ε a ha δ T t l R s hδ hδt hl hR hs hs1 r hr
  have hc := convexLowXLetter_controlled Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hR hs hs1 hp0 r hr
  have hL := convexLowXDamped_hilbertSchmidt_control Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hR hs hs1 hp r hr fixedLowXRootPowers fixedLowXRootPowers τ hτ
  have h := threeWeight_defect_control (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (relativeHeatMass_nonneg Ω hfinite hpos hd)
    (letter fixedLowXRootPowers) (letter fixedLowXXRootPowers) (letter fixedLowXSquarePowers)
    (hc _) (hc _) (hc _) hL.1 hL.2
  have hb := convexNumerator_budgets ε ha hδ hδt hl hR hs hs1 r hr (T := T)
  dsimp only at hb
  dsimp only [letter] at h
  rw [hb.1] at h
  simpa only [convexLowXLetter, symbolProjectionLetter, convexLowXOperator_symbol,
    convexDampedNumerator, convexReference, convexLowXDampedOperator] using h

set_option maxHeartbeats 600000 in
theorem convexDampedNumerator_twoDefect_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    let P := positionProjection Ω
    let A := convexDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ s
    let b := convexReference ε a ha δ t l R hδ hδt hl hR r hr s
    IsHilbertSchmidt (A * P - P * b) ∧ IsHilbertSchmidt (A * (1 - P)) ∧
      hilbertSchmidtNorm (A * P - P * b) + hilbertSchmidtNorm (A * (1 - P)) ≤
        (2 * fixedLowXNumeratorDefectConstant ε a ha δ T (2 * R) +
          fixedLowXReferenceCommutatorConstant ε a ha δ T (2 * R)) *
            Real.sqrt (relativeHeatMass Ω hfinite) := by
  have ht : 0 < t := hδ.trans_le hδt
  have hp0 : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht.le]
    have hp' := hp
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)] at hp'
    linarith only [hp', sq_nonneg (ε : ℝ)]
  let letter := convexLowXLetter ε a ha δ T t l R s hδ hδt hl hR hs hs1 r hr
  have hc := convexLowXLetter_controlled Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hR hs hs1 hp0 r hr
  have hL := convexLowXDamped_hilbertSchmidt_control Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hR hs hs1 hp r hr fixedLowXRootPowers fixedLowXRootPowers τ hτ
  have h := threeWeight_twoDefect_control (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (norm_positionComplement_le Ω)
    (relativeHeatMass_nonneg Ω hfinite hpos hd)
    (letter fixedLowXRootPowers) (letter fixedLowXXRootPowers) (letter fixedLowXSquarePowers)
    (hc _) (hc _) (hc _) hL.1 hL.2
  have hb := convexNumerator_budgets ε ha hδ hδt hl hR hs hs1 r hr (T := T)
  dsimp only at hb
  dsimp only [letter] at h
  rw [hb.1, hb.2] at h
  simpa only [convexLowXLetter, symbolProjectionLetter, convexLowXOperator_symbol,
    convexDampedNumerator, convexReference, convexLowXDampedOperator] using h

theorem convexDampedNumerator_smooth_control {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf₀ : f 0 = 0)
    (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R s : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    let P := positionProjection Ω
    let A := convexDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ s
    let b := convexReference ε a ha δ t l R hδ hδt hl hR r hr s
    IsHilbertSchmidt (cfc (fun z : ℂ => f z.re) A - cfc (fun z : ℂ => f z.re) b * P) ∧
      hilbertSchmidtNorm (cfc (fun z : ℂ => f z.re) A -
        cfc (fun z : ℂ => f z.re) b * P) ≤
          (3 * (2 * Real.pi)⁻¹ * (∫ u : ℝ, ‖angularFourierTransform (deriv f) u‖)) *
            (2 * fixedLowXNumeratorDefectConstant ε a ha δ T (2 * R) +
              fixedLowXReferenceCommutatorConstant ε a ha δ T (2 * R)) *
                Real.sqrt (relativeHeatMass Ω hfinite) := by
  have hd' := convexDampedNumerator_twoDefect_control Ω hfinite hpos hd ε ha hδ hδt htT
    hl hl2 hR hs hs1 hp r hr τ hτ
  have h := smoothCfc_twoDefect_control hf hcomp hf₀
    (convexDampedNumerator_selfAdjoint Ω ε ha hδ hδt hl hR r hr τ hτ s)
    (convexReference_selfAdjoint ε ha hδ hδt hl hR r hr s)
    (positionProjection_selfAdjoint Ω) hd'.1 hd'.2.1
  refine ⟨h.1, h.2.trans ?_⟩
  have ht : 0 ≤ 3 * (2 * Real.pi)⁻¹ *
      (∫ u : ℝ, ‖angularFourierTransform (deriv f) u‖) :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left hd'.2.2 ht).trans_eq (by ring)

theorem uniform_convexDampedNumerator_smooth {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf₀ : f 0 = 0)
    (ε : ℝ≥0) {a δ T : ℝ} (ha : 0 < a) (hδ : 0 < δ) (_hδT : δ ≤ T) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞), 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
          ∀ R : ℝ, ∀ hR : 0 ≤ R, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ r : Point d,
            ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
              ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
              let P := positionProjection Ω
              let A := convexDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ s
              let b := convexReference ε a ha δ t l R hδ hδt hl hR r hr s
              IsHilbertSchmidt (cfc (fun z : ℂ => f z.re) A -
                cfc (fun z : ℂ => f z.re) b * P) ∧
                hilbertSchmidtNorm (cfc (fun z : ℂ => f z.re) A -
                  cfc (fun z : ℂ => f z.re) b * P) ≤
                    (3 * (2 * Real.pi)⁻¹ * (∫ u : ℝ, ‖angularFourierTransform (deriv f) u‖)) *
                      (2 * fixedLowXNumeratorDefectConstant ε a ha δ T (2 * R) +
                        fixedLowXReferenceCommutatorConstant ε a ha δ T (2 * R)) *
                          Real.sqrt (relativeHeatMass Ω hfinite) := by
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * (T + 40 * ε + 2400 * (ε : ℝ) ^ 2))
  refine ⟨max D 4, ?_⟩
  intro d hd Ω hfinite hpos t hδt htT l hl hl2 R hR s hs hs1 r hr τ hτ
  have hd4 : 4 ≤ d := (le_max_right D 4).trans hd
  have hDd : (D : ℝ) ≤ d := by exact_mod_cast (le_max_left D 4).trans hd
  have ht : 0 < t := hδ.trans_le hδt
  have hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)]
    linarith only [hD, hDd, htT]
  exact convexDampedNumerator_smooth_control hf hcomp hf₀ Ω hfinite hpos hd4 ε ha hδ hδt htT
    hl hl2 hR hs hs1 hp r hr τ hτ

end HighDimensionalNeumannPolya
