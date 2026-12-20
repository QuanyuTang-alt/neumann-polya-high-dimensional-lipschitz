module

public import HighDimensionalNeumannPolya.ConvexDerivativeLeakTrace
public import HighDimensionalNeumannPolya.HilbertSchmidtCutoffTelescope

/-!
The actual operator defects at two consecutive radial cutoffs.
Their increments are integrals of the literal polynomial derivatives,
with the high-frequency gain retained in the Hilbert--Schmidt norm.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def convexReferenceVariation (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ t l R : ℝ)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (s : ℝ) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  let w := convexLowXOperator ε a ha δ t l R hδ hδt hl hR r hr
  let v := convexLowXIncrementOperator ε a ha δ t l R hδ hδt hl hR r hr
  threeWeightReferenceVariation (w fixedLowXRootPowers s) (w fixedLowXXRootPowers s)
    (w fixedLowXSquarePowers s) (v fixedLowXRootPowers) (v fixedLowXXRootPowers)
    (v fixedLowXSquarePowers)

theorem continuous_convexReferenceVariation (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    Continuous (convexReferenceVariation ε a ha δ t l R hδ hδt hl hR r hr) := by
  have hW (w : FixedProductPowers) :
      Continuous (convexLowXOperator ε a ha δ t l R hδ hδt hl hR r hr w) :=
    continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_convexLowXOperator ε ha hδ hδt hl hR r hr w s).continuousAt
  unfold convexReferenceVariation threeWeightReferenceVariation
  fun_prop

theorem continuous_convexNumeratorVariation (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    Continuous (convexNumeratorVariation Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ) := by
  have hW (w : FixedProductPowers) :
      Continuous (convexLowXOperator ε a ha δ t l R hδ hδt hl hR r hr w) :=
    continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_convexLowXOperator ε ha hδ hδt hl hR r hr w s).continuousAt
  unfold convexNumeratorVariation threeWeightDampedVariation
  fun_prop

theorem hasDerivAt_convexReferenceVariation (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (s : ℝ) :
    HasDerivAt (convexReference ε a ha δ t l R hδ hδt hl hR r hr)
      (convexReferenceVariation ε a ha δ t l R hδ hδt hl hR r hr s) s := by
  have h := hasDerivAt_convexLowXOperator ε ha hδ hδt hl hR r hr
  exact hasDerivAt_threeWeightReference (h fixedLowXRootPowers s)
    (h fixedLowXXRootPowers s) (h fixedLowXSquarePowers s)

theorem fixedLowXDefect_increment (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 1 ≤ R)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    let hR0 : 0 ≤ R := (by linarith)
    let P := positionProjection Ω
    let D (X : ℝ) (hX : 0 ≤ X) :=
      fixedLowXDampedNumerator Ω ε a ha δ t l X hδ hδt hl hX r hr τ hτ -
        fixedLowXReference ε a ha δ t l X hδ hδt hl hX r hr * P
    IsHilbertSchmidt (D (2 * R) (by positivity) - D R hR0) ∧
      hilbertSchmidtNorm (D (2 * R) (by positivity) - D R hR0) ≤
        convexVariationDefectConstant ε a ha δ T R * Real.sqrt (relativeHeatMass Ω hfinite) := by
  have hR0 : 0 ≤ R := by linarith
  let P := positionProjection Ω
  let A := convexDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR0 r hr τ hτ
  let A' := convexNumeratorVariation Ω ε a ha δ t l R hδ hδt hl hR0 r hr τ hτ
  let b := convexReference ε a ha δ t l R hδ hδt hl hR0 r hr
  let b' := convexReferenceVariation ε a ha δ t l R hδ hδt hl hR0 r hr
  have hb (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
      b' s = (convexDerivativeSymbol ε a ha δ t l R s
        hδ hδt hl hR0 hs hs1 r hr).operator volume :=
    convexReferenceVariation_eq_derivativeSymbol ε ha hδ hδt hl hR0 hs hs1 r hr
  have hbound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      IsHilbertSchmidt (A' s - b' s * P) ∧
        hilbertSchmidtNorm (A' s - b' s * P) ≤
          convexVariationDefectConstant ε a ha δ T R * Real.sqrt (relativeHeatMass Ω hfinite) := by
    rw [hb s hs.1 hs.2]
    exact convexNumeratorVariation_defect_control Ω hfinite hpos hd ε ha hδ hδt htT
      hl hl2 hR hs.1 hs.2 hp r hr τ hτ
  have hc : Continuous (fun s => A' s - b' s * P) :=
    (continuous_convexNumeratorVariation Ω ε ha hδ hδt hl hR0 r hr τ hτ).sub
    ((continuous_convexReferenceVariation ε ha hδ hδt hl hR0 r hr).mul continuous_const)
  have hnC := (hilbertSchmidtNorm_nonneg _).trans (hbound 0 ⟨le_rfl, by norm_num⟩).2
  have h := hilbertSchmidt_unitInterval_increment hc
    (fun s _ => (hasDerivAt_convexDampedNumerator Ω ε ha hδ hδt hl hR0 r hr τ hτ s).sub
      ((hasDerivAt_convexReferenceVariation ε ha hδ hδt hl hR0 r hr s).mul_const P))
    hnC hbound
  have hA := convexDampedNumerator_endpoints Ω ε ha hδ hδt hl hR0 r hr τ hτ
  have hb₀ := convexReference_endpoints ε ha hδ hδt hl hR0 r hr
  simp only [Pi.sub_apply] at h
  rw [hA.1, hA.2, hb₀.1, hb₀.2] at h
  exact h

theorem fixedLowXCommutator_increment (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 1 ≤ R)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    let hR0 : 0 ≤ R := (by linarith)
    let P := positionProjection Ω
    let D (X : ℝ) (hX : 0 ≤ X) :=
      fixedLowXReference ε a ha δ t l X hδ hδt hl hX r hr * P -
        P * fixedLowXReference ε a ha δ t l X hδ hδt hl hX r hr
    IsHilbertSchmidt (D (2 * R) (by positivity) - D R hR0) ∧
      hilbertSchmidtNorm (D (2 * R) (by positivity) - D R hR0) ≤
        fixedProductMarkGain ε .highX (2 * (R - 1)) *
          convexDerivativeCommutatorConstant ε a ha δ T * Real.sqrt (relativeHeatMass Ω hfinite) := by
  have hR0 : 0 ≤ R := by linarith
  let P := positionProjection Ω
  let b := convexReference ε a ha δ t l R hδ hδt hl hR0 r hr
  let b' := convexReferenceVariation ε a ha δ t l R hδ hδt hl hR0 r hr
  have hb (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
      b' s = (convexDerivativeSymbol ε a ha δ t l R s
        hδ hδt hl hR0 hs hs1 r hr).operator volume :=
    convexReferenceVariation_eq_derivativeSymbol ε ha hδ hδt hl hR0 hs hs1 r hr
  have hbound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      IsHilbertSchmidt (b' s * P - P * b' s) ∧
        hilbertSchmidtNorm (b' s * P - P * b' s) ≤
          fixedProductMarkGain ε .highX (2 * (R - 1)) *
            convexDerivativeCommutatorConstant ε a ha δ T * Real.sqrt (relativeHeatMass Ω hfinite) := by
    rw [hb s hs.1 hs.2]
    exact convexDerivative_commutator_control Ω hfinite hpos hd ε ha hδ hδt htT
      hl hl2 hR hs.1 hs.2 hp r hr
  have hc : Continuous (fun s => b' s * P) :=
    (continuous_convexReferenceVariation ε ha hδ hδt hl hR0 r hr).mul continuous_const
  have hc' : Continuous (fun s => P * b' s) :=
    continuous_const.mul (continuous_convexReferenceVariation ε ha hδ hδt hl hR0 r hr)
  have hnC := (hilbertSchmidtNorm_nonneg _).trans (hbound 0 ⟨le_rfl, by norm_num⟩).2
  have h := hilbertSchmidt_unitInterval_increment (hc.sub hc')
    (fun s _ => ((hasDerivAt_convexReferenceVariation ε ha hδ hδt hl hR0 r hr s).mul_const P).sub
      ((hasDerivAt_convexReferenceVariation ε ha hδ hδt hl hR0 r hr s).const_mul P))
    hnC hbound
  have hb₀ := convexReference_endpoints ε ha hδ hδt hl hR0 r hr
  simp only [Pi.sub_apply] at h
  rw [hb₀.1, hb₀.2] at h
  exact h

end HighDimensionalNeumannPolya
