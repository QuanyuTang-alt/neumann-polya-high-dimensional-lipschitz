module

public import HighDimensionalNeumannPolya.CubicHilbertSchmidtTrace
public import HighDimensionalNeumannPolya.ConvexHilbertSchmidtTrace

/-!
The literal smooth spectral trace of the actual damped cutoff numerator
has derivative `Tr (f'(A(s)) A'(s))`. Four values of the actual numerator
provide the Hilbert--Schmidt coefficients, and its norm-topology
derivative identifies the first variation without a new hypothesis.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def threeWeightDampedQuadratic (P S U _V K D J L : H →L[ℂ] H) : H →L[ℂ] H :=
  J * P * D + D * P * J -
    (D * P * L * P * U + D * P * K * P * D + U * P * L * P * D) + D * S * D

def threeWeightDampedCubic (P D L : H →L[ℂ] H) : H →L[ℂ] H :=
  -(D * P * L * P * D)

omit [CompleteSpace H] in
set_option maxHeartbeats 800000 in
theorem threeWeightDamped_affine_cubic (P S U V K D J L : H →L[ℂ] H) (x : ℝ) :
    threeWeightNumerator P (U + (x : ℂ) • D) (V + (x : ℂ) • J)
      (K + (x : ℂ) • L)
      ((U + (x : ℂ) • D) * S * (U + (x : ℂ) • D)) =
    operatorCubic (threeWeightNumerator P U V K (U * S * U))
      (threeWeightDampedVariation P S U V K D J L)
      (threeWeightDampedQuadratic P S U V K D J L)
      (threeWeightDampedCubic P D L) x := by
  simp only [threeWeightNumerator, threeWeightDampedVariation, threeWeightDampedQuadratic,
    threeWeightDampedCubic, operatorCubic, add_mul, mul_add,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  module

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem convexLowXOperator_affine (ε : ℝ≥0) {a δ t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (w : FixedProductPowers) (x : ℝ) :
    convexLowXOperator ε a ha δ t l R hδ hδt hl hR r hr w x =
      convexLowXOperator ε a ha δ t l R hδ hδt hl hR r hr w 0 +
        (x : ℂ) • convexLowXIncrementOperator ε a ha δ t l R hδ hδt hl hR r hr w := by
  simp only [convexLowXOperator, convexLowXIncrementOperator, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_zero]
  module

theorem convexDampedNumerator_is_cubic (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    ∃ B₀ B₁ B₂ B₃ : FreeL2 d →L[ℂ] FreeL2 d,
      ∀ x, convexDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ x =
        operatorCubic B₀ B₁ B₂ B₃ x := by
  let P := positionProjection Ω
  let S := dampedPositionOperator Ω τ hτ
  let w := convexLowXOperator ε a ha δ t l R hδ hδt hl hR r hr
  let v := convexLowXIncrementOperator ε a ha δ t l R hδ hδt hl hR r hr
  let U := w fixedLowXRootPowers 0
  let V := w fixedLowXXRootPowers 0
  let K := w fixedLowXSquarePowers 0
  let D := v fixedLowXRootPowers
  let J := v fixedLowXXRootPowers
  let L := v fixedLowXSquarePowers
  refine ⟨threeWeightNumerator P U V K (U * S * U),
    threeWeightDampedVariation P S U V K D J L,
    threeWeightDampedQuadratic P S U V K D J L, threeWeightDampedCubic P D L, ?_⟩
  intro x
  dsimp only [convexDampedNumerator]
  rw [convexLowXOperator_affine ε ha hδ hδt hl hR r hr fixedLowXRootPowers x,
    convexLowXOperator_affine ε ha hδ hδt hl hR r hr fixedLowXXRootPowers x,
    convexLowXOperator_affine ε ha hδ hδt hl hR r hr fixedLowXSquarePowers x]
  exact threeWeightDamped_affine_cubic P S U V K D J L x

theorem hasDerivAt_convexDampedNumerator_smooth_trace {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0)
    (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (∞ : ℝ≥0∞)) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 1 ≤ R)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) (s : ℝ) :
    let hR0 : 0 ≤ R := (by linarith)
    let A := convexDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR0 r hr τ hτ
    HasDerivAt (fun x => operatorTrace (cfc (fun z : ℂ => f z.re) (A x)))
      (operatorTrace (cfc (fun z : ℂ => deriv f z.re) (A s) *
        convexNumeratorVariation Ω ε a ha δ t l R hδ hδt hl hR0 r hr τ hτ s)) s := by
  have hR0 : 0 ≤ R := by linarith
  let A := convexDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR0 r hr τ hτ
  obtain ⟨B₀, B₁, B₂, B₃, he⟩ := convexDampedNumerator_is_cubic Ω ε ha hδ hδt hl hR0 r hr τ hτ
  have hHS (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
      IsHilbertSchmidt (operatorCubic B₀ B₁ B₂ B₃ x) := by
    rw [← he x]
    exact convexDampedNumerator_isHilbertSchmidt Ω hfinite hpos hd ε ha hδ hδt htT
      hl hl2 hR0 hx hx1 hp r hr τ hτ
  have hSA (x : ℝ) : IsSelfAdjoint (operatorCubic B₀ B₁ B₂ B₃ x) := by
    rw [← he x]
    exact convexDampedNumerator_selfAdjoint Ω ε ha hδ hδt hl hR0 r hr τ hτ x
  have hg := hasDerivAt_operatorCubic_smooth_trace hf hcomp hf₀ hf'
    (hHS 0 (by norm_num) (by norm_num))
    (hHS (1 / 3) (by norm_num) (by norm_num))
    (hHS (2 / 3) (by norm_num) (by norm_num))
    (hHS 1 (by norm_num) (by norm_num)) hSA s
  have hD := hasDerivAt_convexDampedNumerator Ω ε ha hδ hδt hl hR0 r hr τ hτ s
  rw [funext he] at hD
  have hident := hD.unique (hasDerivAt_operatorCubic B₀ B₁ B₂ B₃ s)
  rw [← hident] at hg
  simpa only [A, ← he] using hg

end HighDimensionalNeumannPolya
