module

public import HighDimensionalNeumannPolya.OriginalSmoothHaarMixing
public import HighDimensionalNeumannPolya.RealSmoothTests
public import HighDimensionalNeumannPolya.UntruncatedSquareRelativeTrace

/-!
Original frame functionals without the radial cutoff, and with the
actual squared-position kernel. Uniform pointwise radial-tail estimates
and damping replacement hold for every genuine rotated domain. No
integrability of the new frame functions is presumed in these statements.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def originalUntruncatedSmoothFrameRelativeTrace (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a t l : ℝ} (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) (f : ℝ → ℝ) (U : OrthogonalFrame d) : ℂ :=
  let Ω' := orthogonalDomain (frameIsometry U).symm Ω
  originalTestRelativeTrace Ω' (fixedDampedNumerator Ω' ε a ha t l ht hl r hr τ hτ)
    (fixedClassicalValue ε a t l r) f 1

def originalSquareSmoothFrameRelativeTrace (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a t l : ℝ} (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (f : ℝ → ℝ) (U : OrthogonalFrame d) : ℂ :=
  let Ω' := orthogonalDomain (frameIsometry U).symm Ω
  originalTestRelativeTrace Ω' (fixedSquareNumerator Ω' ε a ha t l ht hl r hr)
    (fixedClassicalValue ε a t l r) f 1

theorem originalUntruncatedSmoothFrameRelativeTrace_eq_fixed (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a t l : ℝ} (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) (f : ℝ → ℝ) (U : OrthogonalFrame d) :
    originalUntruncatedSmoothFrameRelativeTrace Ω ε ha ht hl r hr τ hτ f U =
      fixedRelativeSmoothTrace (orthogonalDomain (frameIsometry U).symm Ω)
        ε a ha t l ht hl r hr τ hτ (complexifiedRealTest f) := by
  simp only [originalUntruncatedSmoothFrameRelativeTrace, originalTestRelativeTrace,
    fixedRelativeSmoothTrace, rescaledRealTest, one_pow, div_one, complexifiedRealTest]

theorem originalSmoothFrameRelativeTrace_eq_lowX (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) (f : ℝ → ℝ) (U : OrthogonalFrame d) :
    originalSmoothFrameRelativeTrace Ω ε ha hδ hδt hl hR r hr τ hτ f 1 U =
      fixedLowXRelativeSmoothTrace (orthogonalDomain (frameIsometry U).symm Ω)
        ε a ha δ t l R hδ hδt hl hR r hr τ hτ (complexifiedRealTest f) := by
  simp only [originalSmoothFrameRelativeTrace, originalTestRelativeTrace,
    fixedLowXRelativeSmoothTrace, rescaledRealTest, one_pow, div_one, complexifiedRealTest]

theorem originalSquareSmoothFrameRelativeTrace_eq_fixed (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a t l : ℝ} (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (f : ℝ → ℝ) (U : OrthogonalFrame d) :
    originalSquareSmoothFrameRelativeTrace Ω ε ha ht hl r hr f U =
      fixedSquareRelativeSmoothTrace (orthogonalDomain (frameIsometry U).symm Ω)
        ε a ha t l ht hl r hr (complexifiedRealTest f) := by
  simp only [originalSquareSmoothFrameRelativeTrace, originalTestRelativeTrace,
    fixedSquareRelativeSmoothTrace, rescaledRealTest, one_pow, div_one, complexifiedRealTest]

theorem uniform_originalSmoothFrame_radial_tail {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf₁ : deriv f 0 = 0) (hf₂ : deriv (deriv f) 0 = 0)
    (ε : ℝ≥0) {a δ T : ℝ} (ha : 0 < a) (hδ : 0 < δ) (τ : ℝ≥0) (hτ : 0 < τ) :
    ∃ C : ℝ, ∃ d₀ : ℕ, 0 ≤ C ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞), 0 < volume (Ω : Set (Point d)) →
          ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
            ∀ R : ℝ, ∀ hR : 1 ≤ R, a ≤ R → ∀ r : Point d,
              ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
                ∀ U : OrthogonalFrame d,
                  ‖originalUntruncatedSmoothFrameRelativeTrace Ω ε ha (hδ.trans_le hδt) hl
                      r hr τ hτ f U -
                    originalSmoothFrameRelativeTrace Ω ε ha hδ hδt hl
                      (zero_le_one.trans hR) r hr τ hτ f 1 U‖ ≤
                    C * Real.exp (-(fullWeightExponent ε / 32) * R) * relativeHeatMass Ω hfinite := by
  have hF := contDiff_complexifiedRealTest hf
  have hcF := hasCompactSupport_deriv_complexifiedRealTest (contDiff_infty_iff_deriv.mp hf).1 hcomp
  have hz := complexifiedRealTest_zero_jets hf hf₀ hf₁ hf₂
  obtain ⟨p, _, hp, _⟩ := smoothDerivative_bounded_lipschitz hF hcF
  obtain ⟨q, _, hq, _⟩ := smoothDerivative_bounded_lipschitz
    (contDiff_infty_iff_deriv.mp hF).2 hcF.deriv
  obtain ⟨C, D, hC, hD⟩ := uniform_fixedRelativeSmoothTrace_radial_tail hF hcF
    hz.1 hz.2.1 hz.2.2 p hp q hq ε ha hδ τ hτ (T := T)
  refine ⟨C, D, hC, ?_⟩
  intro d hd Ω hfinite hpos t hδt htT l hl hl2 R hR haR r hr U
  let Ω' := orthogonalDomain (frameIsometry U).symm Ω
  have hf' : volume (Ω' : Set (Point d)) < (⊤ : ℝ≥0∞) := by
    rw [orthogonalDomain_volume]
    exact hfinite
  have hp' : 0 < volume (Ω' : Set (Point d)) := by
    rw [orthogonalDomain_volume]
    exact hpos
  have h := hD d hd Ω' hf' hp' t hδt htT l hl hl2 R hR haR r hr
  rw [relativeHeatMass_orthogonalDomain (frameIsometry U).symm Ω hfinite hf'] at h
  rw [originalUntruncatedSmoothFrameRelativeTrace_eq_fixed,
    originalSmoothFrameRelativeTrace_eq_lowX]
  exact h

theorem uniform_originalSmoothFrame_damping_replacement {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf₁ : deriv f 0 = 0)
    (ε : ℝ≥0) {a δ T : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδT : δ ≤ T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞), 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
          ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
            ∀ τ : ℝ≥0, ∀ hτ : 0 < τ, τ ≤ 1 → ∀ U : OrthogonalFrame d,
              ‖originalSquareSmoothFrameRelativeTrace Ω ε ha (hδ.trans_le hδt) hl r hr f U -
                originalUntruncatedSmoothFrameRelativeTrace Ω ε ha (hδ.trans_le hδt) hl
                  r hr τ hτ f U‖ ≤ (τ : ℝ) * K * relativeHeatMass Ω hfinite := by
  have hF := contDiff_complexifiedRealTest hf
  have hcF := hasCompactSupport_deriv_complexifiedRealTest (contDiff_infty_iff_deriv.mp hf).1 hcomp
  obtain ⟨K, hK, D, hD⟩ := uniform_fixedRelativeSmoothTrace_damping_replacement hF hcF
    (by simp only [complexifiedRealTest, hf₀, Complex.ofReal_zero])
    (by rw [deriv_complexifiedRealTest (contDiff_infty_iff_deriv.mp hf).1];
        simp only [complexifiedRealTest, hf₁, Complex.ofReal_zero])
    ε ha hδ hδT
  refine ⟨K, hK, D, ?_⟩
  intro d hd Ω hfinite hpos t hδt htT l hl hl2 r hr τ hτ hτ1 U
  let Ω' := orthogonalDomain (frameIsometry U).symm Ω
  have hf' : volume (Ω' : Set (Point d)) < (⊤ : ℝ≥0∞) := by
    rw [orthogonalDomain_volume]
    exact hfinite
  have hp' : 0 < volume (Ω' : Set (Point d)) := by
    rw [orthogonalDomain_volume]
    exact hpos
  have h := hD d hd Ω' hf' hp' t hδt htT l hl hl2 r hr τ hτ hτ1
  rw [relativeHeatMass_orthogonalDomain (frameIsometry U).symm Ω hfinite hf'] at h
  rw [originalSquareSmoothFrameRelativeTrace_eq_fixed,
    originalUntruncatedSmoothFrameRelativeTrace_eq_fixed]
  exact h

end HighDimensionalNeumannPolya
