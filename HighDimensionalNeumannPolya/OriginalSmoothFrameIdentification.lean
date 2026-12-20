module

public import HighDimensionalNeumannPolya.OriginalSmoothFrameCutoffs
public import HighDimensionalNeumannPolya.OrthogonalFunctionalCalculus

/-!
The rotated-domain smooth functional equals the literal three-weight
numerator in the original fixed domain, with every momentum coefficient
pulled back by the actual frame. This is continuous functional calculus
covariance, rather than an identification of polynomial traces alone.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def originalRetainedFrameNumerator (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) (U : OrthogonalFrame d) : FreeL2 d →L[ℂ] FreeL2 d :=
  let w := fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr
  orthogonalThreeWeightNumerator Ω (frameIsometry U) τ hτ
    (w fixedLowXRootPowers) (w fixedLowXXRootPowers) (w fixedLowXSquarePowers)

def originalUntruncatedFrameNumerator (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a t l : ℝ} (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) (U : OrthogonalFrame d) : FreeL2 d →L[ℂ] FreeL2 d :=
  let w := fixedProductWordSymbol ε a ha t l ht hl r hr
  orthogonalThreeWeightNumerator Ω (frameIsometry U) τ hτ
    (w fixedLowXRootPowers) (w fixedLowXXRootPowers) (w fixedLowXSquarePowers)

theorem originalRetainedFrameNumerator_covariance (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) (U : OrthogonalFrame d) :
    originalRetainedFrameNumerator Ω ε ha hδ hδt hl hR r hr τ hτ U =
      orthogonalPullback (frameIsometry U) *
        fixedLowXDampedNumerator (orthogonalDomain (frameIsometry U).symm Ω)
          ε a ha δ t l R hδ hδt hl hR r hr τ hτ *
        orthogonalPullback (frameIsometry U).symm := by
  have h := orthogonalThreeWeightNumerator_covariance
    (orthogonalDomain (frameIsometry U).symm Ω) (frameIsometry U) τ hτ
    (fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr fixedLowXRootPowers)
    (fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr fixedLowXXRootPowers)
    (fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr fixedLowXSquarePowers)
  rw [orthogonalDomain_inverse] at h
  exact h

theorem originalUntruncatedFrameNumerator_covariance (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a t l : ℝ} (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) (U : OrthogonalFrame d) :
    originalUntruncatedFrameNumerator Ω ε ha ht hl r hr τ hτ U =
      orthogonalPullback (frameIsometry U) *
        fixedDampedNumerator (orthogonalDomain (frameIsometry U).symm Ω)
          ε a ha t l ht hl r hr τ hτ *
        orthogonalPullback (frameIsometry U).symm := by
  have h := orthogonalThreeWeightNumerator_covariance
    (orthogonalDomain (frameIsometry U).symm Ω) (frameIsometry U) τ hτ
    (fixedProductWordSymbol ε a ha t l ht hl r hr fixedLowXRootPowers)
    (fixedProductWordSymbol ε a ha t l ht hl r hr fixedLowXXRootPowers)
    (fixedProductWordSymbol ε a ha t l ht hl r hr fixedLowXSquarePowers)
  rw [orthogonalDomain_inverse] at h
  exact h

theorem originalSmoothFrameRelativeTrace_eq_direct (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) {f : ℝ → ℝ} (hf : Continuous f) (κ : ℝ)
    (U : OrthogonalFrame d)
    (ht : IsTraceClass (cfc (fun z : ℂ => (rescaledRealTest f κ z.re : ℂ))
      (fixedLowXDampedNumerator (orthogonalDomain (frameIsometry U).symm Ω)
        ε a ha δ t l R hδ hδt hl hR r hr τ hτ))) :
    originalSmoothFrameRelativeTrace Ω ε ha hδ hδt hl hR r hr τ hτ f κ U =
      originalTestRelativeTrace Ω (originalRetainedFrameNumerator Ω ε ha hδ hδt hl hR r hr τ hτ U)
        (fun ξ => fixedLowXClassicalValue ε a t l R r (frameIsometry U ξ)) f κ := by
  have h := originalTestRelativeTrace_orthogonal_invariant (frameIsometry U)
    (orthogonalDomain (frameIsometry U).symm Ω) _
    (fixedLowXDampedNumerator_selfAdjoint _ ε ha hδ hδt hl hR r hr τ hτ)
    (fixedLowXClassicalValue ε a t l R r) hf κ ht
  rw [orthogonalDomain_inverse, ← originalRetainedFrameNumerator_covariance] at h
  exact h.symm

theorem originalUntruncatedSmoothFrameRelativeTrace_eq_direct
    (Ω : Opens (Point d)) (ε : ℝ≥0) {a t l : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) {f : ℝ → ℝ} (hf : Continuous f) (U : OrthogonalFrame d)
    (hclass : IsTraceClass (cfc (fun z : ℂ => (rescaledRealTest f 1 z.re : ℂ))
      (fixedDampedNumerator (orthogonalDomain (frameIsometry U).symm Ω)
        ε a ha t l ht hl r hr τ hτ))) :
    originalUntruncatedSmoothFrameRelativeTrace Ω ε ha ht hl r hr τ hτ f U =
      originalTestRelativeTrace Ω (originalUntruncatedFrameNumerator Ω ε ha ht hl r hr τ hτ U)
        (fun ξ => fixedClassicalValue ε a t l r (frameIsometry U ξ)) f 1 := by
  have h := originalTestRelativeTrace_orthogonal_invariant (frameIsometry U)
    (orthogonalDomain (frameIsometry U).symm Ω) _
    (fixedDampedNumerator_selfAdjoint _ ε ha ht hl r hr τ hτ)
    (fixedClassicalValue ε a t l r) hf 1 hclass
  rw [orthogonalDomain_inverse, ← originalUntruncatedFrameNumerator_covariance] at h
  exact h.symm

end HighDimensionalNeumannPolya
