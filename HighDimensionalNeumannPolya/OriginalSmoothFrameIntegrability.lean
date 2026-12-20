module

public import HighDimensionalNeumannPolya.OriginalSmoothFrameIdentification
public import HighDimensionalNeumannPolya.OrthogonalMultiplierContinuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

/-!
The original untruncated frame numerator is continuous in operator norm.
Continuous functional calculus and the genuine trace-class theorem give
measurability of its original relative trace. Its uniform heat-mass bound
then proves Haar integrability without a radial cutoff.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff Topology InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem continuous_originalUntruncatedFrameNumerator (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a t l : ℝ} (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (τ : ℝ≥0) (hτ : 0 < τ) :
    Continuous (originalUntruncatedFrameNumerator Ω ε ha ht hl r hr τ hτ) := by
  have hW (z : FixedProductPowers) : Continuous (fun U : OrthogonalFrame d =>
      ((fixedProductWordSymbol ε a ha t l ht hl r hr z).orthogonalPullback
        (frameIsometry U)).operator volume : OrthogonalFrame d →
          (FreeL2 d →L[ℂ] FreeL2 d)) := by
    apply continuous_orthogonalMultiplier _
      (Complex.continuous_ofReal.comp (contDiff_physicalRealSymbol
        (contDiff_physicalFixedProduct ε ha ht hl r hr z.m z.n z.j)).continuous)
      (frozenFrequencyRadius ε ((d : ℝ) / 2) t)
    intro ξ hξ
    exact supportedPolynomialBoundedSymbol_supported
      (contDiff_physicalFixedProduct ε ha ht hl r hr z.m z.n z.j)
      (physicalFixedProduct_supported ε ha t l r z.m z.n z.j) ξ
      (by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hξ)
  let W : FixedProductPowers → OrthogonalFrame d → (FreeL2 d →L[ℂ] FreeL2 d) :=
    fun z U => ((fixedProductWordSymbol ε a ha t l ht hl r hr z).orthogonalPullback
      (frameIsometry U)).operator volume
  have hu : Continuous (W fixedLowXRootPowers) := hW _
  have hv : Continuous (W fixedLowXXRootPowers) := hW _
  have hk : Continuous (W fixedLowXSquarePowers) := hW _
  have hP : Continuous (fun _ : OrthogonalFrame d => positionProjection Ω) := continuous_const
  have hS : Continuous (fun _ : OrthogonalFrame d => dampedPositionOperator Ω τ hτ) := continuous_const
  change Continuous (fun U => W fixedLowXXRootPowers U * positionProjection Ω * W fixedLowXRootPowers U +
    W fixedLowXRootPowers U * positionProjection Ω * W fixedLowXXRootPowers U -
    W fixedLowXRootPowers U * positionProjection Ω * W fixedLowXSquarePowers U *
      positionProjection Ω * W fixedLowXRootPowers U +
    W fixedLowXRootPowers U * dampedPositionOperator Ω τ hτ * W fixedLowXRootPowers U)
  exact ((((hv.mul hP).mul hu).add ((hu.mul hP).mul hv)).sub
    ((((hu.mul hP).mul hk).mul hP).mul hu)).add ((hu.mul hS).mul hu)

theorem originalUntruncatedFrameNumerator_selfAdjoint (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a t l : ℝ} (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) (U : OrthogonalFrame d) :
    IsSelfAdjoint (originalUntruncatedFrameNumerator Ω ε ha ht hl r hr τ hτ U) := by
  rw [originalUntruncatedFrameNumerator_covariance, ← orthogonalPullbackEquiv_conjugate]
  exact IsSelfAdjoint.map _
    (fixedDampedNumerator_selfAdjoint _ ε ha ht hl r hr τ hτ)

theorem originalUntruncatedSmoothFrameRelativeTrace_aestronglyMeasurable
    (Ω : Opens (Point d)) (ε : ℝ≥0) {a t l : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) {f : ℝ → ℝ} (hf : Continuous f)
    (hclass : ∀ U : OrthogonalFrame d,
      IsTraceClass (cfc (fun z : ℂ => (rescaledRealTest f 1 z.re : ℂ))
        (fixedDampedNumerator (orthogonalDomain (frameIsometry U).symm Ω)
          ε a ha t l ht hl r hr τ hτ))) :
    AEStronglyMeasurable (originalUntruncatedSmoothFrameRelativeTrace Ω ε ha ht hl r hr τ hτ f)
      (frameAverage d) := by
  let A := originalUntruncatedFrameNumerator Ω ε ha ht hl r hr τ hτ
  let F := fun z : ℂ => (rescaledRealTest f 1 z.re : ℂ)
  have hF : Continuous F :=
    Complex.continuous_ofReal.comp (hf.comp (Complex.continuous_re.div_const _))
  have hc : Continuous (fun U : OrthogonalFrame d => cfc F (A U)) := by
    exact Continuous.cfc_of_mem_nhdsSet (s := Set.univ) F (by simp)
      (continuous_originalUntruncatedFrameNumerator Ω ε ha ht hl r hr τ hτ)
      (fun U => (originalUntruncatedFrameNumerator_selfAdjoint Ω ε ha ht hl r hr τ hτ U).isStarNormal)
      hF.continuousOn
  have hw : WeaklyMeasurableOperators (fun U => cfc F (A U)) := by
    intro u v
    exact (continuous_const.inner (hc.clm_apply continuous_const)).measurable
  have hTC (U : OrthogonalFrame d) : IsTraceClass (cfc F (A U)) := by
    dsimp only [A]
    rw [originalUntruncatedFrameNumerator_covariance, cfc_orthogonal_conjugate _
      _ (fixedDampedNumerator_selfAdjoint _ ε ha ht hl r hr τ hτ) hF]
    exact (operatorTrace_orthogonal_conjugate _ _ (hclass U)).1
  have hm := hw.trace (frameAverage d) (Filter.Eventually.of_forall hTC)
  have he : originalUntruncatedSmoothFrameRelativeTrace Ω ε ha ht hl r hr τ hτ f =
      fun U => operatorTrace (cfc F (A U)) -
        (domainVolume (Ω : Set (Point d)) : ℂ) *
          ∫ ξ, (rescaledRealTest f 1 (fixedClassicalValue ε a t l r ξ) : ℂ) := by
    funext U
    rw [originalUntruncatedSmoothFrameRelativeTrace_eq_direct Ω ε ha ht hl r hr τ hτ hf U (hclass U)]
    unfold originalTestRelativeTrace
    rw [(frameIsometry U).measurePreserving.integral_comp
      (frameIsometry U).toHomeomorph.measurableEmbedding
      (fun ξ : Point d => (rescaledRealTest f 1 (fixedClassicalValue ε a t l r ξ) : ℂ))]
  rw [he]
  exact hm.sub aestronglyMeasurable_const

theorem uniform_originalUntruncatedSmoothFrame_integrable {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf₁ : deriv f 0 = 0) (hf₂ : deriv (deriv f) 0 = 0)
    (ε : ℝ≥0) {a δ T : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδT : δ ≤ T)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    ∃ K : ℝ, ∃ d₀ : ℕ, 0 ≤ K ∧ ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞), 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
          ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
            let original := originalUntruncatedSmoothFrameRelativeTrace Ω ε ha (hδ.trans_le hδt)
              hl r hr τ hτ f
            Integrable original (frameAverage d) ∧
              ∀ U : OrthogonalFrame d, ‖original U‖ ≤ K * relativeHeatMass Ω hfinite := by
  have hF := contDiff_complexifiedRealTest hf
  have hcF := hasCompactSupport_deriv_complexifiedRealTest (contDiff_infty_iff_deriv.mp hf).1 hcomp
  have hz := complexifiedRealTest_zero_jets hf hf₀ hf₁ hf₂
  obtain ⟨K, D, hK, hD⟩ := uniform_fixedDampedNumerator_relative_trace hF hcF
    hz.1 hz.2.1 hz.2.2 ε ha hδ hδT τ hτ
  refine ⟨K, D, hK, ?_⟩
  intro d hd Ω hfinite hpos t hδt htT l hl hl2 r hr
  have hrot (U : OrthogonalFrame d) :=
    hD d hd (orthogonalDomain (frameIsometry U).symm Ω)
      (by rw [orthogonalDomain_volume]; exact hfinite)
      (by rw [orthogonalDomain_volume]; exact hpos) t hδt htT l hl hl2 r hr
  have hclass (U : OrthogonalFrame d) : IsTraceClass
      (cfc (fun z : ℂ => (rescaledRealTest f 1 z.re : ℂ))
        (fixedDampedNumerator (orthogonalDomain (frameIsometry U).symm Ω) ε a ha t l
          (hδ.trans_le hδt) hl r hr τ hτ)) := by
    simpa only [complexifiedRealTest, rescaledRealTest, one_pow, div_one] using (hrot U).1
  have hm := originalUntruncatedSmoothFrameRelativeTrace_aestronglyMeasurable Ω ε ha
    (hδ.trans_le hδt) hl r hr τ hτ hf.continuous hclass
  have hn (U : OrthogonalFrame d) :
      ‖originalUntruncatedSmoothFrameRelativeTrace Ω ε ha (hδ.trans_le hδt) hl r hr τ hτ f U‖ ≤
        K * relativeHeatMass Ω hfinite := by
    rw [originalUntruncatedSmoothFrameRelativeTrace_eq_fixed]
    have h := (hrot U).2
    rw [relativeHeatMass_orthogonalDomain (frameIsometry U).symm Ω hfinite] at h
    exact h
  exact ⟨(integrable_const (K * relativeHeatMass Ω hfinite)).mono' hm
    (Filter.Eventually.of_forall hn), hn⟩

end HighDimensionalNeumannPolya
