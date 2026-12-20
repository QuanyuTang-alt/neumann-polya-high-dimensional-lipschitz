module

public import HighDimensionalNeumannPolya.OriginalPolynomialHaarMixing
public import HighDimensionalNeumannPolya.OriginalSmoothRelativeTrace

/-!
The original smooth functional in each actual orthogonal frame is the
retained functional on the genuinely rotated domain. Its polynomial
specialization is exactly the original frame word family. One dimension
threshold works for every polynomial approximation tolerance, so the
actual smooth frame functional is almost everywhere strongly measurable.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Polynomial NNReal ENNReal ContDiff Topology

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def originalSmoothFrameRelativeTrace (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) (f : ℝ → ℝ) (κ : ℝ) (U : OrthogonalFrame d) : ℂ :=
  let Ω' := orthogonalDomain (frameIsometry U).symm Ω
  originalTestRelativeTrace Ω'
    (fixedLowXDampedNumerator Ω' ε a ha δ t l R hδ hδt hl hR r hr τ hτ)
    (fixedLowXClassicalValue ε a t l R r) f κ

theorem originalSmoothFrameRelativeTrace_polynomial (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) (q : ℝ[X]) (hq₀ : q.coeff 0 = 0)
    (hq₁ : q.coeff 1 = 0) (κ : ℝ) (U : OrthogonalFrame d) :
    originalSmoothFrameRelativeTrace Ω ε ha hδ hδt hl hR r hr τ hτ q.eval κ U =
      retainedGFrameFamilyRelativeTrace Ω ε ha hδ hδt hl hR r hr 0 0 τ hτ
        (originalPolynomialWordFamily q κ) U := by
  let Ω' := orthogonalDomain (frameIsometry U).symm Ω
  have hf : volume (Ω' : Set (Point d)) < (⊤ : ℝ≥0∞) := by
    rw [orthogonalDomain_volume]
    exact hfinite
  rw [retainedGFrameFamilyRelativeTrace_eq_rotated Ω hfinite ε ha hδ hδt hl hR r hr
    0 0 τ hτ (originalPolynomialWordFamily q κ) (originalPolynomialWordFamily_length q κ) U,
    retainedGPhysicalFamilyRelativeTrace_zero]
  exact fixedLowXDampedNumerator_originalPolynomial_relativeTrace_family Ω' hf
    ε ha hδ hδt hl hR r hr τ hτ q hq₀ hq₁ κ

theorem originalSmoothFrameRelativeTrace_polynomial_error (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) {f : ℝ → ℝ} (hf : Continuous f) (hf₀ : f 0 = 0)
    (q : ℝ[X]) (hq₀ : q.coeff 0 = 0) (hq₁ : q.coeff 1 = 0) (κ : ℝ)
    (U : OrthogonalFrame d) {C : ℝ}
    (herr : let Ω' := orthogonalDomain (frameIsometry U).symm Ω
      let A := fixedLowXDampedNumerator Ω' ε a ha δ t l R hδ hδt hl hR r hr τ hτ
      IsTraceClass (originalPolynomialOperatorDifference A f q κ) ∧
        ‖originalPolynomialRelativeDifference Ω' A (fixedLowXClassicalValue ε a t l R r)
          f q κ‖ ≤ C) :
    ‖originalSmoothFrameRelativeTrace Ω ε ha hδ hδt hl hR r hr τ hτ q.eval κ U -
      originalSmoothFrameRelativeTrace Ω ε ha hδ hδt hl hR r hr τ hτ f κ U‖ ≤ C := by
  let Ω' := orthogonalDomain (frameIsometry U).symm Ω
  have hfinite' : volume (Ω' : Set (Point d)) < (⊤ : ℝ≥0∞) := by
    rw [orthogonalDomain_volume]
    exact hfinite
  let A := fixedLowXDampedNumerator Ω' ε a ha δ t l R hδ hδt hl hR r hr τ hτ
  have htq := (fixedLowXDampedNumerator_originalPolynomial_trace_paths Ω' hfinite'
    ε ha hδ hδt hl hR r hr τ hτ q hq₀ hq₁ κ).1
  have htf := originalSmooth_isTraceClass_of_polynomial A f q κ htq herr.1
  change ‖originalTestRelativeTrace Ω' A _ q.eval κ -
    originalTestRelativeTrace Ω' A _ f κ‖ ≤ C
  rw [originalTestRelativeTrace_polynomial_sub Ω' A _ f q κ htq htf
    (fixedLowXClassical_originalTest_integrable ε ha (hδ.trans_le hδt) hl r hr
      q.continuous ((q.coeff_zero_eq_eval_zero).symm.trans hq₀) κ)
    (fixedLowXClassical_originalTest_integrable ε ha (hδ.trans_le hδt) hl r hr hf hf₀ κ)]
  exact herr.2

theorem exists_originalSmoothFrame_polynomial_approximation {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf₀ : f 0 = 0) (hf₁ : deriv f 0 = 0)
    (ε : ℝ≥0) {a δ T R : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hT : 0 ≤ T) (hR : 0 ≤ R) (τ : ℝ≥0) (hτ : 0 < τ) :
    ∃ d₀ : ℕ, ∀ η : ℝ, 0 < η → ∃ q : ℝ[X],
      q.coeff 0 = 0 ∧ q.coeff 1 = 0 ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞), 0 < volume (Ω : Set (Point d)) →
          ∀ κ : ℝ, δ ≤ κ → ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
            ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 → ∀ r : Point d,
              ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
                ∀ U : OrthogonalFrame d,
                  ‖originalSmoothFrameRelativeTrace Ω ε ha hδ hδt hl hR r hr τ hτ q.eval κ U -
                    originalSmoothFrameRelativeTrace Ω ε ha hδ hδt hl hR r hr τ hτ f κ U‖ ≤
                      η * relativeHeatMass Ω hfinite := by
  obtain ⟨D, hD⟩ := exists_commonOriginalPolynomial_relativeTrace_approximation hf ε ha hδ hT hR
    (rawRetainedRootProfile ha R) (rawRetainedXRootProfile ha R)
    (rawRetainedSquareProfile ha R) τ hτ
  refine ⟨D, ?_⟩
  intro η hη
  obtain ⟨q, hqjets, hq⟩ := hD η hη
  have hqzero := originalPolynomial_zeroCoefficients_of_jets q hf₀ hf₁ hqjets
  refine ⟨q, hqzero.1, hqzero.2, ?_⟩
  intro d hd Ω hfinite hpos κ hκ t hδt htT l hl hl2 r hr U
  let Ω' := orthogonalDomain (frameIsometry U).symm Ω
  have hf' : volume (Ω' : Set (Point d)) < (⊤ : ℝ≥0∞) := by
    rw [orthogonalDomain_volume]
    exact hfinite
  have hp' : 0 < volume (Ω' : Set (Point d)) := by
    rw [orthogonalDomain_volume]
    exact hpos
  have herr := (hq d hd Ω' hf' hp').1 κ hκ t hδt htT l hl hl2 r hr
  rw [relativeHeatMass_orthogonalDomain (frameIsometry U).symm Ω hfinite hf'] at herr
  exact originalSmoothFrameRelativeTrace_polynomial_error Ω hfinite ε ha hδ hδt hl hR r hr
    τ hτ hf.continuous hf₀ q hqzero.1 hqzero.2 κ U herr

theorem uniform_originalSmoothFrame_aestronglyMeasurable {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf₀ : f 0 = 0) (hf₁ : deriv f 0 = 0)
    (ε : ℝ≥0) {a δ T R : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hT : 0 ≤ T) (hR : 0 ≤ R) (τ : ℝ≥0) (hτ : 0 < τ) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ _hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞), 0 < volume (Ω : Set (Point d)) →
        ∀ κ : ℝ, δ ≤ κ → ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
          ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 → ∀ r : Point d,
            ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
              AEStronglyMeasurable
                (originalSmoothFrameRelativeTrace Ω ε ha hδ hδt hl hR r hr τ hτ f κ)
                (frameAverage d) := by
  obtain ⟨D, hD⟩ := exists_originalSmoothFrame_polynomial_approximation hf hf₀ hf₁
    ε ha hδ hT hR τ hτ
  have hex (n : ℕ) : ∃ q : ℝ[X], q.coeff 0 = 0 ∧ q.coeff 1 = 0 ∧
      ∀ d : ℕ, D ≤ d → ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞), 0 < volume (Ω : Set (Point d)) →
          ∀ κ : ℝ, δ ≤ κ → ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
            ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 → ∀ r : Point d,
              ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
                ∀ U : OrthogonalFrame d,
                  ‖originalSmoothFrameRelativeTrace Ω ε ha hδ hδt hl hR r hr τ hτ q.eval κ U -
                    originalSmoothFrameRelativeTrace Ω ε ha hδ hδt hl hR r hr τ hτ f κ U‖ ≤
                      (1 / ((n : ℝ) + 1)) * relativeHeatMass Ω hfinite :=
    hD _ (by positivity)
  choose q hq₀ hq₁ hq using hex
  refine ⟨D, ?_⟩
  intro d hd Ω hfinite hpos κ hκ t hδt htT l hl hl2 r hr
  apply aestronglyMeasurable_of_tendsto_ae (Filter.atTop : Filter ℕ)
    (f := fun n => originalSmoothFrameRelativeTrace Ω ε ha hδ hδt hl hR r hr τ hτ
      (q n).eval κ)
  · intro n
    have he : originalSmoothFrameRelativeTrace Ω ε ha hδ hδt hl hR r hr τ hτ (q n).eval κ =
        retainedGFrameFamilyRelativeTrace Ω ε ha hδ hδt hl hR r hr 0 0 τ hτ
          (originalPolynomialWordFamily (q n) κ) := by
      funext U
      exact originalSmoothFrameRelativeTrace_polynomial Ω hfinite ε ha hδ hδt hl hR r hr
        τ hτ (q n) (hq₀ n) (hq₁ n) κ U
    rw [he]
    exact retainedGFrameFamilyRelativeTrace_aestronglyMeasurable Ω hfinite ε ha hδ hδt hl hR
      r hr 0 0 τ hτ _ (originalPolynomialWordFamily_length (q n) κ)
  · apply Filter.Eventually.of_forall
    intro U
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hupper : Filter.Tendsto
        (fun n : ℕ => (1 / ((n : ℝ) + 1)) * relativeHeatMass Ω hfinite)
        Filter.atTop (𝓝 0) := by
      simpa only [zero_mul] using
        tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (relativeHeatMass Ω hfinite)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun n => norm_nonneg _) (fun n => hq n d hd Ω hfinite hpos κ hκ t hδt htT l hl hl2 r hr U)

end HighDimensionalNeumannPolya
