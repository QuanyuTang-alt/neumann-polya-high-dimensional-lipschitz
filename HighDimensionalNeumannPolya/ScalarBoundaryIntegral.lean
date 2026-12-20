module

public import HighDimensionalNeumannPolya.OriginalScalarBoundary
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
Dominated passage to the classical boundary count. The dominator is pi
on the fixed compact frequency support and zero elsewhere. Both literal
families satisfy this domination, and their equality exceptions have
already been removed by active-parameter averaging.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem compactScalarLog_im_integral_tendsto {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {ν : ι → Point d → ℂ} {x : Point d → ℝ}
    {K : Set (Point d)} (hK : IsCompact K) {Λ : ℝ}
    (hν : ∀ i, Measurable (ν i)) (hsupp : ∀ i ξ, ξ ∉ K → ν i ξ = 0)
    (hlim : ∀ᵐ ξ : Point d ∂volume,
      Tendsto (fun i => (Complex.log (1 - (Λ⁻¹ : ℂ) * ν i ξ)).im) l
        (𝓝 (Real.pi * scalarBoundaryCount (x ξ) Λ))) :
    Tendsto (fun i => ∫ ξ, (Complex.log (1 - (Λ⁻¹ : ℂ) * ν i ξ)).im) l
      (𝓝 (Real.pi * ∫ ξ, scalarBoundaryCount (x ξ) Λ)) := by
  have hb : Integrable (K.indicator (fun _ : Point d => Real.pi)) := by
    exact (integrable_indicator_iff hK.measurableSet).mpr
      (integrableOn_const hK.measure_lt_top.ne)
  have hF : ∀ i, AEStronglyMeasurable
      (fun ξ => (Complex.log (1 - (Λ⁻¹ : ℂ) * ν i ξ)).im) := by
    intro i
    exact (Complex.continuous_im.measurable.comp (Complex.measurable_log.comp
      (measurable_const.sub (measurable_const.mul (hν i))))).aestronglyMeasurable
  have hbound : ∀ i, ∀ᵐ ξ : Point d ∂volume,
      ‖(Complex.log (1 - (Λ⁻¹ : ℂ) * ν i ξ)).im‖ ≤
        K.indicator (fun _ : Point d => Real.pi) ξ := by
    intro i
    exact Filter.Eventually.of_forall fun ξ => by
      by_cases hξ : ξ ∈ K
      · rw [Set.indicator_of_mem hξ, Real.norm_eq_abs]
        exact abs_principalLog_im_le_pi _
      · simp only [hsupp i ξ hξ, mul_zero, sub_zero, Complex.log_one,
          Complex.zero_im, norm_zero, Set.indicator_of_notMem hξ, le_refl]
  have hh := tendsto_integral_filter_of_dominated_convergence
    (K.indicator (fun _ : Point d => Real.pi))
    (Filter.Eventually.of_forall hF) (Filter.Eventually.of_forall hbound) hb hlim
  simpa only [integral_const_mul] using hh

theorem ordinarySignedScalarAnalyticFamily_measurable (ε : ℝ≥0)
    {a : ℝ} (ha : 0 < a) (t l : ℝ) (r : Point d) (j : Fin d) (σ : ℝ)
    {b : Point d → ℝ} (hb : Continuous b) (z : ℂ) :
    Measurable (ordinarySignedScalarAnalyticFamily ε a t l r j σ b z) := by
  exact (continuous_signedScalarAnalyticNumerator ε ha t hb).measurable.div
    ((continuous_ordinaryFrozenDenominator_joint ε t l r j σ).comp
      (continuous_const.prodMk continuous_id)).measurable

theorem centralSignedScalarAnalyticFamily_measurable (ε : ℝ≥0)
    {a : ℝ} (ha : 0 < a) (t : ℝ) (r : Point d)
    {b : Point d → ℝ} (hb : Continuous b) (z : ℂ) :
    Measurable (centralSignedScalarAnalyticFamily ε a t r b z) := by
  exact (continuous_signedScalarAnalyticNumerator ε ha t hb).measurable.div
    ((continuous_centralFrozenDenominator_joint ε t r).comp
      (continuous_const.prodMk continuous_id)).measurable

theorem ordinarySignedScalarAnalyticFamily_im_integral_boundary (ε : ℝ≥0)
    {a δ t l s σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    {b : Point d → ℝ} (hb : Continuous b)
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0)
    (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j)
    (hne : ∀ᵐ ξ : Point d ∂volume, ordinaryScalarBoundaryValue ε a t l r j σ b s ξ ≠ Λ) :
    Tendsto (fun u : ℝ => ∫ ξ, (Complex.log (1 - (Λ⁻¹ : ℂ) *
      ordinarySignedScalarAnalyticFamily ε a t l r j σ b ((s : ℂ) + Complex.I * u) ξ)).im)
      (𝓝[>] 0)
      (𝓝 (Real.pi * ∫ ξ, scalarBoundaryCount (ordinaryScalarBoundaryValue ε a t l r j σ b s ξ) Λ)) := by
  apply compactScalarLog_im_integral_tendsto
    (isCompact_closedBall (0 : Point d) (frozenFrequencyRadius ε ((d : ℝ) / 2) t))
    (fun u => ordinarySignedScalarAnalyticFamily_measurable ε ha t l r j σ hb _)
  · intro u ξ hξ
    unfold ordinarySignedScalarAnalyticFamily signedScalarAnalyticFamily
    rw [signedScalarAnalyticNumerator_compact_support ε a t hsource ξ hξ, zero_div]
  · filter_upwards [hne] with ξ hξ
    exact ordinarySignedScalarAnalyticFamily_log_boundary ε a hδ hδt hl hΛ hε hεδ
      r hr j hσ hs b hang ξ hξ

theorem centralSignedScalarAnalyticFamily_im_integral_boundary (ε : ℝ≥0)
    {a t s Λ : ℝ} (ha : 0 < a) (ht : 0 < t) (hs : 0 ≤ s) (hΛ : 0 < Λ)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    {b : Point d → ℝ} (hb : Continuous b)
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0)
    (hne : ∀ᵐ ξ : Point d ∂volume, centralScalarBoundaryValue ε a t r b s ξ ≠ Λ) :
    Tendsto (fun u : ℝ => ∫ ξ, (Complex.log (1 - (Λ⁻¹ : ℂ) *
      centralSignedScalarAnalyticFamily ε a t r b ((s : ℂ) + Complex.I * u) ξ)).im)
      (𝓝[>] 0)
      (𝓝 (Real.pi * ∫ ξ, scalarBoundaryCount (centralScalarBoundaryValue ε a t r b s ξ) Λ)) := by
  apply compactScalarLog_im_integral_tendsto
    (isCompact_closedBall (0 : Point d) (frozenFrequencyRadius ε ((d : ℝ) / 2) t))
    (fun u => centralSignedScalarAnalyticFamily_measurable ε ha t r hb _)
  · intro u ξ hξ
    unfold centralSignedScalarAnalyticFamily signedScalarAnalyticFamily
    rw [signedScalarAnalyticNumerator_compact_support ε a t hsource ξ hξ, zero_div]
  · filter_upwards [hne] with ξ hξ
    exact centralSignedScalarAnalyticFamily_log_boundary ε a ht hs hΛ r hr b ξ hξ

theorem ordinarySignedScalarAnalyticFamily_ae_im_integral_boundary (ε : ℝ≥0)
    {a δ t l σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) {b : Point d → ℝ} (hb : Continuous b)
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0)
    (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j) :
    ∀ᵐ s : ℝ ∂volume, |s| ≤ ε * decayWeight j.val →
      Tendsto (fun u : ℝ => ∫ ξ, (Complex.log (1 - (Λ⁻¹ : ℂ) *
        ordinarySignedScalarAnalyticFamily ε a t l r j σ b ((s : ℂ) + Complex.I * u) ξ)).im)
        (𝓝[>] 0)
        (𝓝 (Real.pi * ∫ ξ, scalarBoundaryCount (ordinaryScalarBoundaryValue ε a t l r j σ b s ξ) Λ)) := by
  filter_upwards [ordinarySignedScalarAnalyticFamily_ae_level_ne ε ha t l r j σ hb hΛ.ne'] with s hs
  intro hsbound
  apply ordinarySignedScalarAnalyticFamily_im_integral_boundary ε ha hδ hδt hl hΛ hε hεδ
    r hr j hσ hsbound hb hsource hang
  filter_upwards [hs] with ξ hξ
  rwa [ordinarySignedScalarAnalyticFamily_real, Ne, Complex.ofReal_inj] at hξ

theorem centralSignedScalarAnalyticFamily_ae_im_integral_boundary (ε : ℝ≥0) (hd : 0 < d)
    {a t Λ : ℝ} (ha : 0 < a) (ht : 0 < t) (hΛ : 0 < Λ)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    {b : Point d → ℝ} (hb : Continuous b)
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0)
    (hang : ∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5) :
    ∀ᵐ s : ℝ ∂volume, 0 ≤ s →
      Tendsto (fun u : ℝ => ∫ ξ, (Complex.log (1 - (Λ⁻¹ : ℂ) *
        centralSignedScalarAnalyticFamily ε a t r b ((s : ℂ) + Complex.I * u) ξ)).im)
        (𝓝[>] 0)
        (𝓝 (Real.pi * ∫ ξ, scalarBoundaryCount (centralScalarBoundaryValue ε a t r b s ξ) Λ)) := by
  filter_upwards [centralSignedScalarAnalyticFamily_ae_level_ne ε hd ha t r hb hang hΛ.ne'] with s hs
  intro hsnonneg
  apply centralSignedScalarAnalyticFamily_im_integral_boundary ε ha ht hsnonneg hΛ r hr hb hsource
  filter_upwards [hs] with ξ hξ
  rwa [centralSignedScalarAnalyticFamily_real, Ne, Complex.ofReal_inj] at hξ

end HighDimensionalNeumannPolya
