module

public import HighDimensionalNeumannPolya.ConvexDensitySlice
public import HighDimensionalNeumannPolya.UnitVolumeChart

/-! Fubini reduction for a strip estimate with a local sign region.
The interval may be chosen independently on every nonempty slice. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff
namespace HighDimensionalNeumannPolya

variable {P Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace P] [BorelSpace P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z] [BorelSpace Z]

theorem affine_strip_localization
    (μ : Measure P) (ν : Measure Z) [SFinite ν]
    [IsFiniteMeasureOnCompacts (ν.prod (volume : Measure ℝ))]
    {ρ : P → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (e : (Z × ℝ) ≃L[ℝ] P) (he : MeasurePreserving e (ν.prod volume) μ)
    {Q : Set P} (ho : IsOpen Q) (hv : Convex ℝ Q) (hs : tsupport ρ ⊆ Q)
    {κ h B : ℝ} (hκ : 0 < κ) (hh : 0 < h) (hB : 0 ≤ B) (q : ℕ)
    {F : P → ℂ} (hi : Integrable F μ) (hz : ∀ p, ρ p = 0 → F p = 0)
    (hline : ∀ (t : Z) (l r : ℝ), l ≤ r →
      l ∉ tsupport (fun s : ℝ => ρ (e (t,s))) → r ∉ tsupport (fun s : ℝ => ρ (e (t,s))) →
      (∀ s ∈ Icc l r, e (t,s) ∈ Q) →
      ‖∫ s in Icc l r, F (e (t,s))‖ ≤ B * ((κ * h)⁻¹ ^ q *
        scaledDensityDerivativeCost (fun s : ℝ => ρ (e (t,s))) 2 h)) :
    ‖∫ p, F p ∂μ‖ ≤ B * parameterDirectionalDensityCost μ ρ (e (0,1)) κ h q := by
  have hi' : Integrable (F ∘ e) (ν.prod volume) := he.integrable_comp_of_integrable hi
  have hcost := integrable_affine_line_scaledDensityDerivativeCost ν
    (hρ.comp e.contDiff) (hc.comp_homeomorph e.toHomeomorph) h
  rw [← integral_scaledDensityDerivativeCost_directional_chart μ ν hρ hc e he,
    ← integral_const_mul, ← he.integral_comp e.toHomeomorph.measurableEmbedding F]
  change ‖∫ p, (F ∘ e) p ∂ν.prod volume‖ ≤ _
  rw [integral_prod _ hi']
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono hi'.integral_prod_left.norm ((hcost.const_mul _).const_mul B) ?_)
  intro t
  change ‖∫ s : ℝ, F (e (t,s))‖ ≤ B * ((κ * h)⁻¹ ^ q *
    scaledDensityDerivativeCost (fun s : ℝ => ρ (e (t,s))) 2 h)
  by_cases hne : (tsupport (fun s : ℝ => ρ (e (t,s)))).Nonempty
  · obtain ⟨l,r,hlr,hsub,hmem⟩ := convex_density_slice e ho hv hc hs t hne
    have heq : (∫ s in Icc l r, F (e (t,s))) = ∫ s : ℝ, F (e (t,s)) := by
      apply setIntegral_eq_integral_of_ae_compl_eq_zero
      exact Eventually.of_forall fun s h => hz _ (by
        by_contra hn
        exact h (Ioo_subset_Icc_self (hsub (subset_tsupport _ hn))))
    rw [← heq]
    exact hline t l r hlr (fun h => (lt_irrefl l) (hsub h).1)
      (fun h => (lt_irrefl r) (hsub h).2) hmem
  · have heq (s : ℝ) : F (e (t,s)) = 0 :=
      hz _ (by by_contra hn; exact hne ⟨s, subset_tsupport _ hn⟩)
    simp only [heq, integral_zero, norm_zero]
    exact mul_nonneg hB (mul_nonneg (by positivity)
      (scaledDensityDerivativeCost_nonneg _ _ hh.le))

end HighDimensionalNeumannPolya
