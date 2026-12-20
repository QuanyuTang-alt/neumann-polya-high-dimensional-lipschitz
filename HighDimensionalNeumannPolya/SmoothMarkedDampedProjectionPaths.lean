module

public import HighDimensionalNeumannPolya.SmoothMarkedDampedEndpoints

/-!
An actual small marked damped endpoint against an arbitrary unmarked
projection path. The free endpoint contains the original product of
profiles, so all constants remain independent of the smooth mark.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem CompactRadialProfile.withEndpoint_markedBy_profile (us : List CompactRadialProfile)
    (z : CompactRadialProfile) (g : ℝ → ℝ) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g)
    (v s : ℝ) :
    (CompactRadialProfile.withEndpoint us (z.markedBy g hg v)).profile s =
      ((CompactRadialProfile.withEndpoint us z).markedBy g hg v).profile s := by
  rw [← CompactRadialProfile.withEndpoint_profile]
  change _ * (z.profile s * g (s - v)) = _
  rw [← mul_assoc, CompactRadialProfile.withEndpoint_profile]
  rfl

variable {d : ℕ}

theorem radialDampedOperator_left_product_marked (Ω : Opens (Point d)) (v T : ℝ)
    (us : List CompactRadialProfile) (z w : CompactRadialProfile)
    (g : ℝ → ℝ) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    projectionFreeProduct (us.map (fun u => u.letter (d := d) T v)) *
      radialDampedOperator Ω v (z.markedBy g hg v) w τ hτ =
        radialDampedOperator Ω v ((CompactRadialProfile.withEndpoint us z).markedBy g hg v)
          w τ hτ := by
  rw [radialDampedOperator_left_product]
  have he : ((CompactRadialProfile.withEndpoint us (z.markedBy g hg v)).symbol
      (d := d) v).operator volume =
        (((CompactRadialProfile.withEndpoint us z).markedBy g hg v).symbol v).operator volume := by
    apply BoundedSymbol.operator_eq_of_symbol_eq
    intro ξ
    change ((CompactRadialProfile.withEndpoint us (z.markedBy g hg v)).profile (shellX d v ξ)
      : ℂ) = (((CompactRadialProfile.withEndpoint us z).markedBy g hg v).profile (shellX d v ξ) : ℂ)
    rw [CompactRadialProfile.withEndpoint_markedBy_profile]
  unfold radialDampedOperator
  rw [he]

def smoothMarkedDampedProjectionPathConstant (T : ℝ) (b K : ℝ≥0)
    (us : List RadialProjectionPathFactor) (z w : CompactRadialProfile) : ℝ :=
  Real.sqrt (smoothMarkedDampedSquareConstant T b K z w) *
      radialCommutatorBudget T (radialProjectionPathProfiles us) +
    smoothMarkedDampedSingleConstant T b K
      (CompactRadialProfile.withEndpoint (radialProjectionPathProfiles us) z) w

theorem smoothMarkedDampedProjectionPathConstant_nonneg (T : ℝ) (b K : ℝ≥0)
    (us : List RadialProjectionPathFactor) (z w : CompactRadialProfile) :
    0 ≤ smoothMarkedDampedProjectionPathConstant T b K us z w := by
  have he := (radialProjectionPath_budgets (d := 0) T 0 us).2
  unfold smoothMarkedDampedProjectionPathConstant
  rw [← he]
  exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (projectionPathCommutatorBudget_nonneg _))
    (smoothMarkedDampedSingleConstant_nonneg _ _ _ _ _)

theorem smoothMarkedDamped_projectionPath_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (g : ℝ → ℝ) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g)
    (η b K : ℝ≥0) (hb : ∀ s, |g s| ≤ (η : ℝ) * b)
    (hK : LipschitzWith (η * K) g) (us : List RadialProjectionPathFactor)
    (z w : CompactRadialProfile) {v t T : ℝ} (hz : v + z.radius ≤ t)
    (hw : v + w.radius ≤ t)
    (hu : ∀ u ∈ radialProjectionPathProfiles us, v + u.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    IsTraceClass (radialDampedOperator Ω v (z.markedBy g hg v) w τ hτ *
      radialPathOperator Ω v τ hτ (us.map RadialProjectionPathFactor.toRadial)) ∧
      ‖operatorTrace (radialDampedOperator Ω v (z.markedBy g hg v) w τ hτ *
        radialPathOperator Ω v τ hτ (us.map RadialProjectionPathFactor.toRadial))‖ ≤
          η * smoothMarkedDampedProjectionPathConstant T b K us z w *
            relativeHeatMass Ω hfinite := by
  let ps := radialProjectionPathProfiles us
  let z' := CompactRadialProfile.withEndpoint ps z
  have hz' := CompactRadialProfile.withEndpoint_supported (d := d) ps z hz
  have hw' := w.physical_supported (d := d) hw
  have hS := smoothMarkedRadialDamped_hilbertSchmidtNorm_le Ω hfinite hpos hd
    g hg η b K hb hK z w (z.physical_supported hz) hw' ht htT hp hτ
  have hclass := (radialDampedOperator_trace_zero_of_support Ω hfinite (z.markedBy g hg v) w
    (z.markedBy_physical_supported g hg (z.physical_supported hz)) hw' hτ).1
  have hsingle := smoothMarkedRadialDamped_projection_trace_le Ω hfinite hpos hd
    g hg η b K hb hK z' w hz' hw' ht htT hp hτ
  have hzero := (radialDampedOperator_trace_zero_of_support Ω hfinite
    (z'.markedBy g hg v) w (z'.markedBy_physical_supported g hg hz') hw' hτ).2
  have hmerge : projectionPathFreeProduct (us.map (fun u => u.toProjection (d := d) T v)) *
      radialDampedOperator Ω v (z.markedBy g hg v) w τ hτ =
        radialDampedOperator Ω v (z'.markedBy g hg v) w τ hτ := by
    rw [radialProjectionPath_freeProduct]
    exact radialDampedOperator_left_product_marked Ω v T ps z w g hg hτ
  have h := onePositionFactor_projectionPath_mergedTrace_le (positionProjection Ω)
    (positionProjection_idempotent Ω) (norm_positionProjection_le Ω)
      (relativeHeatMass_nonneg Ω hfinite hpos hd)
        (mul_nonneg η.coe_nonneg (Real.sqrt_nonneg _))
          (mul_nonneg η.coe_nonneg (smoothMarkedDampedSingleConstant_nonneg T b K z' w))
            _ (radialProjectionPath_controlled Ω hfinite hpos hd us hu ht htT hp)
              hclass hS.1 hS.2 hmerge hzero hsingle.2
  rw [radialProjectionPath_word Ω T v hτ, (radialProjectionPath_budgets (d := d) T v us).2] at h
  refine ⟨h.1, h.2.trans_eq ?_⟩
  unfold smoothMarkedDampedProjectionPathConstant
  change _ = (η : ℝ) * (Real.sqrt (smoothMarkedDampedSquareConstant T b K z w) *
    radialCommutatorBudget T ps + smoothMarkedDampedSingleConstant T b K z' w) *
      relativeHeatMass Ω hfinite
  ring

end HighDimensionalNeumannPolya
