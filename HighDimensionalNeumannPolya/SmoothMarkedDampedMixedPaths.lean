module

public import HighDimensionalNeumannPolya.SmoothMarkedDampedProjectionPaths

/-!
An explicitly small marked damped endpoint against a second damped
factor and arbitrary original bounded paths. Every scalar constant uses
the original profiles.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem smoothMarked_two_radialDamped_factors_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (g : ℝ → ℝ) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g)
    (η b K : ℝ≥0) (hb : ∀ s, |g s| ≤ (η : ℝ) * b)
    (hK : LipschitzWith (η * K) g)
    (z w x y : CompactRadialProfile) (us vs : List RadialPathFactor)
    {v t T : ℝ} (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (hx : v + x.radius ≤ t) (hy : v + y.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    let A := radialDampedOperator Ω v (z.markedBy g hg v) w τ hτ
    let B := radialDampedOperator Ω v x y τ hτ
    let Y := radialPathOperator Ω v τ hτ us
    let Z := radialPathOperator Ω v τ hτ vs
    IsTraceClass (A * Y * B * Z) ∧
      ‖operatorTrace (A * Y * B * Z)‖ ≤
        η * (radialPathBudget τ us * radialPathBudget τ vs *
          Real.sqrt (smoothMarkedDampedSquareConstant T b K z w) *
            Real.sqrt (radialDampedSquareConstant T x y)) * relativeHeatMass Ω hfinite := by
  have hA := smoothMarkedRadialDamped_hilbertSchmidtNorm_le Ω hfinite hpos hd
    g hg η b K hb hK z w (z.physical_supported hz) (w.physical_supported hw) ht htT hp hτ
  have hB := radialDampedOperator_hilbertSchmidtNorm_le Ω hfinite hpos hd x y hx hy ht htT hp hτ
  have h := twoPositionFactors_relativeTrace_le hA.1 hB.1
    (radialPathOperator Ω v τ hτ us) (radialPathOperator Ω v τ hτ vs)
    (relativeHeatMass_nonneg Ω hfinite hpos hd)
      (mul_nonneg η.coe_nonneg (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _) hA.2 hB.2
  refine ⟨h.1, h.2.trans ?_⟩
  have hn := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul (radialPathOperator_norm_le Ω v hτ us)
      (radialPathOperator_norm_le Ω v hτ vs) (norm_nonneg _) (radialPathBudget_nonneg τ us))
        (mul_nonneg η.coe_nonneg
          (Real.sqrt_nonneg (smoothMarkedDampedSquareConstant T b K z w))))
            (Real.sqrt_nonneg (radialDampedSquareConstant T x y)))
          (relativeHeatMass_nonneg Ω hfinite hpos hd)
  exact hn.trans_eq (by ring)

def smoothMarkedDampedComplementaryPathConstant (T : ℝ) (τ : ℝ≥0) (b K : ℝ≥0)
    (z w : CompactRadialProfile) (us : List RadialPathFactor) : ℝ :=
  match radialPathFirstDamped us with
  | none =>
    smoothMarkedDampedProjectionPathConstant T b K (radialPathProjectionPart us) z w
  | some s =>
    radialPathBudget τ s.before * radialPathBudget τ s.after *
      Real.sqrt (smoothMarkedDampedSquareConstant T b K z w) *
        Real.sqrt (radialDampedSquareConstant T s.left s.right)

theorem smoothMarkedDampedComplementaryPathConstant_nonneg (T : ℝ) (τ b K : ℝ≥0)
    (z w : CompactRadialProfile) (us : List RadialPathFactor) :
    0 ≤ smoothMarkedDampedComplementaryPathConstant T τ b K z w us := by
  unfold smoothMarkedDampedComplementaryPathConstant
  cases radialPathFirstDamped us with
  | none => exact smoothMarkedDampedProjectionPathConstant_nonneg _ _ _ _ _ _
  | some s =>
    exact mul_nonneg (mul_nonneg (mul_nonneg (radialPathBudget_nonneg τ s.before)
      (radialPathBudget_nonneg τ s.after)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

theorem smoothMarkedDamped_complementaryPath_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (g : ℝ → ℝ) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g)
    (η b K : ℝ≥0) (hb : ∀ s, |g s| ≤ (η : ℝ) * b)
    (hK : LipschitzWith (η * K) g) (z w : CompactRadialProfile) (us : List RadialPathFactor)
    {v t T : ℝ} (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (hu : ∀ u ∈ us, u.Enclosed v t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    IsTraceClass (radialDampedOperator Ω v (z.markedBy g hg v) w τ hτ *
      radialPathOperator Ω v τ hτ us) ∧
      ‖operatorTrace (radialDampedOperator Ω v (z.markedBy g hg v) w τ hτ *
        radialPathOperator Ω v τ hτ us)‖ ≤
          η * smoothMarkedDampedComplementaryPathConstant T τ b K z w us *
            relativeHeatMass Ω hfinite := by
  cases he : radialPathFirstDamped us with
  | none =>
    rw [smoothMarkedDampedComplementaryPathConstant, he,
      radialPathOperator_noDamped Ω v hτ us he]
    exact smoothMarkedDamped_projectionPath_trace_le Ω hfinite hpos hd g hg η b K hb hK
      (radialPathProjectionPart us) z w hz hw (radialPathProjectionPart_enclosed us hu)
        ht htT hp hτ
  | some s =>
    have hmem : .damped s.left s.right ∈ us := by
      rw [radialPathFirstDamped_spec us s he]
      exact List.mem_append_right _ List.mem_cons_self
    have hs : v + s.left.radius ≤ t ∧ v + s.right.radius ≤ t := hu _ hmem
    have h := smoothMarked_two_radialDamped_factors_trace_le Ω hfinite hpos hd
      g hg η b K hb hK z w s.left s.right s.before s.after hz hw hs.1 hs.2 ht htT hp hτ
    dsimp only at h
    rw [smoothMarkedDampedComplementaryPathConstant, he,
      radialPathOperator_firstDamped Ω v hτ us s he]
    simpa only [mul_assoc] using h

end HighDimensionalNeumannPolya
