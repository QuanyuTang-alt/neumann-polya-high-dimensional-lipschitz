module

public import HighDimensionalNeumannPolya.SmoothMarkedInternalProjectionPaths
public import HighDimensionalNeumannPolya.SmoothMarkedDampedMixedPaths

/-!
An explicitly marked multiplier between two arbitrary original radial
paths. A second damped factor is paired in Hilbert--Schmidt norm; when
there is no second factor, the actual projection-path estimate applies.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def smoothMarkedInternalMixedPathConstant (T : ℝ) (τ b K : ℝ≥0)
    (us : List RadialPathFactor) (u : CompactRadialProfile)
    (vs : List RadialPathFactor) (z w : CompactRadialProfile) : ℝ :=
  match radialPathFirstDamped us with
  | some s =>
    radialPathBudget τ s.before *
      (radialPathBudget τ s.after * u.markedValueControl b * radialPathBudget τ vs) *
        Real.sqrt (radialDampedSquareConstant T z w) *
          Real.sqrt (radialDampedSquareConstant T s.left s.right)
  | none =>
    match radialPathFirstDamped vs with
    | some s =>
      (radialPathBudget τ us * u.markedValueControl b * radialPathBudget τ s.before) *
        radialPathBudget τ s.after * Real.sqrt (radialDampedSquareConstant T z w) *
          Real.sqrt (radialDampedSquareConstant T s.left s.right)
    | none =>
      smoothMarkedInternalProjectionPathConstant T b K
        (radialPathProjectionPart us) u (radialPathProjectionPart vs) z w

theorem smoothMarkedInternalMixedPathConstant_nonneg (T : ℝ) (τ b K : ℝ≥0)
    (us : List RadialPathFactor) (u : CompactRadialProfile)
    (vs : List RadialPathFactor) (z w : CompactRadialProfile) :
    0 ≤ smoothMarkedInternalMixedPathConstant T τ b K us u vs z w := by
  unfold smoothMarkedInternalMixedPathConstant
  cases radialPathFirstDamped us with
  | some s =>
    exact mul_nonneg (mul_nonneg (mul_nonneg (radialPathBudget_nonneg τ s.before)
      (mul_nonneg (mul_nonneg (radialPathBudget_nonneg τ s.after)
        (u.markedValueControl b).coe_nonneg) (radialPathBudget_nonneg τ vs)))
          (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  | none =>
    cases radialPathFirstDamped vs with
    | some s =>
      exact mul_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg (mul_nonneg (radialPathBudget_nonneg τ us)
          (u.markedValueControl b).coe_nonneg) (radialPathBudget_nonneg τ s.before))
            (radialPathBudget_nonneg τ s.after)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    | none => exact smoothMarkedInternalProjectionPathConstant_nonneg _ _ _ _ _ _ _ _

variable {d : ℕ}

theorem CompactRadialProfile.markedBy_operator_norm_le (u : CompactRadialProfile)
    (g : ℝ → ℝ) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (η b : ℝ≥0)
    (hb : ∀ s, |g s| ≤ (η : ℝ) * b) (v : ℝ) :
    ‖((u.markedBy g hg v).symbol (d := d) v).operator volume‖ ≤ η * u.markedValueControl b := by
  rw [← u.explicitlyMarkedSymbol_operator g hg η b hb v]
  exact (u.explicitlyMarkedSymbol g hg η b hb v).norm_operator_le volume

theorem smoothMarkedRadialPath_norm_le (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (us vs : List RadialPathFactor)
    (u : CompactRadialProfile) (g : ℝ → ℝ) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g)
    (η b : ℝ≥0) (hb : ∀ s, |g s| ≤ (η : ℝ) * b) :
    ‖radialPathOperator Ω v τ hτ us *
      ((u.markedBy g hg v).symbol v).operator volume * radialPathOperator Ω v τ hτ vs‖ ≤
        η * (radialPathBudget τ us * u.markedValueControl b * radialPathBudget τ vs) := by
  apply ((norm_mul_le _ _).trans (mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul (radialPathOperator_norm_le Ω v hτ us)
      (u.markedBy_operator_norm_le g hg η b hb v) (norm_nonneg _) (radialPathBudget_nonneg τ us)))
        (radialPathOperator_norm_le Ω v hτ vs) (norm_nonneg _)
          (mul_nonneg (radialPathBudget_nonneg τ us)
            (mul_nonneg η.coe_nonneg (u.markedValueControl b).coe_nonneg)))).trans_eq
  ring

theorem smoothMarkedInternal_mixedPath_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (g : ℝ → ℝ) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g)
    (η b K : ℝ≥0) (hb : ∀ s, |g s| ≤ (η : ℝ) * b)
    (hK : LipschitzWith (η * K) g) (m : BoundedSymbol (Point d))
    (hm : ∀ ξ, m.symbol ξ = (g (shellX d 0 ξ) : ℂ))
    (us : List RadialPathFactor) (u : CompactRadialProfile)
    (vs : List RadialPathFactor) (z w : CompactRadialProfile)
    {v t T : ℝ} (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (hu : v + u.radius ≤ t) (hus : ∀ x ∈ us, x.Enclosed v t)
    (hvs : ∀ x ∈ vs, x.Enclosed v t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    let Y := radialPathOperator Ω v τ hτ us
    let Z := radialPathOperator Ω v τ hτ vs
    let M := ((u.markedBy g hg v).symbol v).operator volume
    let S := radialDampedOperator Ω v z w τ hτ
    IsTraceClass (S * (Y * M * Z)) ∧
      ‖operatorTrace (S * (Y * M * Z))‖ ≤
        η * smoothMarkedInternalMixedPathConstant T τ b K us u vs z w *
          relativeHeatMass Ω hfinite := by
  dsimp only
  have hS := radialDampedOperator_hilbertSchmidtNorm_le Ω hfinite hpos hd z w hz hw ht htT hp hτ
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd
  cases hes : radialPathFirstDamped us with
  | some s =>
    have hmem : .damped s.left s.right ∈ us := by
      rw [radialPathFirstDamped_spec us s hes]
      exact List.mem_append_right _ List.mem_cons_self
    have hs : v + s.left.radius ≤ t ∧ v + s.right.radius ≤ t := hus _ hmem
    have hA := radialDampedOperator_hilbertSchmidtNorm_le Ω hfinite hpos hd
      s.left s.right hs.1 hs.2 ht htT hp hτ
    have h := twoPositionFactors_relativeTrace_le hS.1 hA.1
      (radialPathOperator Ω v τ hτ s.before)
      (radialPathOperator Ω v τ hτ s.after *
        ((u.markedBy g hg v).symbol v).operator volume * radialPathOperator Ω v τ hτ vs)
      hB (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hS.2 hA.2
    rw [smoothMarkedInternalMixedPathConstant, hes,
      radialPathOperator_firstDamped Ω v hτ us s hes]
    refine ⟨by simpa only [mul_assoc] using h.1, ?_⟩
    have hn := mul_le_mul (radialPathOperator_norm_le Ω v hτ s.before)
      (smoothMarkedRadialPath_norm_le Ω v hτ s.after vs u g hg η b hb)
      (norm_nonneg _) (radialPathBudget_nonneg τ s.before)
    have hn' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg (radialDampedSquareConstant T z w)))
        (Real.sqrt_nonneg (radialDampedSquareConstant T s.left s.right))) hB
    convert h.2.trans hn' using 1
    · simp only [mul_assoc]
    · ring
  | none =>
    cases het : radialPathFirstDamped vs with
    | some s =>
      have hmem : .damped s.left s.right ∈ vs := by
        rw [radialPathFirstDamped_spec vs s het]
        exact List.mem_append_right _ List.mem_cons_self
      have hs : v + s.left.radius ≤ t ∧ v + s.right.radius ≤ t := hvs _ hmem
      have hA := radialDampedOperator_hilbertSchmidtNorm_le Ω hfinite hpos hd
        s.left s.right hs.1 hs.2 ht htT hp hτ
      have h := twoPositionFactors_relativeTrace_le hS.1 hA.1
        (radialPathOperator Ω v τ hτ us *
          ((u.markedBy g hg v).symbol v).operator volume * radialPathOperator Ω v τ hτ s.before)
        (radialPathOperator Ω v τ hτ s.after)
        hB (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hS.2 hA.2
      rw [smoothMarkedInternalMixedPathConstant, hes, het,
        radialPathOperator_firstDamped Ω v hτ vs s het]
      refine ⟨by simpa only [mul_assoc] using h.1, ?_⟩
      have hn := mul_le_mul (smoothMarkedRadialPath_norm_le Ω v hτ us s.before u g hg η b hb)
        (radialPathOperator_norm_le Ω v hτ s.after) (norm_nonneg _)
          (mul_nonneg η.coe_nonneg (mul_nonneg
            (mul_nonneg (radialPathBudget_nonneg τ us) (u.markedValueControl b).coe_nonneg)
              (radialPathBudget_nonneg τ s.before)))
      have hn' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg (radialDampedSquareConstant T z w)))
          (Real.sqrt_nonneg (radialDampedSquareConstant T s.left s.right))) hB
      convert h.2.trans hn' using 1
      · simp only [mul_assoc]
      · ring
    | none =>
      rw [smoothMarkedInternalMixedPathConstant, hes, het,
        radialPathOperator_noDamped Ω v hτ us hes, radialPathOperator_noDamped Ω v hτ vs het]
      exact smoothMarkedInternal_projectionPath_trace_le Ω hfinite hpos hd g hg η b K hb hK m hm
        (radialPathProjectionPart us) u (radialPathProjectionPart vs) z w hz hw hu
          (radialPathProjectionPart_enclosed us hus) (radialPathProjectionPart_enclosed vs hvs)
            ht htT hp hτ

end HighDimensionalNeumannPolya
