module

public import HighDimensionalNeumannPolya.SingleNumeratorRelativeTrace

/-!
The actual single numerator trace has a uniform relative cutoff limit
for tests vanishing near zero. Its classical integral is exactly
unchanged for small cutoffs.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem singleNumerator_smooth_trace_uniform_relative_convergence {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf₀ : f 0 = 0)
    {β : ℝ} (hβ : 0 < β) (hzero : ∀ y, y ≤ β → deriv f y = 0) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (d : ℕ), 4 ≤ d → ∀ (Ω : Opens (Point d))
        (hfinite : volume (Ω : Set (Point d)) < (⊤ : ENNReal)),
        0 < volume (Ω : Set (Point d)) →
        ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
        ∀ (a : ℝ) (ha : 0 < a), a < δ →
          ‖operatorTrace (cfc (fun z : ℂ => f z.re)
              (wholeSpaceNumerator Ω .inside (regularizedRoot_edgeBounds ha)
                (FrozenTrial.cutoffRoot_continuous a).measurable t)) -
            operatorTrace (cfc (fun z : ℂ => f z.re)
              (wholeSpaceNumerator Ω .inside sharpRoot_edgeBounds
                Real.continuous_sqrt.measurable t))‖ ≤ ε * relativeHeatMass Ω hfinite := by
  intro ε hε
  obtain ⟨δ, hδ, hconv⟩ := shellSmoothRelativeTrace_uniform_relative_convergence
    hf hcomp hf₀ hβ hzero ε hε
  refine ⟨min δ (min 1 β), lt_min hδ (lt_min zero_lt_one hβ), ?_⟩
  intro d hd Ω hfinite hpos t ht ht1 a ha haδ
  have ha1 : a ≤ 1 := (lt_min_iff.mp (lt_min_iff.mp haδ).2).1.le
  have haβ : a ^ 2 ≤ β := by
    have hlt : a < β := (lt_min_iff.mp (lt_min_iff.mp haδ).2).2
    nlinarith only [ha.le, ha1, hlt.le]
  have hsame : (∫ ξ : Point d, f (edgeProfile (FrozenTrial.cutoffRoot a) .numerator
      (shellX d t ξ))) =
        ∫ ξ : Point d, f (edgeProfile Real.sqrt .numerator (shellX d t ξ)) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ξ =>
      test_numerator_regularization_eq ha haβ
        (fun y hy => smoothTest_zero_of_deriv_zero hf hcomp hf₀ hβ.le hzero hy)
        (shellX d t ξ)
  have h := hconv d hd Ω hfinite hpos t ht ht1 a ha (lt_min_iff.mp haδ).1
  rw [shellSmoothRelativeTrace_eq_singleNumerator Ω hfinite hpos hd hf hcomp hf₀
      (hzero 0 hβ.le) (regularizedRoot_edgeBounds ha)
      (FrozenTrial.cutoffRoot_continuous a).measurable (regularizedRoot_abs_le_sqrt a) ht ht1,
    shellSmoothRelativeTrace_eq_singleNumerator Ω hfinite hpos hd hf hcomp hf₀
      (hzero 0 hβ.le) sharpRoot_edgeBounds Real.continuous_sqrt.measurable
      sharpRoot_abs_le_sqrt ht ht1, hsame, sub_sub_sub_cancel_right] at h
  exact h

end HighDimensionalNeumannPolya
