module

public import HighDimensionalNeumannPolya.ClippedRadialAngularMean
public import HighDimensionalNeumannPolya.SourceRadialMarkedLinear

/-!
Exact reduction of the actual averaged source trace error to the small
clipped mark. The retained band is derived from the first original
profile and the allowed shift interval.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem CompactRadialProfile.abs_le_radius_of_ne_zero (u : CompactRadialProfile)
    {s : ℝ} (hs : u.profile s ≠ 0) : |s| ≤ u.radius := by
  apply le_of_not_gt
  intro h
  apply hs
  apply u.compact.exists_pos_le_norm.choose_spec.2
  change (u.radius : ℝ) ≤ ‖s‖
  simpa only [Real.norm_eq_abs] using h.le

theorem sourceRadial_firstWeight_band (a : SourceRadialLetter) {V v : ℝ}
    (hv : |v| ≤ V) (ξ : Point d)
    (hξ : (a.weight.symbol v).symbol ξ ≠ 0) :
    |shellX d 0 ξ| ≤ a.weight.radius + V := by
  have ha : a.weight.profile (shellX d v ξ) ≠ 0 := by
    intro h
    apply hξ
    change (a.weight.profile (shellX d v ξ) : ℂ) = 0
    rw [h, Complex.ofReal_zero]
  have hb := a.weight.abs_le_radius_of_ne_zero ha
  have he : shellX d 0 ξ = shellX d v ξ - v := by unfold shellX; ring
  rw [he]
  exact (abs_sub (shellX d v ξ) v).trans (add_le_add hb hv)

theorem integral_sourceRadialAngular_error_eq_clipped (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hd : 0 < d) (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) (K : ℝ≥0)
    (ha : LipschitzWith K a) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (x y : SourceRadialLetter) (xs : List SourceRadialLetter)
    {V v : ℝ} (hV : 0 ≤ V) (hv : |v| ≤ V)
    (hHd : x.weight.radius + V ≤ (d : ℝ) / 4)
    (hband : x.weight.radius + V ≤ Real.sqrt ((d : ℝ) / 2))
    {τ : ℝ≥0} (hτ : 0 < τ) :
    let m := clippedRadialAngularSymbol hd ε r a K ha hr (x.weight.radius + V)
      (by positivity) hHd hband
    (∫ U, sourceRadialAngularRelativeTrace Ω v τ hτ ε r a (x :: y :: xs) U
      ∂frameAverage d) -
        (gaussianAngularMean ε r a : ℂ) * sourceRadialRelativeTrace Ω v τ hτ x y xs =
      sourceRadialMarkedRelativeTrace Ω v τ hτ m (x :: y :: xs) := by
  let H : ℝ := x.weight.radius + V
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  let m := clippedRadialAngularSymbol hd ε r a K ha hr H hH hHd hband
  let n := boundedSymbolSub (averagedFrameAngularSymbol ε r a)
    (boundedSymbolScalar (gaussianAngularMean ε r a : ℂ))
  have hm : sourceRadialMarkedRelativeTrace Ω v τ hτ m (x :: y :: xs) =
      sourceRadialMarkedRelativeTrace Ω v τ hτ n (x :: y :: xs) := by
    apply sourceRadialMarkedRelativeTrace_eq_of_symbol_mul
    intro ξ
    by_cases hξ : (x.weight.symbol v).symbol ξ = 0
    · rw [hξ, mul_zero, mul_zero]
    · have hb := sourceRadial_firstWeight_band x hv ξ hξ
      rw [clippedRadialAngularSymbol_eq_on_band hd ε r ξ a K ha hr hH hHd hband hb]
      rfl
  have hn : 2 ≤ (x :: y :: xs).length := by simp only [List.length_cons]; omega
  rw [(integral_sourceRadialAngularRelativeTrace Ω hfinite v hτ ε r a _ hn).2]
  have he := sourceRadialMarkedRelativeTrace_sub Ω hfinite v hτ
    (averagedFrameAngularSymbol ε r a)
    (boundedSymbolScalar (gaussianAngularMean ε r a : ℂ)) _ hn
  rw [sourceRadialMarkedRelativeTrace_scalar Ω hfinite v hτ] at he
  exact he.symm.trans hm.symm

end HighDimensionalNeumannPolya
