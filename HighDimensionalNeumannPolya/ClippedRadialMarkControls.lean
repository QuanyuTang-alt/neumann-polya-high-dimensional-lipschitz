module

public import HighDimensionalNeumannPolya.ClippedSourceAngularReduction

/-!
The actual clipped angular error has two scalar controls with one
common factor d^(-1/2). The controls are independent of the domain,
dimension, translation, and retained radial interval.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def angularMarkSmallFactor (d : ℕ) : ℝ≥0 := ⟨1 / Real.sqrt d, by positivity⟩

def angularMarkValueControl (K ε : ℝ≥0) : ℝ≥0 := 84 * K * ε

def angularMarkLipschitzControl (K ε : ℝ≥0) : ℝ≥0 := 42 * K * ε

variable {d : ℕ}

theorem clippedRadialAngularMark_smallControls (hd : 0 < d)
    (ε : ℝ≥0) (r : Point d) (a : BoundedContinuousFunction (ℝ × ℝ) ℝ)
    (K : ℝ≥0) (ha : LipschitzWith K a)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    {H : ℝ} (hH : 0 ≤ H) (hHd : H ≤ (d : ℝ) / 4)
    (hband : H ≤ Real.sqrt ((d : ℝ) / 2)) :
    (∀ s, |clippedRadialAngularMark ε r a H s| ≤
      (angularMarkSmallFactor d : ℝ) * angularMarkValueControl K ε) ∧
      LipschitzWith (angularMarkSmallFactor d * angularMarkLipschitzControl K ε)
        (clippedRadialAngularMark ε r a H) := by
  constructor
  · intro s
    change |clippedRadialAngularMark ε r a H s| ≤
      (1 / Real.sqrt (d : ℝ)) * (84 * (K : ℝ) * ε)
    have h := clippedRadialAngularMark_abs_le hd ε r a ha hr hH
      (hHd.trans (by
        have hn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        linarith only [hn])) hband s
    convert h using 1
    ring
  · apply (clippedRadialAngularMark_lipschitz hd ε r ha hr hH hHd).weaken
    change 42 * (K : ℝ) * ε / (d : ℝ) ≤
      (1 / Real.sqrt (d : ℝ)) * (42 * (K : ℝ) * ε)
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
    have hs : Real.sqrt (d : ℝ) ≤ d := Real.sqrt_le_self_iff.mpr (Or.inr hd1)
    have h := div_le_div_of_nonneg_left (by positivity : 0 ≤ 42 * (K : ℝ) * ε)
      (Real.sqrt_pos.mpr hd') hs
    exact h.trans_eq (by ring)

end HighDimensionalNeumannPolya
