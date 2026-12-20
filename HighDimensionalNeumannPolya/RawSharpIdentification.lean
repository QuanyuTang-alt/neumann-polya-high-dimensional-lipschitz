module

public import HighDimensionalNeumannPolya.OriginalSquareOperatorClass
public import HighDimensionalNeumannPolya.SingleNumeratorRegularization
public import HighDimensionalNeumannPolya.SharpOperators

/-! Identification of the zero-shift numerator in the Gaussian comparison
with the one in the uniform regularization estimates. In particular the
choice of bounded momentum extension disappears from the sandwich. -/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann FrozenTrial

variable {d : ℕ} {a : ℝ}

theorem weightedShellDoubleCommutator_extension (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (k : BoundedSymbol (Point d))
    (t t' : ℝ) (hs : ∀ ξ, k.symbol ξ ≠ 0 → 0 < shellX d t ξ ∧ 0 < shellX d t' ξ) :
    weightedShellDoubleCommutator Ω k t = weightedShellDoubleCommutator Ω k t' := by
  have he (ξ : Point d) :
      multiplierSandwichRow k k (shellDoubleCommutatorRow Ω hfinite t) ξ =
        multiplierSandwichRow k k (shellDoubleCommutatorRow Ω hfinite t') ξ := by
    apply Lp.ext
    filter_upwards [multiplierSandwichRow_coeFn k k _ _
        (shellDoubleCommutatorRow_coeFn Ω hfinite t) ξ,
      multiplierSandwichRow_coeFn k k _ _
        (shellDoubleCommutatorRow_coeFn Ω hfinite t') ξ] with η h₁ h₂
    rw [h₁, h₂]
    by_cases hx : k.symbol ξ = 0
    · simp [hx]
    by_cases hy : k.symbol η = 0
    · simp [hy]
    rw [shellDoubleCommutatorKernel_of_pos Ω t ξ η (hs ξ hx).1 (hs η hy).1,
      shellDoubleCommutatorKernel_of_pos Ω t' ξ η (hs ξ hx).2 (hs η hy).2]
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  filter_upwards [multiplierSandwich_rows k k _ _ (shellDoubleCommutator_rows Ω hfinite t) v,
    multiplierSandwich_rows k k _ _ (shellDoubleCommutator_rows Ω hfinite t') v] with ξ h₁ h₂
  exact h₁.trans (by rw [he]; exact h₂.symm)

theorem rawUntruncatedCoefficient_root {a : ℝ} (ha : 0 < a) :
    (rawUntruncatedCoefficient (d := d) ha fixedLowXRootPowers).operator volume =
      edgeShellMultiplier (regularizedRoot_edgeBounds ha) (cutoffRoot_continuous a).measurable
        0 .root := by
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  rw [rawUntruncatedCoefficient_value]
  simp [fixedLowXRootPowers, shellProfileSymbol, edgeProfile]

theorem rawUntruncatedCoefficient_xroot {a : ℝ} (ha : 0 < a) :
    (rawUntruncatedCoefficient (d := d) ha fixedLowXXRootPowers).operator volume =
      edgeShellMultiplier (regularizedRoot_edgeBounds ha) (cutoffRoot_continuous a).measurable
        0 .xroot := by
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  rw [rawUntruncatedCoefficient_value]
  simp [fixedLowXXRootPowers, shellProfileSymbol, edgeProfile]

theorem rawUntruncatedCoefficient_square {a : ℝ} (ha : 0 < a) :
    (rawUntruncatedCoefficient (d := d) ha fixedLowXSquarePowers).operator volume =
      edgeShellMultiplier (regularizedRoot_edgeBounds ha) (cutoffRoot_continuous a).measurable
        0 .square := by
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  rw [rawUntruncatedCoefficient_value]
  simp [fixedLowXSquarePowers, shellProfileSymbol, edgeProfile, sq]

theorem rawUntruncatedSquareNumerator_eq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ha : 0 < a) :
    rawUntruncatedSquareNumerator Ω ha =
      wholeSpaceNumerator Ω .inside (regularizedRoot_edgeBounds ha)
        (cutoffRoot_continuous a).measurable 0 := by
  let k := rawUntruncatedCoefficient (d := d) ha fixedLowXRootPowers
  let t := supportedMomentumShellTime (d := d) 0 0
  have he : weightedShellDoubleCommutator Ω k t = weightedShellDoubleCommutator Ω k 0 := by
    apply weightedShellDoubleCommutator_extension Ω hfinite
    intro ξ hξ
    have hx : 0 < shellX d 0 ξ := by
      by_contra! hn
      apply hξ
      unfold k
      rw [rawUntruncatedCoefficient_value]
      simp [fixedLowXRootPowers, (regularizedRoot_edgeBounds ha).zero _ hn]
    have hy : 0 ≤ frozenXSymbol 0 ((d : ℝ) / 2) 0 ξ := by
      simpa only [frozenXSymbol_zero_eq_shellX] using hx.le
    exact ⟨frozenSupport_largerShell_pos 0 0 ξ hy, hx⟩
  change threeWeightNumerator (positionProjection Ω)
    ((rawUntruncatedCoefficient ha fixedLowXRootPowers).operator volume)
    ((rawUntruncatedCoefficient ha fixedLowXXRootPowers).operator volume)
    ((rawUntruncatedCoefficient ha fixedLowXSquarePowers).operator volume)
    (weightedShellDoubleCommutator Ω k t) = _
  rw [he, rawUntruncatedCoefficient_root, rawUntruncatedCoefficient_xroot,
    rawUntruncatedCoefficient_square]
  have hk : k.operator volume = (shellProfileSymbol (d := d) (cutoffRoot a)
      edgeDerivativeConstant 0 (regularizedRoot_edgeBounds ha)
      (cutoffRoot_continuous a).measurable 0).operator volume :=
    rawUntruncatedCoefficient_root ha
  rw [weightedShellDoubleCommutator, hk]
  rfl

theorem edgeProfile_cutoffM (a x : ℝ) :
    edgeProfile (cutoffRoot a) .numerator x = cutoffM a x := by
  simp only [edgeProfile, cutoffM, cutoffH]
  ring

end HighDimensionalNeumannPolya
