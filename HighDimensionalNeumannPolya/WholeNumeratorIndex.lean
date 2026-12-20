module

public import HighDimensionalNeumannPolya.WholeNumeratorLift

/-!
The shifted whole-space numerator is dominated by the Neumann quadratic
form of the actual Fourier trial. Its positive index therefore does not
exceed the Neumann count, including when the latter is infinite.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem scalarShift_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : H →L[ℂ] H) (q : ℝ) (f : H) :
    (⟪f, (A - (q : ℂ) • ContinuousLinearMap.id ℂ H) f⟫_ℂ).re =
      (⟪f, A f⟫_ℂ).re - q * ‖f‖ ^ 2 := by
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_right,
    inner_smul_right, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  change _ - q * RCLike.re (inner ℂ f f) = _
  rw [inner_self_eq_norm_sq]

variable {d : ℕ}

theorem frozenDenominator_zero_modulation (R : ℝ≥0) (t : ℝ) :
    frozenDenominator (d := d) R (regularizationWeight 0 R) t 0 =
      (t : ℂ) • ContinuousLinearMap.id ℂ (frequencySpace (d := d) R) := by
  simp only [frozenDenominator, FrozenTrial.denominator, regularizationWeight_zero_operator,
    PiLp.zero_apply, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero,
    add_zero, Complex.ofReal_zero, zero_smul, smul_zero]

theorem frozenDenominator_zero_modulation_square (R : ℝ≥0) (t : ℝ) :
    frozenDenominator (d := d) R (regularizationWeight 0 R) t 0 *
      frozenDenominator R (regularizationWeight 0 R) t 0 =
        ((t ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (frequencySpace (d := d) R) := by
  rw [frozenDenominator_zero_modulation]
  apply ContinuousLinearMap.ext
  intro f
  change (t : ℂ) • ((t : ℂ) • f) = ((t ^ 2 : ℝ) : ℂ) • f
  rw [smul_smul, ← Complex.ofReal_mul, ← pow_two]

theorem wholeSpaceNumerator_shifted_index_le_count (hd : 0 < d) (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    operatorPositiveIndex (wholeSpaceNumerator Ω .inside h hk t -
      ((t ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (FreeL2 d)) ≤ count Ω ((d : ℝ) / 2) := by
  have hp : 0 < (d : ℝ) / 2 := div_pos (by exact_mod_cast hd) (by norm_num)
  rw [count_eq_formIndex Ω hp]
  let R := frozenFrequencyRadius 0 ((d : ℝ) / 2) t
  let w := shellProfileWeight (d := d) R k C 0 h hk t
  let A := frozenNumerator Ω R w (regularizationWeight 0 R) ((d : ℝ) / 2) t
  let J := (frozenTrialLinear Ω hfinite R w 0).comp (frequencyProjection R).toLinearMap
  apply operatorIndex_le_formIndex_of_domination Ω ((d : ℝ) / 2) _ J
  intro f
  let u := frequencyProjection R f
  have hZ : (⟪f, wholeSpaceNumerator Ω .inside h hk t f⟫_ℂ).re =
      (⟪u, A u⟫_ℂ).re := by
    rw [wholeSpaceNumerator_inside_eq_coefficientLift Ω hfinite h hk t, frequencyLift_inner]
  have hn := norm_frequencyProjection_apply_le R f
  have hsq : t ^ 2 * ‖u‖ ^ 2 ≤ t ^ 2 * ‖f‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) (sq_nonneg t)
  have htrial := frozen_square_completion Ω hfinite R w (regularizationWeight 0 R)
    ((d : ℝ) / 2) t 0 u
  rw [frozenDenominator_zero_modulation_square, scalarShift_inner] at htrial
  have hdom : (⟪u, A u⟫_ℂ).re - t ^ 2 * ‖u‖ ^ 2 ≤
      2 * positiveForm ((d : ℝ) / 2) (J f) := by
    change _ ≤ 2 * positiveForm ((d : ℝ) / 2) (frozenTrialLinear Ω hfinite R w 0 u)
    exact htrial.le.trans (sub_le_self _ (sq_nonneg _))
  rw [scalarShift_inner, hZ]
  exact (sub_le_sub_left hsq _).trans hdom

end HighDimensionalNeumannPolya
