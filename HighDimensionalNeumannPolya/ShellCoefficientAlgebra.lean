module

public import HighDimensionalNeumannPolya.FrequencySupported
public import HighDimensionalNeumannPolya.FrozenTrace

/-!
The shell's radial variable and its five multipliers on the actual
coefficient space, with physical momenta `2π ξ_i`.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point)

variable {d : ℕ}

theorem FrequencyWeight.operator_eq_of_symbol_eq {R : ℝ≥0}
    (a b : FrequencyWeight d R) (h : ∀ ξ, a.symbol ξ = b.symbol ξ) :
    a.operator = b.operator := by
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [a.operator_coeFn f, b.operator_coeFn f] with ξ ha hb
  rw [ha, hb, h ξ]

theorem regularizationWeight_zero_operator (R : ℝ≥0) :
    (regularizationWeight (d := d) 0 R).operator = 0 := by
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [(regularizationWeight (d := d) 0 R).operator_coeFn f,
    Lp.coeFn_zero ℂ 2 (volume : Measure (Point d))] with ξ hξ hz
  change ((regularizationWeight (d := d) 0 R).operator f).val ξ = (0 : FreeL2 d) ξ
  rw [hξ, hz]
  simp only [regularizationWeight, regularization, NNReal.coe_zero, mul_zero, zero_mul,
    Pi.zero_apply, Complex.ofReal_zero]

theorem kinetic_coeFn (R : ℝ≥0) (f : frequencySpace (d := d) R) :
    (FrozenTrial.kinetic (momentum R) f).val =ᵐ[volume] fun ξ =>
      (‖physicalMomentum ξ‖ ^ 2 : ℝ) * f.val ξ := by
  let u : Fin d → frequencySpace (d := d) R :=
    fun i => momentum R i (momentum R i f)
  have hu : ∀ᵐ ξ ∂volume, ∀ i : Fin d,
      (u i).val ξ = ((physicalMomentum ξ i) ^ 2 : ℝ) * f.val ξ := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [momentum_coeFn R i (momentum R i f), momentum_coeFn R i f]
      with ξ h₁ h₂
    change (momentum R i (momentum R i f)).val ξ = _
    rw [h₁, h₂, physicalMomentum_apply]
    push_cast
    ring
  have hs (ξ : Point d) : (∑ i : Fin d, (physicalMomentum ξ i) ^ 2) =
      ‖physicalMomentum ξ‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  filter_upwards [coefficient_sum_coeFn Finset.univ u, hu] with ξ hsum hu
  simp only [FrozenTrial.kinetic, sum_apply]
  change (∑ i : Fin d, u i).val ξ = _
  rw [hsum]
  simp_rw [hu]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, hs]

theorem radialX_coeFn (R : ℝ≥0) (g : FrequencyWeight d R) (p t : ℝ)
    (f : frequencySpace (d := d) R) :
    (FrozenTrial.radialX (momentum R) g.operator p t f).val =ᵐ[volume] fun ξ =>
      ((p + t + g.symbol ξ - ‖physicalMomentum ξ‖ ^ 2 : ℝ) : ℂ) * f.val ξ := by
  let c : ℂ := ((p + t : ℝ) : ℂ)
  filter_upwards [
    coefficient_sub_coeFn (c • f + g.operator f) (FrozenTrial.kinetic (momentum R) f),
    coefficient_add_coeFn (c • f) (g.operator f),
    coefficient_smul_coeFn c f, g.operator_coeFn f, kinetic_coeFn R f]
      with ξ hsub hadd hsmul hg hkin
  change (c • f + g.operator f - FrozenTrial.kinetic (momentum R) f).val ξ = _
  rw [hsub, hadd, hsmul, hg, hkin]
  dsimp only [c]
  push_cast
  ring

theorem shellCoefficient_xroot (R : ℝ≥0) {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    (shellProfileWeight (d := d) R (edgeProfile k .xroot) (edgeProfileConstant C .xroot)
      (edgeProfileDegree .xroot) (h.profiles .xroot) (by unfold edgeProfile; fun_prop) t).operator =
      FrozenTrial.radialX (momentum R) 0 ((d : ℝ) / 2) t *
        (shellProfileWeight R k C 0 h hk t).operator := by
  let w := shellProfileWeight (d := d) R k C 0 h hk t
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  apply Lp.ext
  have hx := radialX_coeFn R (regularizationWeight (d := d) 0 R)
    ((d : ℝ) / 2) t (w.operator f)
  rw [regularizationWeight_zero_operator] at hx
  filter_upwards [hx, w.operator_coeFn f,
    (shellProfileWeight R (edgeProfile k .xroot) (edgeProfileConstant C .xroot)
      (edgeProfileDegree .xroot) (h.profiles .xroot)
        (by unfold edgeProfile; fun_prop) t).operator_coeFn f] with ξ hx hk' hxk
  change _ = (FrozenTrial.radialX (momentum R) 0 ((d : ℝ) / 2) t (w.operator f)).val ξ
  rw [hxk, hx, hk']
  simp only [regularizationWeight, regularization, NNReal.coe_zero, mul_zero, zero_mul,
    add_zero, w, shellProfileWeight, edgeProfile, shellX, Complex.ofReal_mul]
  ring

theorem shellCoefficient_square (R : ℝ≥0) {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    (shellProfileWeight (d := d) R (edgeProfile k .square) (edgeProfileConstant C .square)
      (edgeProfileDegree .square) (h.profiles .square)
        (by unfold edgeProfile; fun_prop) t).operator =
      (shellProfileWeight R k C 0 h hk t).operator *
        (shellProfileWeight R k C 0 h hk t).operator := by
  let w := shellProfileWeight (d := d) R k C 0 h hk t
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [w.operator_coeFn (w.operator f), w.operator_coeFn f,
    (shellProfileWeight R (edgeProfile k .square) (edgeProfileConstant C .square)
      (edgeProfileDegree .square) (h.profiles .square)
        (by unfold edgeProfile; fun_prop) t).operator_coeFn f] with ξ hkk hk' hh
  change _ = (w.operator (w.operator f)).val ξ
  rw [hh, hkk, hk']
  simp only [w, shellProfileWeight, edgeProfile, Complex.ofReal_mul]
  ring

end HighDimensionalNeumannPolya.ComplexNeumann
