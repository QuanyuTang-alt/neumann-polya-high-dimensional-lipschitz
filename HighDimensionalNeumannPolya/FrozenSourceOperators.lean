module

public import HighDimensionalNeumannPolya.FrozenSymbols
public import HighDimensionalNeumannPolya.FrequencyArithmetic
public import HighDimensionalNeumannPolya.MomentumKernel

/-!
Concrete source weights and the exact scalar symbol of the already
constructed frozen denominator. No denominator estimate is a premise
of a target theorem.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point)

variable {d : ℕ}

def regularizationWeight (ε : ℝ≥0) (R : ℝ≥0) : FrequencyWeight d R where
  symbol := regularization ε
  measurable := (regularization_continuous ε).measurable
  bound := ⟨40 * ε * (1 + 2 * Real.pi * R), by positivity⟩
  abs_le ξ hξ := by
    rw [abs_of_nonneg (regularization_nonneg ε ξ)]
    exact (regularization_le ε ξ).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (by
        rw [norm_physicalMomentum]
        exact mul_le_mul_of_nonneg_left hξ (by positivity))) (by positivity))

theorem frozenXSymbol_continuous (ε : ℝ≥0) (p t : ℝ) :
    Continuous (frozenXSymbol (d := d) ε p t) := by
  have hm : Continuous (physicalMomentum (d := d)) :=
    (continuous_const : Continuous fun _ : Point d => (2 * Real.pi : ℝ)).smul continuous_id
  exact (continuous_const.add (regularization_continuous ε)).sub (hm.norm.pow 2)

def cutoffRootWeight (ε : ℝ≥0) (p t a : ℝ) (R : ℝ≥0) : FrequencyWeight d R where
  symbol := fun ξ => FrozenTrial.cutoffRoot a (frozenXSymbol ε p t ξ)
  measurable := ((FrozenTrial.cutoffRoot_continuous a).comp
    (frozenXSymbol_continuous ε p t)).measurable
  bound := ⟨Real.sqrt (|p| + |t| + 40 * ε * (1 + 2 * Real.pi * R)),
    Real.sqrt_nonneg _⟩
  abs_le ξ hξ := by
    rw [abs_of_nonneg (FrozenTrial.cutoffRoot_nonneg _ _)]
    apply (FrozenTrial.cutoffRoot_le_sqrt _ _).trans
    apply Real.sqrt_le_sqrt
    have hreg := (regularizationWeight (d := d) ε R).abs_le ξ hξ
    change |regularization ε ξ| ≤ 40 * ε * (1 + 2 * Real.pi * R) at hreg
    rw [abs_of_nonneg (regularization_nonneg ε ξ)] at hreg
    unfold frozenXSymbol
    linarith only [hreg, le_abs_self p, le_abs_self t, sq_nonneg ‖physicalMomentum ξ‖]

def centralCutoffWeight (p : ℝ) (R : ℝ≥0) : FrequencyWeight d R where
  symbol := fun ξ => FrozenTrial.centralCutoff (‖physicalMomentum ξ‖ ^ 2 / p)
  measurable := (FrozenTrial.centralCutoff_contDiff.continuous.comp (by
    unfold physicalMomentum
    fun_prop)).measurable
  bound := 1
  abs_le ξ _ := by
    rw [abs_of_nonneg (FrozenTrial.centralCutoff_nonneg _)]
    exact FrozenTrial.centralCutoff_le_one _

theorem frozenDenominator_coeFn (R : ℝ≥0) (g : FrequencyWeight d R) (t : ℝ)
    (r : Point d) (f : frequencySpace (d := d) R) :
    (frozenDenominator R g t r f).val =ᵐ[volume] fun ξ =>
      ((t + g.symbol ξ + 2 * ⟪physicalMomentum ξ, r⟫_ℝ + ‖r‖ ^ 2 : ℝ) : ℂ) *
        f.val ξ := by
  let u : Fin d → frequencySpace (d := d) R := fun i => (r i : ℂ) • momentum R i f
  have hu : ∀ᵐ ξ ∂volume, ∀ i : Fin d,
      (u i).val ξ = (r i : ℂ) * momentumSymbol i ξ * f.val ξ := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [coefficient_smul_coeFn (r i : ℂ) (momentum R i f),
      momentum_coeFn R i f] with ξ hs hm
    change ((r i : ℂ) • momentum R i f).val ξ = _
    rw [hs, hm]
    exact (mul_assoc _ _ _).symm
  have hnorm : (∑ i : Fin d, r i ^ 2) = ‖r‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  have hinner (ξ : Point d) : ⟪physicalMomentum ξ, r⟫_ℝ =
      ∑ i : Fin d, r i * (2 * Real.pi * ξ i) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, physicalMomentum_apply]
  simp only [frozenDenominator, FrozenTrial.denominator, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, sum_apply]
  change (((t + ∑ i : Fin d, r i ^ 2 : ℝ) : ℂ) • f + g.operator f +
    (2 : ℂ) • ∑ i : Fin d, u i).val =ᵐ[volume] _
  filter_upwards [
    coefficient_add_coeFn
      (((t + ∑ i : Fin d, r i ^ 2 : ℝ) : ℂ) • f + g.operator f)
      ((2 : ℂ) • ∑ i : Fin d, u i),
    coefficient_add_coeFn (((t + ∑ i : Fin d, r i ^ 2 : ℝ) : ℂ) • f) (g.operator f),
    coefficient_smul_coeFn ((t + ∑ i : Fin d, r i ^ 2 : ℝ) : ℂ) f,
    coefficient_smul_coeFn (2 : ℂ) (∑ i : Fin d, u i),
    coefficient_sum_coeFn Finset.univ u,
    g.operator_coeFn f, hu] with ξ ha hb hc hd hs hg hu
  rw [ha, hb, hc, hd, hs, hg]
  simp_rw [hu]
  rw [← Finset.sum_mul, hnorm, hinner]
  simp only [momentumSymbol]
  push_cast
  ring

theorem sourceDenominator_coeFn (ε : ℝ≥0) (R : ℝ≥0) (t : ℝ)
    (r : Point d) (f : frequencySpace (d := d) R) :
    (frozenDenominator R (regularizationWeight ε R) t r f).val =ᵐ[volume] fun ξ =>
      (frozenDSymbol ε t r ξ : ℂ) * f.val ξ :=
  frozenDenominator_coeFn R (regularizationWeight ε R) t r f

theorem sourceDenominator_coercive (ε : ℝ≥0) (R : ℝ≥0) (t : ℝ)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (f : frequencySpace (d := d) R) :
    t * ‖f‖ ^ 2 ≤ (⟪f, frozenDenominator R (regularizationWeight ε R) t r f⟫_ℂ).re := by
  rw [coefficient_symbol_inner_eq_integral _ (frozenDSymbol ε t r) f
    (sourceDenominator_coeFn ε R t r f), ← coefficient_norm_sq_integral f,
    ← integral_const_mul]
  apply integral_mono ((coefficient_norm_sq_integrable f).const_mul t)
    (coefficient_symbol_inner_integrable _ (frozenDSymbol ε t r) f
      (sourceDenominator_coeFn ε R t r f))
  intro ξ
  exact mul_le_mul_of_nonneg_right (frozenDSymbol_ge ε t r ξ hr) (sq_nonneg _)

theorem sourceDenominator_norm_lower (ε : ℝ≥0) (R : ℝ≥0) (t : ℝ)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (f : frequencySpace (d := d) R) :
    t * ‖f‖ ≤ ‖frozenDenominator R (regularizationWeight ε R) t r f‖ := by
  by_cases hf : f = 0
  · simp only [hf, norm_zero, mul_zero, map_zero, le_refl]
  · have hnorm : 0 < ‖f‖ := norm_pos_iff.mpr hf
    have hc := (sourceDenominator_coercive ε R t r hr f).trans
      ((Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) f
        (frozenDenominator R (regularizationWeight ε R) t r f)))
    apply (mul_le_mul_iff_of_pos_right hnorm).mp
    nlinarith only [hc]

theorem sourcePenalizedDenominator_coercive (ε : ℝ≥0) (R : ℝ≥0)
    (p t l : ℝ) (ht : 0 ≤ t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (f : frequencySpace (d := d) R) :
    let D := frozenDenominator R (regularizationWeight ε R) t r
    t ^ 2 * ‖f‖ ^ 2 ≤ (⟪f, (D * D +
      (l : ℂ) • (centralCutoffWeight (d := d) p R).operator)
      f⟫_ℂ).re := by
  let D := frozenDenominator R (regularizationWeight ε R) t r
  have hD : IsSelfAdjoint D :=
    FrozenTrial.denominator_selfAdjoint (momentum R) (momentum_selfAdjoint R)
      (regularizationWeight ε R).operator (regularizationWeight ε R).operator_selfAdjoint
        t (fun i => r i)
  have hnorm := sourceDenominator_norm_lower ε R t r hr f
  have hsq : t ^ 2 * ‖f‖ ^ 2 ≤ ‖D f‖ ^ 2 := by
    change t * ‖f‖ ≤ ‖D f‖ at hnorm
    nlinarith only [hnorm, norm_nonneg (D f), mul_nonneg ht (norm_nonneg f)]
  have hpen : 0 ≤ l * (⟪f, (centralCutoffWeight p R).operator f⟫_ℂ).re :=
    mul_nonneg hl ((centralCutoffWeight p R).operator_nonnegative
      (fun ξ => FrozenTrial.centralCutoff_nonneg (‖physicalMomentum ξ‖ ^ 2 / p)) f)
  have hscale : (⟪f, (l : ℂ) • ((centralCutoffWeight p R).operator f)⟫_ℂ).re =
      l * (⟪f, (centralCutoffWeight p R).operator f⟫_ℂ).re := by
    change (⟪f.val, (l : ℂ) • ((centralCutoffWeight p R).operator f).val⟫_ℂ).re =
      l * (⟪f.val, ((centralCutoffWeight p R).operator f).val⟫_ℂ).re
    rw [inner_smul_right]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  dsimp only
  change t ^ 2 * ‖f‖ ^ 2 ≤ (⟪f, D (D f) +
    (l : ℂ) • ((centralCutoffWeight p R).operator f)⟫_ℂ).re
  rw [inner_add_right, Complex.add_re, FrozenTrial.square_re D hD, hscale]
  linarith only [hsq, hpen]

end HighDimensionalNeumannPolya.ComplexNeumann
