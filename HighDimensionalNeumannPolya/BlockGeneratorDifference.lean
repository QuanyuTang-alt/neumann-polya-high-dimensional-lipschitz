module

public import HighDimensionalNeumannPolya.BlockRegularization
public import HighDimensionalNeumannPolya.BlockWaveHeat
public import HighDimensionalNeumannPolya.WaveGeneratorDifference

/-!
The actual free block has operator-norm regularization error at most
`a²`, uniformly in the dimension and shell shift. The quadratic
remainder therefore has an explicit relative heat bound.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem edgeShellMultiplier_sub_norm_le {k k' : ℝ → ℝ} {C C' : ℝ}
    (h : HasEdgeBounds k C 0) (h' : HasEdgeBounds k' C' 0)
    (hk : Measurable k) (hk' : Measurable k') (t : ℝ) (b : EdgeKind)
    {M : ℝ} (hM : 0 ≤ M) (hm : ∀ x, |edgeProfile k' b x - edgeProfile k b x| ≤ M) :
    ‖edgeShellMultiplier (d := d) h' hk' t b - edgeShellMultiplier h hk t b‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [edgeShellMultiplier_coeFn h' hk' t b f,
    edgeShellMultiplier_coeFn h hk t b f,
    Lp.coeFn_sub (edgeShellMultiplier h' hk' t b f)
      (edgeShellMultiplier h hk t b f)] with ξ h₁ h₀ hsub
  change ‖(edgeShellMultiplier h' hk' t b f - edgeShellMultiplier h hk t b f) ξ‖ ≤ M * ‖f ξ‖
  rw [hsub]
  change ‖edgeShellMultiplier h' hk' t b f ξ - edgeShellMultiplier h hk t b f ξ‖ ≤ M * ‖f ξ‖
  rw [h₁, h₀, ← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hm _) (norm_nonneg _)

theorem sharpEdgeProfile_numerator (x : ℝ) :
    sharpEdgeProfile .numerator x = max x 0 ^ 2 := by
  by_cases hx : 0 ≤ x
  · simp only [sharpEdgeProfile, edgeProfile, ← pow_two, Real.sq_sqrt hx, max_eq_left hx]
    ring
  · simp only [sharpEdgeProfile, edgeProfile, Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hx),
      mul_zero, sub_zero, max_eq_right (le_of_not_ge hx), zero_pow (by decide : 2 ≠ 0)]

theorem blockFirst_norm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) :
    ‖blockOperator A 0 0 0‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  have he : blockOperator A 0 0 0 v = hilbertFirstInclusion (A v.fst) := by
    apply hilbertDouble_ext <;> simp only [blockOperator_fst, blockOperator_snd,
      zero_apply, add_zero, hilbertFirstInclusion_fst,
      hilbertFirstInclusion_snd]
  rw [he, norm_hilbertFirstInclusion]
  exact (ContinuousLinearMap.le_opNorm A v.fst).trans
    (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le H v) (norm_nonneg _))

theorem shellBlockFree_regularization_norm_le {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ‖shellBlockFree (d := d) (regularizedRoot_edgeBounds ha)
        (FrozenTrial.cutoffRoot_continuous a).measurable t -
      shellBlockFree sharpRoot_edgeBounds Real.continuous_sqrt.measurable t‖ ≤ a ^ 2 := by
  rw [shellBlockFree, shellBlockFree, blockDiagonal_sub]
  simp only [sub_self]
  apply (blockFirst_norm_le _).trans
  apply edgeShellMultiplier_sub_norm_le sharpRoot_edgeBounds (regularizedRoot_edgeBounds ha)
    Real.continuous_sqrt.measurable (FrozenTrial.cutoffRoot_continuous a).measurable
    t .numerator (sq_nonneg a)
  intro x
  change |regularizedEdgeProfile a .numerator x - sharpEdgeProfile .numerator x| ≤ a ^ 2
  rw [regularizedEdgeProfile_numerator, sharpEdgeProfile_numerator]
  exact FrozenTrial.abs_cutoffM_sub_positive_sq_le ha x

theorem hilbertSchmidtNorm_sq_le_of_bound {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {A : H →L[ℂ] K} {M : ℝ} (hM : 0 ≤ M)
    (hA : hilbertSchmidtSq A ≤ ENNReal.ofReal M) :
    hilbertSchmidtNorm A ^ 2 ≤ M := by
  rw [hilbertSchmidtNorm_sq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hA).trans_eq (ENNReal.toReal_ofReal hM)

theorem shellBlock_remainder_generator_difference_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) {a : ℝ} (ha : 0 < a)
    {w : ℝ → ℂ} (hw : Integrable w) (huw : Integrable (fun u => ‖w u‖ * |u|)) :
    let E := shellBlockPerturbation Ω sharpRoot_edgeBounds Real.continuous_sqrt.measurable t
    let hE : IsHilbertSchmidt E :=
      (shellBlockPerturbation_heat_le Ω hfinite hpos sharpRoot_edgeBounds
        Real.continuous_sqrt.measurable
          (fun x => (abs_of_nonneg (Real.sqrt_nonneg x)).le) hd ht ht1).trans_lt
          ENNReal.ofReal_lt_top
    ‖weightedWaveRemainder w
        (shellBlockFree (regularizedRoot_edgeBounds ha)
          (FrozenTrial.cutoffRoot_continuous a).measurable t) E hE -
      weightedWaveRemainder w
        (shellBlockFree sharpRoot_edgeBounds Real.continuous_sqrt.measurable t) E hE‖ ≤
      (∫ u, ‖w u‖ * |u|) * a ^ 2 * shellBlockPerturbationHeatConstant 1 *
        relativeHeatMass Ω hfinite / 2 := by
  dsimp only
  have hbound := shellBlockPerturbation_heat_le Ω hfinite hpos sharpRoot_edgeBounds
    Real.continuous_sqrt.measurable (fun x => (abs_of_nonneg (Real.sqrt_nonneg x)).le) hd ht ht1
  have hreal := hilbertSchmidtNorm_sq_le_of_bound
    (mul_nonneg (shellBlockPerturbationHeatConstant_nonneg 1)
      (relativeHeatMass_nonneg Ω hfinite hpos hd)) hbound
  apply (weightedWaveRemainder_sub_generators_norm_le hw huw
    (shellBlockFree_selfAdjoint sharpRoot_edgeBounds Real.continuous_sqrt.measurable t)
    (shellBlockFree_selfAdjoint (regularizedRoot_edgeBounds ha)
      (FrozenTrial.cutoffRoot_continuous a).measurable t)
    (shellBlockPerturbation_selfAdjoint Ω sharpRoot_edgeBounds
      Real.continuous_sqrt.measurable t) (hbound.trans_lt ENNReal.ofReal_lt_top)).trans
  calc
    _ ≤ (∫ u, ‖w u‖ * |u|) * a ^ 2 *
        (shellBlockPerturbationHeatConstant 1 * relativeHeatMass Ω hfinite) / 2 := by
      gcongr
      exact shellBlockFree_regularization_norm_le ha t
    _ = _ := by ring

end HighDimensionalNeumannPolya
