module

public import HighDimensionalNeumannPolya.FrequencyProjection
public import HighDimensionalNeumannPolya.KernelRowOperations
public import HighDimensionalNeumannPolya.HilbertSchmidt

/-!
Compression to the actual closed coefficient space. Bounded Fourier
multipliers intertwine inclusion and frequency projection, so their
commutators compress without an additional error term.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point)

variable {d : ℕ}

def frequencyCompression (R : ℝ≥0) (A : FreeL2 d →L[ℂ] FreeL2 d) :
    frequencySpace (d := d) R →L[ℂ] frequencySpace (d := d) R :=
  (frequencyProjection R).comp (A.comp (coefficientInclusion R))

def coefficientSymbolMultiplier (R : ℝ≥0) (m : BoundedSymbol (Point d)) :
    frequencySpace (d := d) R →L[ℂ] frequencySpace (d := d) R :=
  frequencyMultiplier R m.symbol m.measurable m.bound (fun ξ _ => m.norm_le ξ)

theorem coefficientSymbolMultiplier_coeFn (R : ℝ≥0) (m : BoundedSymbol (Point d))
    (f : frequencySpace (d := d) R) :
    (coefficientSymbolMultiplier R m f).val =ᵐ[volume]
      fun ξ => m.symbol ξ * f.val ξ :=
  frequencyMultiplier_coeFn R _ _ _ _ f

theorem multiplier_comp_coefficientInclusion (R : ℝ≥0) (m : BoundedSymbol (Point d)) :
    (m.operator volume).comp (coefficientInclusion R) =
      (coefficientInclusion R).comp (coefficientSymbolMultiplier R m) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  exact (m.operator_coeFn volume f.val).trans
    (coefficientSymbolMultiplier_coeFn R m f).symm

theorem frequencyProjection_comp_multiplier (R : ℝ≥0) (m : BoundedSymbol (Point d)) :
    (frequencyProjection R).comp (m.operator volume) =
      (coefficientSymbolMultiplier R m).comp (frequencyProjection R) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [frequencyProjection_coeFn R (m.operator volume f),
    coefficientSymbolMultiplier_coeFn R m (frequencyProjection R f),
    m.operator_coeFn volume f, frequencyProjection_coeFn R f] with ξ hp hc hm hf
  change (frequencyProjection R (m.operator volume f)).val ξ =
    (coefficientSymbolMultiplier R m (frequencyProjection R f)).val ξ
  rw [hp, hc, hf]
  by_cases hξ : ξ ∈ Metric.closedBall 0 (R : ℝ)
  · rw [indicator_of_mem hξ, indicator_of_mem hξ, hm]
  · rw [indicator_of_notMem hξ, indicator_of_notMem hξ, mul_zero]

theorem frequencyProjection_comp_coefficientInclusion (R : ℝ≥0) :
    (frequencyProjection (d := d) R).comp (coefficientInclusion R) =
      ContinuousLinearMap.id ℂ (frequencySpace (d := d) R) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [frequencyProjection_coeFn R f.val, frequencySpace_hasSupport f]
    with ξ hp hf
  change (frequencyProjection R f.val).val ξ = f.val ξ
  rw [hp]
  by_cases hξ : ξ ∈ Metric.closedBall 0 (R : ℝ)
  · rw [indicator_of_mem hξ]
  · rw [indicator_of_notMem hξ]
    exact (hf (by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hξ)).symm

theorem frequencyCompression_multiplier (R : ℝ≥0) (m : BoundedSymbol (Point d)) :
    frequencyCompression R (m.operator volume) = coefficientSymbolMultiplier R m := by
  rw [frequencyCompression, multiplier_comp_coefficientInclusion,
    ← ContinuousLinearMap.comp_assoc, frequencyProjection_comp_coefficientInclusion,
    ContinuousLinearMap.id_comp]

theorem frequencyCompression_add (R : ℝ≥0) (A B : FreeL2 d →L[ℂ] FreeL2 d) :
    frequencyCompression R (A + B) =
      frequencyCompression R A + frequencyCompression R B := by
  simp only [frequencyCompression, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_add]

theorem frequencyCompression_sub (R : ℝ≥0) (A B : FreeL2 d →L[ℂ] FreeL2 d) :
    frequencyCompression R (A - B) =
      frequencyCompression R A - frequencyCompression R B := by
  simp only [frequencyCompression, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.comp_sub]

theorem frequencyCompression_smul (R : ℝ≥0) (c : ℂ) (A : FreeL2 d →L[ℂ] FreeL2 d) :
    frequencyCompression R (c • A) = c • frequencyCompression R A := by
  simp only [frequencyCompression, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul]

theorem frequencyCompression_multiplier_left (R : ℝ≥0) (m : BoundedSymbol (Point d))
    (A : FreeL2 d →L[ℂ] FreeL2 d) :
    frequencyCompression R ((m.operator volume).comp A) =
      (coefficientSymbolMultiplier R m).comp (frequencyCompression R A) := by
  simp only [frequencyCompression]
  rw [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc,
    frequencyProjection_comp_multiplier]
  simp only [ContinuousLinearMap.comp_assoc]

theorem frequencyCompression_multiplier_right (R : ℝ≥0) (m : BoundedSymbol (Point d))
    (A : FreeL2 d →L[ℂ] FreeL2 d) :
    frequencyCompression R (A.comp (m.operator volume)) =
      (frequencyCompression R A).comp (coefficientSymbolMultiplier R m) := by
  simp only [frequencyCompression]
  rw [ContinuousLinearMap.comp_assoc, multiplier_comp_coefficientInclusion]
  simp only [ContinuousLinearMap.comp_assoc]

theorem frequencyCompression_sandwich (R : ℝ≥0) (l r : BoundedSymbol (Point d))
    (A : FreeL2 d →L[ℂ] FreeL2 d) :
    frequencyCompression R ((l.operator volume).comp (A.comp (r.operator volume))) =
      (coefficientSymbolMultiplier R l).comp
        ((frequencyCompression R A).comp (coefficientSymbolMultiplier R r)) := by
  rw [frequencyCompression_multiplier_left, frequencyCompression_multiplier_right]

theorem frequencyCompression_commutator (R : ℝ≥0) (m : BoundedSymbol (Point d))
    (A : FreeL2 d →L[ℂ] FreeL2 d) :
    frequencyCompression R (multiplierCommutator m A) =
      (coefficientSymbolMultiplier R m).comp (frequencyCompression R A) -
        (frequencyCompression R A).comp (coefficientSymbolMultiplier R m) := by
  rw [multiplierCommutator, frequencyCompression_sub,
    frequencyCompression_multiplier_left, frequencyCompression_multiplier_right]

theorem frequencyCompression_positionProjection (Ω : Opens (Point d)) (R : ℝ≥0) :
    frequencyCompression R (positionProjection Ω) =
      FrozenTrial.gram (coefficientRestriction Ω R) :=
  (coefficientGram_eq_projection Ω R).symm

theorem norm_frequencyProjection_apply_le (R : ℝ≥0) (f : FreeL2 d) :
    ‖frequencyProjection R f‖ ≤ ‖f‖ :=
  (frequencyBallSymbol R).norm_applyL2_le volume f |>.trans_eq (by
    change (1 : ℝ) * ‖f‖ = ‖f‖
    rw [one_mul])

theorem norm_frequencyProjection_le (R : ℝ≥0) :
    ‖frequencyProjection (d := d) R‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun f => by
    simpa only [one_mul] using norm_frequencyProjection_apply_le R f)

theorem norm_coefficientInclusion_le (R : ℝ≥0) :
    ‖coefficientInclusion (d := d) R‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun f => by
    change ‖f.val‖ ≤ (1 : ℝ) * ‖f.val‖
    rw [one_mul])

theorem frequencyCompression_hilbertSchmidtSq_le (R : ℝ≥0)
    (A : FreeL2 d →L[ℂ] FreeL2 d) :
    hilbertSchmidtSq (frequencyCompression R A) ≤ hilbertSchmidtSq A := by
  apply iSup_le
  intro n
  apply iSup_le
  intro e
  apply iSup_le
  intro he
  have he' : Orthonormal ℂ (fun i : Fin n => (e i).val) := ⟨he.1, he.2⟩
  apply (ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_frequencyProjection_apply_le R (A (e i).val))
      2)).trans
  exact finite_sum_le_hilbertSchmidtSq A (fun i => (e i).val) he'

end HighDimensionalNeumannPolya.ComplexNeumann
