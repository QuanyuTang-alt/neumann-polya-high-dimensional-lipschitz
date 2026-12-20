module

public import HighDimensionalNeumannPolya.FrequencySpace
public import HighDimensionalNeumannPolya.L2Multiplier

/-!
The closed Hilbert space of coefficients supported in a frequency ball,
and bounded measurable multiplication on that actual subspace.
Symbols need only be bounded on the ball; their values elsewhere do
not affect the resulting operator.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point)

variable {d : ℕ}

def outsideBallSymbol (R : ℝ≥0) : BoundedSymbol (Point d) where
  symbol := (Metric.closedBall 0 (R : ℝ))ᶜ.indicator (fun _ => (1 : ℂ))
  measurable := measurable_const.indicator measurableSet_closedBall.compl
  bound := 1
  norm_le ξ := by
    by_cases h : ξ ∈ (Metric.closedBall 0 (R : ℝ))ᶜ <;> simp [h]

theorem frequencySpace_eq_ker (R : ℝ≥0) :
    frequencySpace (d := d) R = ((outsideBallSymbol (d := d) R).operator volume).ker := by
  ext f
  change HasFrequencySupport R f ↔ (outsideBallSymbol R).operator volume f = 0
  constructor
  · intro hf
    apply Lp.ext
    filter_upwards [hf, (outsideBallSymbol R).operator_coeFn volume f,
      Lp.coeFn_zero ℂ 2 volume] with ξ hf hm hz
    rw [hm, hz]
    by_cases h : ξ ∈ Metric.closedBall 0 (R : ℝ)
    · simp [outsideBallSymbol, h]
    · have hn : (R : ℝ) < ‖ξ‖ := by
        simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using h
      simp [hf hn]
  · intro hf
    filter_upwards [(outsideBallSymbol R).operator_coeFn volume f,
      Lp.coeFn_zero ℂ 2 volume] with ξ hm hz hn
    rw [hf, hz] at hm
    have h : ξ ∈ (Metric.closedBall 0 (R : ℝ))ᶜ := by
      simpa only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
        using hn
    simpa only [outsideBallSymbol, Set.indicator_of_mem h, one_mul, Pi.zero_apply]
      using hm.symm

theorem isClosed_frequencySpace (R : ℝ≥0) :
    IsClosed (frequencySpace (d := d) R : Set (FreeL2 d)) := by
  rw [frequencySpace_eq_ker]
  exact ContinuousLinearMap.isClosed_ker _

instance (R : ℝ≥0) : CompleteSpace (frequencySpace (d := d) R) :=
  (isClosed_frequencySpace R).isComplete.completeSpace_coe

def truncateSymbol (R : ℝ≥0) (a : Point d → ℂ) (ha : Measurable a)
    (M : ℝ≥0) (hM : ∀ ξ : Point d, ‖ξ‖ ≤ R → ‖a ξ‖ ≤ M) :
    BoundedSymbol (Point d) where
  symbol := (Metric.closedBall 0 (R : ℝ)).indicator a
  measurable := ha.indicator measurableSet_closedBall
  bound := M
  norm_le ξ := by
    by_cases h : ξ ∈ Metric.closedBall 0 (R : ℝ)
    · rw [Set.indicator_of_mem h]
      exact hM ξ (by simpa only [Metric.mem_closedBall, dist_zero_right] using h)
    · rw [Set.indicator_of_notMem h, norm_zero]
      exact M.coe_nonneg

theorem truncateSymbol_support (R : ℝ≥0) (a : Point d → ℂ) (ha : Measurable a)
    (M : ℝ≥0) (hM : ∀ ξ : Point d, ‖ξ‖ ≤ R → ‖a ξ‖ ≤ M) (f : FreeL2 d) :
    HasFrequencySupport R ((truncateSymbol R a ha M hM).operator volume f) := by
  filter_upwards [(truncateSymbol R a ha M hM).operator_coeFn volume f] with ξ hm hn
  rw [hm]
  have h : ξ ∉ Metric.closedBall 0 (R : ℝ) := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hn
  simp only [truncateSymbol, Set.indicator_of_notMem h, zero_mul]

def frequencyMultiplier (R : ℝ≥0) (a : Point d → ℂ) (ha : Measurable a)
    (M : ℝ≥0) (hM : ∀ ξ : Point d, ‖ξ‖ ≤ R → ‖a ξ‖ ≤ M) :
    frequencySpace (d := d) R →L[ℂ] frequencySpace (d := d) R :=
  (((truncateSymbol R a ha M hM).operator volume).domRestrict (frequencySpace R)).codRestrict
    (frequencySpace R) (fun f => truncateSymbol_support R a ha M hM f.val)

theorem frequencyMultiplier_coeFn (R : ℝ≥0) (a : Point d → ℂ) (ha : Measurable a)
    (M : ℝ≥0) (hM : ∀ ξ : Point d, ‖ξ‖ ≤ R → ‖a ξ‖ ≤ M)
    (f : frequencySpace (d := d) R) :
    (frequencyMultiplier R a ha M hM f).val =ᵐ[volume] fun ξ => a ξ * f.val ξ := by
  filter_upwards [(truncateSymbol R a ha M hM).operator_coeFn volume f.val,
    frequencySpace_hasSupport f] with ξ hm hf
  change (truncateSymbol R a ha M hM).operator volume f.val ξ = _
  rw [hm]
  by_cases h : ξ ∈ Metric.closedBall 0 (R : ℝ)
  · simp only [truncateSymbol, Set.indicator_of_mem h]
  · have hn : (R : ℝ) < ‖ξ‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using h
    rw [hf hn, mul_zero, mul_zero]

theorem norm_frequencyMultiplier_apply_le (R : ℝ≥0) (a : Point d → ℂ)
    (ha : Measurable a) (M : ℝ≥0)
    (hM : ∀ ξ : Point d, ‖ξ‖ ≤ R → ‖a ξ‖ ≤ M)
    (f : frequencySpace (d := d) R) :
    ‖frequencyMultiplier R a ha M hM f‖ ≤ (M : ℝ) * ‖f‖ :=
  (truncateSymbol R a ha M hM).norm_applyL2_le volume f.val

theorem frequencyMultiplier_selfAdjoint (R : ℝ≥0) (a : Point d → ℂ)
    (ha : Measurable a) (M : ℝ≥0)
    (hM : ∀ ξ : Point d, ‖ξ‖ ≤ R → ‖a ξ‖ ≤ M)
    (hre : ∀ ξ, (starRingEnd ℂ) (a ξ) = a ξ) :
    IsSelfAdjoint (frequencyMultiplier R a ha M hM) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  change ⟪(truncateSymbol R a ha M hM).operator volume f.val, g.val⟫_ℂ =
    ⟪f.val, (truncateSymbol R a ha M hM).operator volume g.val⟫_ℂ
  have ht : ∀ ξ, (starRingEnd ℂ) ((truncateSymbol R a ha M hM).symbol ξ) =
      (truncateSymbol R a ha M hM).symbol ξ := by
    intro ξ
    by_cases h : ξ ∈ Metric.closedBall 0 (R : ℝ)
    · simpa only [truncateSymbol, Set.indicator_of_mem h] using hre ξ
    · simp only [truncateSymbol, Set.indicator_of_notMem h, map_zero]
  exact ((truncateSymbol R a ha M hM).operator_selfAdjoint volume ht).isSymmetric f.val g.val

end HighDimensionalNeumannPolya.ComplexNeumann
