module

public import HighDimensionalNeumannPolya.SmallDisplacement
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Dyadic summation at the square-root edge. The logarithmic small-frequency
moment is bounded relative to the actual indicator heat loss.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

def dyadicRadius (q : ℝ) (n : ℕ) : ℝ := q * (1 / 2 : ℝ) ^ n

theorem dyadicRadius_pos {q : ℝ} (hq : 0 < q) (n : ℕ) :
    0 < dyadicRadius q n :=
  mul_pos hq (pow_pos (by norm_num) _)

theorem dyadicRadius_le {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    dyadicRadius q n ≤ q := by
  exact mul_le_of_le_one_right hq (pow_le_one₀ (by norm_num) (by norm_num))

theorem hasSum_weightedGeometric {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 2) * r ^ n)
      (r / (1 - r) ^ 2 + 2 * (1 - r)⁻¹) := by
  have hn := hasSum_coe_mul_geometric_of_norm_lt_one
    (show ‖r‖ < 1 by simpa only [Real.norm_eq_abs, abs_of_nonneg hr] using hr1)
  have hg := (hasSum_geometric_of_lt_one hr hr1).mul_left 2
  simpa only [add_mul] using hn.add hg

theorem hasSum_weightedHalf :
    HasSum (fun n : ℕ => ((n : ℝ) + 2) * (1 / 2 : ℝ) ^ n) 6 := by
  convert hasSum_weightedGeometric (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) using 1
  norm_num

theorem log_dyadicRatio_le {q r : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hr : 0 < r) {n : ℕ} (hn : dyadicRadius q (n + 1) < r) :
    Real.log (2 / r) ≤ ((n : ℝ) + 2) * Real.log (2 / q) := by
  have hratio : 2 / r ≤ 2 / dyadicRadius q (n + 1) :=
    div_le_div_of_nonneg_left (by norm_num) (dyadicRadius_pos hq _) hn.le
  have hlog := Real.log_le_log (by positivity : 0 < 2 / r) hratio
  have hdecomp : Real.log (2 / dyadicRadius q (n + 1)) =
      Real.log (2 / q) + ((n : ℝ) + 1) * Real.log 2 := by
    unfold dyadicRadius
    rw [Real.log_div (by norm_num) (mul_pos hq (pow_pos (by norm_num) _)).ne',
      Real.log_mul hq.ne' (pow_pos (by norm_num) _).ne',
      Real.log_pow, Real.log_div one_ne_zero (by norm_num), Real.log_one,
      Real.log_div (by norm_num) hq.ne', Nat.cast_add, Nat.cast_one]
    ring
  have hbase : Real.log 2 ≤ Real.log (2 / q) := by
    apply Real.log_le_log (by norm_num)
    apply (le_div_iff₀ hq).mpr
    linarith only [hq1]
  rw [hdecomp] at hlog
  have hm := mul_le_mul_of_nonneg_left hbase (show 0 ≤ (n : ℝ) + 1 by positivity)
  linarith only [hlog, hm]

def logDisplacementProfile (q : ℝ) (ξ : Point d) : ℝ :=
  {v : Point d | 0 < momentumLength v ∧ momentumLength v ≤ q}.indicator
    (fun v => momentumLength v ^ 2 * Real.log (2 / momentumLength v)) ξ

def dyadicDisplacementTerm (q : ℝ) (n : ℕ) (ξ : Point d) : ℝ :=
  ((n : ℝ) + 2) * Real.log (2 / q) * smallDisplacementProfile (dyadicRadius q n) ξ

theorem log_base_nonneg {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    0 ≤ Real.log (2 / q) := by
  apply (Real.log_pos _).le
  apply (lt_div_iff₀ hq).mpr
  linarith only [hq1]

theorem dyadicDisplacementTerm_nonneg {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (n : ℕ) (ξ : Point d) : 0 ≤ dyadicDisplacementTerm q n ξ := by
  exact mul_nonneg (mul_nonneg (by positivity) (log_base_nonneg hq hq1))
    (smallDisplacementProfile_nonneg _ ξ)

theorem dyadicDisplacementTerm_le {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (n : ℕ) (ξ : Point d) :
    dyadicDisplacementTerm q n ξ ≤
      (Real.log (2 / q) * q ^ 2) * (((n : ℝ) + 2) * (1 / 4 : ℝ) ^ n) := by
  have h := mul_le_mul_of_nonneg_left
    (smallDisplacementProfile_le_sq (dyadicRadius q n) ξ)
    (mul_nonneg (show 0 ≤ (n : ℝ) + 2 by positivity) (log_base_nonneg hq hq1))
  have hs : dyadicRadius q n ^ 2 = q ^ 2 * (1 / 4 : ℝ) ^ n := by
    unfold dyadicRadius
    rw [mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul]
    norm_num
  change ((n : ℝ) + 2) * Real.log (2 / q) *
    smallDisplacementProfile (dyadicRadius q n) ξ ≤ _
  rw [hs] at h
  nlinarith only [h]

theorem summable_dyadicDisplacementTerm {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (ξ : Point d) : Summable (fun n => dyadicDisplacementTerm q n ξ) := by
  exact Summable.of_nonneg_of_le (fun n => dyadicDisplacementTerm_nonneg hq hq1 n ξ)
    (fun n => dyadicDisplacementTerm_le hq hq1 n ξ)
    ((hasSum_weightedGeometric (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).summable.mul_left _)

theorem logDisplacementProfile_le_dyadic {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (ξ : Point d) :
    logDisplacementProfile q ξ ≤ ∑' n, dyadicDisplacementTerm q n ξ := by
  by_cases h : 0 < momentumLength ξ ∧ momentumLength ξ ≤ q
  · obtain ⟨n, hnlo, hnhi⟩ := exists_nat_pow_near_of_lt_one
      (div_pos h.1 hq) ((div_le_one hq).mpr h.2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hnlo' : dyadicRadius q (n + 1) < momentumLength ξ := by
      simpa only [dyadicRadius, mul_comm] using (lt_div_iff₀ hq).mp hnlo
    have hnhi' : momentumLength ξ ≤ dyadicRadius q n := by
      have hh := (div_le_iff₀ hq).mp hnhi
      simpa only [dyadicRadius, mul_comm] using hh
    calc
      _ ≤ dyadicDisplacementTerm q n ξ := by
        rw [logDisplacementProfile, indicator_of_mem h, dyadicDisplacementTerm,
          smallDisplacementProfile, indicator_of_mem hnhi']
        have hl := mul_le_mul_of_nonneg_left
          (log_dyadicRatio_le hq hq1 h.1 hnlo') (sq_nonneg (momentumLength ξ))
        nlinarith only [hl]
      _ ≤ _ := (summable_dyadicDisplacementTerm hq hq1 ξ).le_tsum n
        (fun j _ => dyadicDisplacementTerm_nonneg hq hq1 j ξ)
  · rw [logDisplacementProfile, indicator_of_notMem h]
    exact tsum_nonneg fun n => dyadicDisplacementTerm_nonneg hq hq1 n ξ

theorem measurable_logDisplacementProfile (q : ℝ) :
    Measurable (logDisplacementProfile (d := d) q) := by
  exact ((continuous_momentumLength.pow 2).measurable.mul
    (Real.measurable_log.comp (measurable_const.div continuous_momentumLength.measurable))).indicator
      ((isOpen_lt continuous_const continuous_momentumLength).measurableSet.inter
        (isClosed_le continuous_momentumLength continuous_const).measurableSet)

theorem logDisplacementProfile_nonneg {q : ℝ} (hq1 : q ≤ 1) (ξ : Point d) :
    0 ≤ logDisplacementProfile q ξ := by
  unfold logDisplacementProfile
  apply indicator_nonneg
  intro v hv
  apply mul_nonneg (sq_nonneg _)
  apply (Real.log_pos _).le
  apply (lt_div_iff₀ hv.1).mpr
  linarith only [hv.2, hq1]

theorem measurable_dyadicDisplacementTerm (q : ℝ) (n : ℕ) :
    Measurable (dyadicDisplacementTerm (d := d) q n) :=
  measurable_const.mul (measurable_smallDisplacementProfile _)

theorem hasSum_weightedQuarter :
    HasSum (fun n : ℕ => ((n : ℝ) + 2) * (1 / 4 : ℝ) ^ n) (28 / 9) := by
  convert hasSum_weightedGeometric (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) using 1
  norm_num

theorem dyadicDisplacementSum_le {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (ξ : Point d) :
    (∑' n, dyadicDisplacementTerm q n ξ) ≤ Real.log (2 / q) * q ^ 2 * (28 / 9) := by
  exact (Summable.tsum_le_tsum (fun n => dyadicDisplacementTerm_le hq hq1 n ξ)
    (summable_dyadicDisplacementTerm hq hq1 ξ)
    (hasSum_weightedQuarter.summable.mul_left _)).trans_eq
      ((hasSum_weightedQuarter.mul_left _).tsum_eq)

theorem integrable_dyadicDisplacementSum (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    Integrable (fun ξ => ∑' n, dyadicDisplacementTerm q n ξ) (indicatorSpectrum Ω hfinite) := by
  let := indicatorSpectrum_isProbability Ω hfinite hpos
  apply (integrable_const (Real.log (2 / q) * q ^ 2 * (28 / 9))).mono'
  · exact (Measurable.tsum (fun n => measurable_dyadicDisplacementTerm q n)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (tsum_nonneg fun n => dyadicDisplacementTerm_nonneg hq hq1 n ξ)]
      exact dyadicDisplacementSum_le hq hq1 ξ

theorem integrable_logDisplacementProfile (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    Integrable (logDisplacementProfile q) (indicatorSpectrum Ω hfinite) := by
  apply (integrable_dyadicDisplacementSum Ω hfinite hpos hq hq1).mono'
  · exact (measurable_logDisplacementProfile q).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (logDisplacementProfile_nonneg hq1 ξ)]
      exact logDisplacementProfile_le_dyadic hq hq1 ξ

theorem integrable_dyadicDisplacementTerm (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (q : ℝ) (n : ℕ) :
    Integrable (dyadicDisplacementTerm q n) (indicatorSpectrum Ω hfinite) :=
  (integrable_smallDisplacementProfile Ω hfinite hpos (dyadicRadius q n)).const_mul _

theorem integral_dyadicDisplacementTerm_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (n : ℕ) :
    (∫ ξ, dyadicDisplacementTerm q n ξ ∂indicatorSpectrum Ω hfinite) ≤
      (6 * q * Real.log (2 / q) * normalizedHeatLoss Ω hfinite (1 / 4)) *
        (((n : ℝ) + 2) * (1 / 2 : ℝ) ^ n) := by
  change (∫ ξ, (((n : ℝ) + 2) * Real.log (2 / q)) *
    smallDisplacementProfile (dyadicRadius q n) ξ ∂indicatorSpectrum Ω hfinite) ≤ _
  rw [integral_const_mul]
  have h := mul_le_mul_of_nonneg_left
    (smallDisplacementMoment_le Ω hfinite hpos (dyadicRadius_pos hq n)
      ((dyadicRadius_le hq.le n).trans hq1))
    (mul_nonneg (show 0 ≤ (n : ℝ) + 2 by positivity) (log_base_nonneg hq hq1))
  calc
    _ ≤ ((n : ℝ) + 2) * Real.log (2 / q) *
        (6 * dyadicRadius q n * normalizedHeatLoss Ω hfinite (1 / 4)) := h
    _ = _ := by unfold dyadicRadius; ring

theorem summable_integral_norm_dyadicDisplacementTerm (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    Summable (fun n => ∫ ξ, ‖dyadicDisplacementTerm q n ξ‖ ∂indicatorSpectrum Ω hfinite) := by
  have he (n : ℕ) :
      (∫ ξ, ‖dyadicDisplacementTerm q n ξ‖ ∂indicatorSpectrum Ω hfinite) =
        ∫ ξ, dyadicDisplacementTerm q n ξ ∂indicatorSpectrum Ω hfinite := by
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (dyadicDisplacementTerm_nonneg hq hq1 _ _)]
  simp_rw [he]
  exact Summable.of_nonneg_of_le (fun n => integral_nonneg
    (fun ξ => dyadicDisplacementTerm_nonneg hq hq1 n ξ))
    (fun n => integral_dyadicDisplacementTerm_le Ω hfinite hpos hq hq1 n)
    (hasSum_weightedHalf.summable.mul_left _)

theorem logDisplacementMoment_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    (∫ ξ, logDisplacementProfile q ξ ∂indicatorSpectrum Ω hfinite) ≤
      36 * q * Real.log (2 / q) * normalizedHeatLoss Ω hfinite (1 / 4) := by
  have hsumNorm := summable_integral_norm_dyadicDisplacementTerm Ω hfinite hpos hq hq1
  have hsum := hsumNorm.of_norm_bounded (fun n =>
    norm_integral_le_integral_norm (fun ξ => dyadicDisplacementTerm q n ξ))
  calc
    _ ≤ ∫ ξ, (∑' n, dyadicDisplacementTerm q n ξ) ∂indicatorSpectrum Ω hfinite :=
      integral_mono (integrable_logDisplacementProfile Ω hfinite hpos hq hq1)
        (integrable_dyadicDisplacementSum Ω hfinite hpos hq hq1)
        (logDisplacementProfile_le_dyadic hq hq1)
    _ = ∑' n, ∫ ξ, dyadicDisplacementTerm q n ξ ∂indicatorSpectrum Ω hfinite :=
      (integral_tsum_of_summable_integral_norm
        (integrable_dyadicDisplacementTerm Ω hfinite hpos q) hsumNorm).symm
    _ ≤ ∑' n : ℕ, (6 * q * Real.log (2 / q) * normalizedHeatLoss Ω hfinite (1 / 4)) *
        (((n : ℝ) + 2) * (1 / 2 : ℝ) ^ n) :=
      Summable.tsum_le_tsum (integral_dyadicDisplacementTerm_le Ω hfinite hpos hq hq1)
        hsum (hasSum_weightedHalf.summable.mul_left _)
    _ = (6 * q * Real.log (2 / q) * normalizedHeatLoss Ω hfinite (1 / 4)) * 6 :=
      (hasSum_weightedHalf.mul_left _).tsum_eq
    _ = _ := by ring

end HighDimensionalNeumannPolya
