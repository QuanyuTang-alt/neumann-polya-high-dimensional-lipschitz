module

public import HighDimensionalNeumannPolya.GaussianHeatLoss
public import Mathlib.Algebra.Order.Floor.Ring

/-!
Uniform heat-loss scale comparison for actual finite-volume indicators.
The base time `1 / 4` matches the manuscript's physical momentum
weight `1 - exp (-|v|² / 4)`.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

theorem heatSymbol_antitone {s t : ℝ≥0} (hst : s ≤ t) (ξ : Point d) :
    heatSymbol t ξ ≤ heatSymbol s ξ := by
  unfold heatSymbol
  apply Real.exp_le_exp.mpr
  have hst' : (s : ℝ) ≤ t := hst
  exact neg_le_neg (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hst' (by positivity)) (sq_nonneg _))

theorem heatPairing_antitone {s t : ℝ≥0} (hst : s ≤ t) (f : FreeL2 d) :
    heatPairing t f ≤ heatPairing s f := by
  apply integral_mono (heatWeighted_integrable t (FourierTransform.fourier f))
    (heatWeighted_integrable s (FourierTransform.fourier f))
  intro ξ
  exact mul_le_mul_of_nonneg_right (heatSymbol_antitone hst ξ) (sq_nonneg _)

def normalizedHeatLoss (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (s : ℝ≥0) : ℝ :=
  (domainVolume (Ω : Set (Point d)) - heatPairing s (domainIndicator Ω hfinite)) /
    domainVolume (Ω : Set (Point d))

theorem normalizedHeatLoss_nonneg (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (s : ℝ≥0) :
    0 ≤ normalizedHeatLoss Ω hfinite s := by
  apply div_nonneg _ ENNReal.toReal_nonneg
  rw [← norm_domainIndicator_sq Ω hfinite]
  exact sub_nonneg.mpr (heatPairing_le_norm_sq s _)

theorem normalizedHeatLoss_mono (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {s t : ℝ≥0} (hst : s ≤ t) :
    normalizedHeatLoss Ω hfinite s ≤ normalizedHeatLoss Ω hfinite t := by
  exact div_le_div_of_nonneg_right
    (sub_le_sub_left (heatPairing_antitone hst (domainIndicator Ω hfinite)) _)
    ENNReal.toReal_nonneg

theorem normalizedHeatLoss_eq_heatLoss (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (E : ℝ) (hE : 0 < E) :
    normalizedHeatLoss Ω hfinite (heatTime d E hE) = heatLoss Ω hfinite E hE := by
  unfold normalizedHeatLoss heatLoss
  rw [sub_div, div_self (domainVolume_pos hpos hfinite).ne']

theorem normalizedHeatLoss_nat_mul_sq_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (n : ℕ) (s : ℝ≥0) :
    normalizedHeatLoss Ω hfinite ((n : ℝ≥0) ^ 2 * s) ≤
      (n : ℝ) * normalizedHeatLoss Ω hfinite s := by
  unfold normalizedHeatLoss
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (indicator_heatDeficit_nat_mul_sq_le Ω hfinite n s) ENNReal.toReal_nonneg

theorem normalizedHeatLoss_le_one_add_sqrt (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (s : ℝ≥0) :
    normalizedHeatLoss Ω hfinite s ≤
      (1 + 2 * Real.sqrt (s : ℝ)) * normalizedHeatLoss Ω hfinite (1 / 4) := by
  let n : ℕ := ⌊2 * Real.sqrt (s : ℝ)⌋₊ + 1
  have hnlo : 2 * Real.sqrt (s : ℝ) ≤ (n : ℝ) := by
    dsimp only [n]
    rw [Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one (2 * Real.sqrt (s : ℝ))).le
  have hnhi : (n : ℝ) ≤ 1 + 2 * Real.sqrt (s : ℝ) := by
    have h := Nat.floor_le (show 0 ≤ 2 * Real.sqrt (s : ℝ) by positivity)
    dsimp only [n]
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [h]
  have hstime : s ≤ (n : ℝ≥0) ^ 2 * (1 / 4) := by
    have hsq := Real.sq_sqrt s.coe_nonneg
    have hsqrt := Real.sqrt_nonneg (s : ℝ)
    change (s : ℝ) ≤ ((n : ℝ≥0) ^ 2 * (1 / 4) : ℝ≥0)
    push_cast
    nlinarith only [hnlo, hsq, hsqrt, Nat.cast_nonneg (α := ℝ) n]
  exact ((normalizedHeatLoss_mono Ω hfinite hstime).trans
    (normalizedHeatLoss_nat_mul_sq_le Ω hfinite n (1 / 4))).trans
      (mul_le_mul_of_nonneg_right hnhi (normalizedHeatLoss_nonneg Ω hfinite (1 / 4)))

end HighDimensionalNeumannPolya
