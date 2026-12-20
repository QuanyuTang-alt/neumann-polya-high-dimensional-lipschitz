module

public import HighDimensionalNeumannPolya.BlockHeat
public import HighDimensionalNeumannPolya.WaveRemainder
public import HighDimensionalNeumannPolya.WaveCommutator
public import HighDimensionalNeumannPolya.WaveFunctionalCalculus

/-!
Actual block wave remainder and commutator bounds by the manuscript's
relative heat mass. These are uniform preparatory trace bounds, not
the sharp Neumann counting theorem.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem shellBlockPerturbationHeatConstant_nonneg (C : ℝ) :
    0 ≤ shellBlockPerturbationHeatConstant C := by
  have h₁ := weightedEdgeHeatConstant_nonneg C 0 3
  have h₂ := weightedEdgeHeatConstant_nonneg (edgeProfileConstant C .xroot) 1 1
  have h₃ := (midpointConstant_pos 2).le
  have h₄ := (midpointHeatConstant_pos 2).le
  have h₅ := weightedEdgeHeatConstant_nonneg (edgeProfileConstant C .square) 1 1
  have h₆ := weightedEdgeHeatConstant_nonneg
    (edgeProfileConstant C .numerator) (edgeProfileDegree .numerator) 0
  unfold shellBlockPerturbationHeatConstant shellNumeratorCommutatorHeatConstant
    wholeSpacePerturbationConstant
  positivity

theorem shellBlock_wave_remainder_traceNorm_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d)))
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hroot : ∀ x, |k x| ≤ Real.sqrt x) (hd : 4 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (u : ℝ) :
    traceNorm (operatorWave (shellBlockNumerator Ω h hk t) u -
      operatorWave (shellBlockFree (d := d) h hk t) u -
      waveLinearTerm (shellBlockFree (d := d) h hk t)
        (shellBlockPerturbation Ω h hk t) u) ≤
      u ^ 2 / 2 * shellBlockPerturbationHeatConstant C * relativeHeatMass Ω hfinite := by
  have hbound := shellBlockPerturbation_heat_le Ω hfinite hpos h hk hroot hd ht ht1
  have hE : IsHilbertSchmidt (shellBlockPerturbation Ω h hk t) :=
    hbound.trans_lt ENNReal.ofReal_lt_top
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [ENNReal.toReal_ofReal (mul_nonneg (shellBlockPerturbationHeatConstant_nonneg C)
    (relativeHeatMass_nonneg Ω hfinite hpos hd))] at hreal
  have hsum : shellBlockFree (d := d) h hk t + shellBlockPerturbation Ω h hk t =
      shellBlockNumerator Ω h hk t := by
    rw [shellBlockPerturbation]
    abel
  have hT := wave_remainder_traceNorm_le (shellBlockFree_selfAdjoint (d := d) h hk t)
    (shellBlockPerturbation_selfAdjoint Ω h hk t) hE u
  rw [hsum] at hT
  exact hT.trans ((mul_le_mul_of_nonneg_left hreal (by positivity)).trans_eq (by ring))

theorem shellBlock_wave_commutator_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d)))
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hd : 4 ≤ d) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (u : ℝ) :
    hilbertSchmidtSq (operatorWave (shellBlockFree (d := d) h hk t) u *
      positionBlockProjection Ω - positionBlockProjection Ω *
        operatorWave (shellBlockFree (d := d) h hk t) u) ≤
      ENNReal.ofReal (u ^ 2 * 4 * shellNumeratorCommutatorHeatConstant C *
        relativeHeatMass Ω hfinite) := by
  have hneg : shellBlockFree (d := d) h hk t * positionBlockProjection Ω -
      positionBlockProjection Ω * shellBlockFree (d := d) h hk t =
      -(positionBlockProjection Ω * shellBlockFree (d := d) h hk t -
        shellBlockFree (d := d) h hk t * positionBlockProjection Ω) := by abel
  have hbound := shellProjectionFreeCommutator_heat_le Ω hfinite hpos h hk hd ht ht1
  have hC : IsHilbertSchmidt (shellBlockFree (d := d) h hk t * positionBlockProjection Ω -
      positionBlockProjection Ω * shellBlockFree (d := d) h hk t) := by
    rw [IsHilbertSchmidt, hneg, hilbertSchmidtSq_neg]
    exact hbound.trans_lt ENNReal.ofReal_lt_top
  apply (waveCommutator_hilbertSchmidtSq_le
    (shellBlockFree_selfAdjoint (d := d) h hk t) (positionBlockProjection Ω) hC u).trans
  rw [hneg, hilbertSchmidtSq_neg]
  apply (mul_le_mul_right hbound (ENNReal.ofReal (u ^ 2))).trans_eq
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  ring

theorem shellBlock_fourier_remainder_traceNorm_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d)))
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hroot : ∀ x, |k x| ≤ Real.sqrt x) (hd : 4 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {w : ℝ → ℂ} (hw : Integrable w) (hwc : Continuous w) :
    traceNorm (cfc (scalarFourierTest w) (shellBlockNumerator Ω h hk t) -
      cfc (scalarFourierTest w) (shellBlockFree (d := d) h hk t) -
      operatorFourierLinear w (shellBlockFree (d := d) h hk t)
        (shellBlockPerturbation Ω h hk t)) ≤
      (∫ u, ‖w u‖) / 2 * shellBlockPerturbationHeatConstant C * relativeHeatMass Ω hfinite := by
  have hbound := shellBlockPerturbation_heat_le Ω hfinite hpos h hk hroot hd ht ht1
  have hE : IsHilbertSchmidt (shellBlockPerturbation Ω h hk t) :=
    hbound.trans_lt ENNReal.ofReal_lt_top
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [ENNReal.toReal_ofReal (mul_nonneg (shellBlockPerturbationHeatConstant_nonneg C)
    (relativeHeatMass_nonneg Ω hfinite hpos hd))] at hreal
  have hsum : shellBlockFree (d := d) h hk t + shellBlockPerturbation Ω h hk t =
      shellBlockNumerator Ω h hk t := by
    rw [shellBlockPerturbation]
    abel
  have hT := scalarFourierTest_cfc_remainder_traceNorm_le hw hwc
    (shellBlockFree_selfAdjoint (d := d) h hk t)
    (shellBlockPerturbation_selfAdjoint Ω h hk t) hE
  rw [hsum] at hT
  apply hT.trans
  calc
    _ = ((∫ u, ‖w u‖) / 2) * (hilbertSchmidtSq (shellBlockPerturbation Ω h hk t)).toReal := by ring
    _ ≤ ((∫ u, ‖w u‖) / 2) *
        (shellBlockPerturbationHeatConstant C * relativeHeatMass Ω hfinite) :=
      mul_le_mul_of_nonneg_left hreal (div_nonneg (integral_nonneg fun _ => norm_nonneg _) (by norm_num))
    _ = _ := by ring

end HighDimensionalNeumannPolya
