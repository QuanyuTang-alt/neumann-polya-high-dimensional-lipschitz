module

public import HighDimensionalNeumannPolya.SharpWeightedVariance
public import HighDimensionalNeumannPolya.SharpSlopeDouble
public import HighDimensionalNeumannPolya.SharpMomentJensen
public import HighDimensionalNeumannPolya.SharpTruncatedGain

/-!
Uniform one-sided high-energy bound on the zero-shift relative moment.
This version suffices to discard the upper cutoff in Section 15.
The proof uses the spectral decomposition of C and a scalar quadratic
remainder in place of a Fourier norm estimate for the second derivative.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann FrozenTrial

variable {d : ℕ} {Ω : Opens (Point d)} {T : ℝ}

def sharpHighConstant : ℝ :=
  sharpEdgeConstant + momentSlopeConstant * sharpDoubleTraceConstant +
    transitionDerivativeBound * sharpDefectConstant

theorem sharpHighConstant_nonneg : 0 ≤ sharpHighConstant :=
  add_nonneg (add_nonneg sharpEdgeConstant_nonneg
    (mul_nonneg momentSlopeConstant_pos.le sharpDoubleTraceConstant_pos.le))
      (mul_nonneg transitionDerivativeBound_pos.le sharpDefectConstant_nonneg)

theorem TraceEigenbasis.high_moment_diagonal (e : TraceEigenbasis (sharpC Ω))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hT : 0 < T) (i : e.ι) :
    realDiagonal (realTestOperator (truncatedMoment T) (sharpZ Ω)) (e.b i) ≤
      realDiagonal (sharpC Ω * momentMultiplier d hT) (e.b i) +
      1 / T * (e.val i * e.varianceEntry i) +
      momentSlope T (e.val i ^ 2) * realDiagonal (momentumDoubleCommutator 0 (sharpC Ω)) (e.b i) +
      transitionDerivativeBound / T ^ 2 *
        ‖sharpZ Ω (e.b i) - ((e.val i ^ 2 : ℝ) : ℂ) • e.b i‖ ^ 2 := by
  have hu := realDiagonal_quadratic_remainder (sharpZ_isTraceClass Ω hfinite)
    (sharpZ_selfAdjoint Ω) (truncatedMoment_smooth T).continuous
    (truncatedMoment_upper T (e.val i ^ 2)) (e.norm_eq_one i)
  rw [e.diagonal_sharpZ] at hu
  have hm := e.momentCompression_ge hT i
  have hs := mul_le_mul_of_nonneg_right
    (momentSlope_le_div hT (e.nonneg (sharpC_positive Ω) i)) (e.varianceEntry_nonneg i)
  rw [show e.val i / T * e.varianceEntry i = 1 / T * (e.val i * e.varianceEntry i) by ring] at hs
  linarith only [hu, hm, hs]

theorem sharpRelative_high (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) (hT : 1 ≤ T) :
    sharpRelative Ω (truncatedMoment T) ≤ sharpHighConstant / T * relativeHeatMass Ω hfinite := by
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  let e := sharpBasis Ω hfinite
  let B := relativeHeatMass Ω hfinite
  let D := momentumDoubleCommutator 0 (sharpC Ω)
  let w := fun i => momentSlope T (e.val i ^ 2)
  have hw (i) : 0 ≤ w i ∧ w i ≤ 1 := ⟨momentSlope_nonneg _ _, momentSlope_le _ _⟩
  have hc := sharpC_isTraceClass Ω hfinite
  have hD : IsTraceClass D := (momentumDoubleCommutator_trace_zero 0 hc).1
  have hG : IsTraceClass (sharpC Ω * momentMultiplier d hT₀) := hc.comp_right _
  have hZ := realTestOperator_isTraceClass (sharpZ_isTraceClass Ω hfinite) (sharpZ_selfAdjoint Ω)
    (truncatedMoment_smooth T).continuous (truncatedMoment_zero_nhds hT₀)
  obtain ⟨v, hv, hvb⟩ := e.hasSum_weighted_variance hfinite hpos hd
  obtain ⟨r, hr, hrb⟩ := e.hasSum_sharp_defect hfinite hpos hd
  have hds := (summable_weighted_diagonal e.b w hw hD).hasSum
  have hu := hasSum_le (e.high_moment_diagonal hfinite hT₀) (hasSum_realDiagonal hZ e.b)
    ((((hasSum_realDiagonal hG e.b).add (hv.mul_left (1 / T))).add hds).add
      (hr.mul_left (transitionDerivativeBound / T ^ 2)))
  rw [operatorTrace_sharpC_moment Ω hfinite hT₀] at hu
  have h₁ := mul_le_mul_of_nonneg_left hvb (by positivity : 0 ≤ 1 / T)
  have h₂ : (∑' i, w i * realDiagonal D (e.b i)) ≤
      momentSlopeConstant / T * (sharpDoubleTraceConstant * B) :=
    e.momentSlope_double_le hfinite hpos hd hT₀
  have h₃ : transitionDerivativeBound / T ^ 2 * r ≤
      transitionDerivativeBound / T * (sharpDefectConstant * B) := by
    have hD₀ := transitionDerivativeBound_pos
    have hB := relativeHeatMass_nonneg Ω hfinite hpos hd
    refine le_trans (mul_le_mul_of_nonneg_left hrb (by positivity)) ?_
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hD₀.le hT₀ (by nlinarith))
      (mul_nonneg sharpDefectConstant_nonneg hB)
  rw [sharpRelative]
  have hsum := add_le_add (add_le_add h₁ h₂) h₃
  simp only [div_eq_mul_inv] at hu hsum ⊢
  unfold sharpHighConstant
  dsimp only [B] at hsum
  linarith only [hu, hsum]

theorem NormalizedDomain.normalized_high (X : NormalizedDomain) (hd : 4 ≤ X.d) (hT : 1 ≤ T) :
    X.relative (truncatedMoment T) / X.B ≤ sharpHighConstant / T := by
  rw [div_le_iff₀ X.B_pos, X.B_eq]
  exact sharpRelative_high X.Ω.domain X.Ω.volume_lt_top X.Ω.volume_pos hd hT

end HighDimensionalNeumannPolya
