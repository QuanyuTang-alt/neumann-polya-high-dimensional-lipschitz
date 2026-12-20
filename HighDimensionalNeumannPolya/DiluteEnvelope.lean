module

public import HighDimensionalNeumannPolya.HeatDensityFamily
public import HighDimensionalNeumannPolya.DiluteBand
public import HighDimensionalNeumannPolya.SharpVarianceScale
public import HighDimensionalNeumannPolya.MidpointHeat

/-! Gaussian overlap for a pair of interior endpoints. The radial
factors can absorb any cutoff supported at depth at least one. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter ProbabilityTheory
open scoped Topology
variable {ι : Type} [Fintype ι] {S : Opens (Point d)} {s : ℝ≥0}
  {q : ι → BoundedSymbol (Point d)} {M : ℝ}
namespace Dilute

def poly (v : Point d) := 1 + (momentumLength v ^ 2)^2

theorem poly_ge (v : Point d) : 1 ≤ poly v := le_add_of_nonneg_right (sq_nonneg _)

theorem poly_pos (v : Point d) : 0 < poly v := zero_lt_one.trans_le (poly_ge v)

theorem poly_cont (d : ℕ) : Continuous (poly (d:=d)) := by
  unfold poly momentumLength
  fun_prop

def overlapCost := 2 * (1 + midpointGaussianConstant 2)

theorem overlapCost_pos : 0 < overlapCost := by
  have := midpointGaussianConstant_pos 2
  unfold overlapCost
  positivity

theorem poly_heat (v : Point d) :
    poly v * heatSymbol (1/4) v ≤ (1 + midpointGaussianConstant 2) * heatSymbol (1/8) v := by
  have hv := momentum_pow_gaussian_le_constant 2 v
  have hx := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (momentumLength v)] :
    -(1/8:ℝ) * momentumLength v ^ 2 ≤ 0)
  rw [heatSymbol_eq_momentumLength,heatSymbol_eq_momentumLength]
  simp only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  rw [show -(1/4:ℝ) * momentumLength v ^ 2 =
    -(1/8:ℝ) * momentumLength v ^ 2 + -(1/8:ℝ) * momentumLength v ^ 2 by ring,Real.exp_add,
    ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [poly,add_mul,one_mul]
  apply add_le_add hx
  rw [show -(1/8:ℝ) * momentumLength v ^ 2 = -momentumLength v ^ 2 / 8 by ring,← pow_mul]
  exact hv

theorem weighted_overlap (hd : 0 < d) (v : Point d) :
    positiveShellOverlap v * poly v ≤ overlapCost * unitWeyl d * heatSymbol (1/8) v := by
  have hv := (varianceFactor_bounds (by positivity : 0 < (d:ℝ)/2)).2.le
  have hh := positiveShellOverlap_le hd v
  rw [integral_positiveShell_sq hd] at hh
  have hw := unitWeyl_pos hd
  have hp := poly_pos v
  have hs := heatSymbol_pos (1/4) v
  refine (mul_le_mul_of_nonneg_right (hh.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hv hw.le) hs.le)) hp.le).trans ?_
  change heatSymbol (1/4) v * (2 * unitWeyl d) * poly v ≤ _
  unfold overlapCost
  linarith only [mul_le_mul_of_nonneg_left (poly_heat v) hw.le]

def envelope (q : ι → BoundedSymbol (Point d)) (C : ℝ) (ξ η : Point d) :=
  positiveShell d 0 η * positiveShell d 0 ξ *
    (poly (ξ-η) * (C * densitySpectrum q (ξ-η)))

theorem envelope_cont (h : HeatDensityFamily S M q) (C : ℝ) :
    Continuous (fun p : Point d × Point d => envelope q C p.1 p.2) := by
  have ha := continuous_positiveShell d 0
  have hb := h.spectrum_cont
  have hc := poly_cont d
  unfold envelope
  exact ((ha.comp continuous_snd).mul (ha.comp continuous_fst)).mul
    ((hc.comp (continuous_fst.sub continuous_snd)).mul
      (continuous_const.mul (hb.comp (continuous_fst.sub continuous_snd))))

end Dilute
end HighDimensionalNeumannPolya
