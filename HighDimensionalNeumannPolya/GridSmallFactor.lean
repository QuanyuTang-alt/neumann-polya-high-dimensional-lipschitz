module

public import HighDimensionalNeumannPolya.GridSmallScale
public import HighDimensionalNeumannPolya.GridBandCosts
public import HighDimensionalNeumannPolya.RadialFullSpectrum

/-! The polynomial terms after the two coordinate truncations. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
namespace GridSource
variable (C : GridSource d)

def smallFactor (L : ℝ) :=
  432*rotationTraceConstant + 6912*lipschitz + 2328*lipschitz*sourceConstant L

theorem smallFactor_nonneg {L : ℝ} (hL : 0 ≤ L) : 0 ≤ smallFactor L := by
  have := sourceConstant_nonneg hL
  have := rotationTraceConstant_nonneg
  have := lipschitz_nonneg
  unfold smallFactor
  positivity

def lineFactor (L g u v w x : ℝ) :=
  288*rotationTraceConstant*g + 144*rotationTraceConstant*x +
  2304*lipschitz*u + 4608*lipschitz*v +
  (312*lipschitz*g + 1728*lipschitz*u + 288*lipschitz*w)*sourceConstant L

theorem small_expansion {g : ℝ} (hg : 0 < g) (M : ℝ) (j : Fin d) :
    C.small g M j =
      lineFactor C.L (g*C.S) (d*g^3*C.S) (g*C.S) (Real.sqrt d*g^2*C.S)
        (g⁻¹*axisEnergy C.Ω C.fin j) * M := by
  unfold small mainSmall angle axisPrice shift secondNearCost axes price lineFactor S
  field_simp
  ring

theorem small_le (j : Fin d) {g z w M : ℝ} (s : GridSmallScale d g z)
    (hw : axisEnergy C.Ω C.fin j ≤ w) (hM : 0 ≤ M) :
    C.small g M j ≤ smallFactor C.L * (z*C.S + g⁻¹*w) * M := by
  have hn := (axisEnergy_nonneg _ _ _).trans hw
  have hp := s.pos
  have hz := hp.trans_le s.gap
  have hs := C.S_nonneg
  have hL := sourceConstant_nonneg C.nonneg
  have hr := rotationTraceConstant_nonneg
  have hk := lipschitz_nonneg
  let A := z*C.S + g⁻¹*w
  have h₁ : g*C.S ≤ A := (mul_le_mul_of_nonneg_right s.gap hs).trans
    (le_add_of_nonneg_right (by positivity))
  have h₂ : d*g^3*C.S ≤ A := (mul_le_mul_of_nonneg_right s.shift hs).trans
    (le_add_of_nonneg_right (by positivity))
  have h₃ : Real.sqrt d*g^2*C.S ≤ A := (mul_le_mul_of_nonneg_right s.vector hs).trans
    (le_add_of_nonneg_right (by positivity))
  have h₄ : g⁻¹*axisEnergy C.Ω C.fin j ≤ A :=
    (mul_le_mul_of_nonneg_left hw (by positivity)).trans (le_add_of_nonneg_left (by positivity))
  rw [C.small_expansion hp]
  refine mul_le_mul_of_nonneg_right (le_trans (b:=lineFactor C.L A A A A A) ?_ ?_) hM
  · unfold lineFactor
    gcongr
  · unfold lineFactor smallFactor A
    exact le_of_eq (by ring)

end GridSource
end HighDimensionalNeumannPolya
