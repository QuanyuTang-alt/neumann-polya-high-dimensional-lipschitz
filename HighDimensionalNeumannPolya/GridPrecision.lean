module

public import HighDimensionalNeumannPolya.GridSmallFactor
public import HighDimensionalNeumannPolya.GridDirectionalError
public import HighDimensionalNeumannPolya.GridBandEstimate

/-! The same constants work for every rotation, domain, and time.
The choice of the (fixed) moment order is deliberately generous. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}

structure GridPrecision where
  K : ℝ
  a : ℝ
  b : ℝ
  positive : 0 < K
  rate : 0 < a
  half : a ≤ 1/2
  decay : 0 < b

def gridHighOrder : ℕ := 5*200010

theorem gridHighOrder_pos : 1 ≤ gridHighOrder := by unfold gridHighOrder; decide

namespace GridPrecision

variable (P : GridPrecision) (C : GridSource d) (w g z : ℝ)

def size (i : SignedSlot d) := slotDecay P.b i * Real.sqrt (P.K*w)
def remainder (U : OrthogonalFrame d) :=
  (g⁻¹)^(2*gridHighOrder) * (P.K*w*C.far P.a gridHighOrder U)
def score (U : OrthogonalFrame d) (k : Fin d) :=
  z*C.S + g⁻¹*C.line P.a k U
def unitPrice (L : ℝ) := (GridSource.smallFactor L+2)*P.K
def charge (U : OrthogonalFrame d) (i j : SignedSlot d) (p : PrimaryRotationFactor d) :=
  P.unitPrice C.L * w * P.score C g z U p.1.1 * (slotDecay P.b i * slotDecay P.b j) +
    12*d*((d:ℝ)^300)^2 * P.remainder C w g U

theorem size_nonneg (i : SignedSlot d) : 0 ≤ P.size w i :=
  mul_nonneg (slotDecay_pos _ _).le (Real.sqrt_nonneg _)

theorem size_mul (hw : 0 ≤ w) (i j : SignedSlot d) :
    P.size w i * P.size w j = P.K*w*(slotDecay P.b i * slotDecay P.b j) := by
  rw [size,size,mul_mul_mul_comm,← sq,Real.sq_sqrt (mul_nonneg P.positive.le hw),mul_comm]

theorem size_cap (hd : 2 ≤ (d:ℝ)) (hK : P.K ≤ d) (hw : 0 ≤ w) (i j : SignedSlot d) :
    PowerCap d 3 w (P.size w i * P.size w j) := by
  have h := (PowerCap.of_le hd P.positive.le hK).left (PowerCap.unit hd hw)
  exact (h.mono (mul_nonneg (P.size_nonneg _ _) (P.size_nonneg _ _)) (by
    rw [size_mul _ _ hw]
    exact mul_le_of_le_one_right h.nonneg ((mul_le_of_le_one_left
      (slotDecay_pos _ _).le (slotDecay_le P.decay.le _)).trans (slotDecay_le P.decay.le _)))).raise (by decide)

theorem remainder_nonneg (hw : 0 ≤ w) (U : OrthogonalFrame d) :
    0 ≤ P.remainder C w g U := by
  have := P.positive
  have := C.far_nonneg P.a gridHighOrder U
  unfold remainder
  rw [pow_mul]
  positivity

theorem unitPrice_pos {L : ℝ} (hL : 0 ≤ L) : 0 < P.unitPrice L :=
  mul_pos (add_pos_of_nonneg_of_pos (GridSource.smallFactor_nonneg hL) (by norm_num)) P.positive

theorem score_nonneg (s : GridSmallScale d g z) (U : OrthogonalFrame d) (k : Fin d) :
    0 ≤ P.score C g z U k := add_nonneg (mul_nonneg (s.pos.le.trans s.gap) C.S_nonneg)
      (mul_nonneg (inv_nonneg.mpr s.pos.le) (C.line_nonneg _ _ _))

theorem charge_nonneg (s : GridSmallScale d g z) (hw : 0 ≤ w) (U : OrthogonalFrame d)
    (i j : SignedSlot d) (p : PrimaryRotationFactor d) :
    0 ≤ P.charge C w g z U i j p := by
  have := P.score_nonneg C g z s U p.1.1
  have := P.unitPrice_pos C.nonneg
  have := P.remainder_nonneg C w g hw U
  have := slotDecay_pos P.b i
  have := slotDecay_pos P.b j
  unfold charge
  positivity

end GridPrecision
end HighDimensionalNeumannPolya
