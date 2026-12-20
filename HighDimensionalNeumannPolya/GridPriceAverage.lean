module

public import HighDimensionalNeumannPolya.GridPrecision
public import HighDimensionalNeumannPolya.DirectionalAverage

/-! Average of each angular charge and of the common far remainder. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
namespace GridPrecision
variable {P : GridPrecision} {C : GridSource d} {w g z : ℝ} {U : OrthogonalFrame d}
open GridSource

theorem remainder_int (P : GridPrecision) (C : GridSource d) (w g : ℝ) :
    Integrable (P.remainder C w g) (frameAverage d) :=
  ((C.far_int P.rate gridHighOrder).const_mul _).const_mul _

theorem score_int (P : GridPrecision) (C : GridSource d) (g z : ℝ) (k : Fin d) :
    Integrable (fun U => P.score C g z U k) (frameAverage d) :=
  (integrable_const _).add ((C.line_int P.rate k).const_mul _)

theorem charge_int (P : GridPrecision) (C : GridSource d) (w g z : ℝ)
    (i j : SignedSlot d) (p : PrimaryRotationFactor d) :
    Integrable (fun U => P.charge C w g z U i j p) (frameAverage d) :=
  (((P.score_int C g z p.1.1).const_mul _).mul_const _).add
    ((P.remainder_int C w g).const_mul _)

variable (P C) (s : GridSmallScale d g z) (hp : 0 < volume (C.Ω : Set (Point d)))
include s hp

theorem score_average (k : Fin d) :
    (∫ U, P.score C g z U k ∂frameAverage d) ≤
      z*(1 + lineConstant C.L P.a)*C.S := by
  have hd : 0 < d := by exact_mod_cast s.one
  have he := mul_le_mul_of_nonneg_left (C.line_average hd hp P.rate k) (inv_nonneg.mpr s.pos.le)
  rw [← mul_assoc] at he
  unfold score
  rw [integral_add (integrable_const _) ((C.line_int P.rate k).const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul]
  have hh := he.trans (mul_le_mul_of_nonneg_right s.axis
    (mul_nonneg (lineConstant_pos C.nonneg _).le C.S_nonneg))
  exact (add_le_add le_rfl hh).trans_eq (by ring)

theorem remainder_average (hw : 0 ≤ w) :
    (d:ℝ)^200000 * (∫ U, P.remainder C w g U ∂frameAverage d) ≤
      z*(P.K*farConstant C.L P.a gridHighOrder)*(C.S*w) := by
  have hd : 0 < d := by exact_mod_cast s.one
  have hK := P.positive
  have hg := s.pos
  have hh := mul_le_mul_of_nonneg_left (C.far_average hd hp P.rate gridHighOrder_pos)
    (show 0 ≤ P.K*w by positivity)
  unfold remainder
  rw [integral_const_mul,integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
    (show 0 ≤ (g⁻¹)^(2*gridHighOrder) by positivity)) (by positivity)).trans ?_
  have he : (g⁻¹)^(2*gridHighOrder) * ((d:ℝ)^gridHighOrder)⁻¹ = ((d:ℝ)^200010)⁻¹ :=
    s.far_power 200010
  have hu : (d:ℝ)^200000 * ((g⁻¹)^(2*gridHighOrder) * ((d:ℝ)^gridHighOrder)⁻¹) *
      (d:ℝ)^2 ≤ z := by
    rw [he,mul_right_comm,← pow_add]
    have hpos : 0 < (d:ℝ) := by positivity
    refine le_trans ?_ s.dim
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ hpos,← pow_succ]
    exact pow_le_pow_right₀ s.one (by decide)
  have hn := farConstant_pos C.nonneg P.a gridHighOrder
  have hs := C.S_nonneg
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu
    (mul_nonneg P.positive.le hn.le)) (mul_nonneg hs hw))
  exact le_of_eq (by ac_rfl)

end GridPrecision
end HighDimensionalNeumannPolya
