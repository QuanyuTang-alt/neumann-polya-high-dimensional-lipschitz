module

public import HighDimensionalNeumannPolya.GridPriceAverage
public import HighDimensionalNeumannPolya.GridChargeBound
public import HighDimensionalNeumannPolya.GridChargeIntegral

/-! The exponentially weighted part costs a dimension-independent
multiple of z times the surface scale. -/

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
variable {ε : ℝ≥0} {q J : ℝ} (P C)

def regularPrice (L : ℝ) := P.unitPrice L * (1 + lineConstant L P.a)
def overallPrice (L : ℝ) (ε : ℝ≥0) (q J : ℝ) :=
  1 + 2*(8*slotFactor ε q*(P.regularPrice L*J^2)) + P.K*farConstant L P.a gridHighOrder

theorem regularPrice_pos {L : ℝ} (hL : 0 ≤ L) : 0 < P.regularPrice L :=
  mul_pos (P.unitPrice_pos hL) (add_pos zero_lt_one (lineConstant_pos hL P.a))

theorem charge_mean (s : GridSmallScale d g z) (hp : 0 < volume (C.Ω : Set (Point d)))
    (hw : 0 ≤ w) (i j : SignedSlot d) (p : PrimaryRotationFactor d) :
    (∫ U, P.charge C w g z U i j p ∂frameAverage d) ≤
      (z*P.regularPrice C.L*(C.S*w))*(slotDecay P.b i*slotDecay P.b j) +
        12*d*((d:ℝ)^300)^2 * (∫ U, P.remainder C w g U ∂frameAverage d) := by
  unfold charge
  rw [integral_add (((P.score_int C g z p.1.1).const_mul _).mul_const _)
    ((P.remainder_int C w g).const_mul _),integral_mul_const,
    integral_const_mul,integral_const_mul]
  refine add_le_add ?_ le_rfl
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (slotDecay_pos _ _).le (slotDecay_pos _ _).le)
  exact (mul_le_mul_of_nonneg_left (P.score_average C s hp p.1.1)
    (mul_nonneg (P.unitPrice_pos C.nonneg).le hw)).trans_eq (by unfold regularPrice; ring)

theorem slots_mean (s : GridSmallScale d g z) (hp : 0 < volume (C.Ω : Set (Point d)))
    (hw : 0 ≤ w) (he : 0 < (ε:ℝ)) (hq : 0 < q)
    (hJ : (∑ i : SignedSlot d, slotSize i^50 * slotDecay P.b i) ≤ J) :
    (∫ U, slotCharges ε q (P.charge C w g z U) ∂frameAverage d) ≤
      8*slotFactor ε q *
        (z*P.regularPrice C.L*(C.S*w)*J^2 +
          12*d*((d:ℝ)^300)^2 * (∫ U, P.remainder C w g U ∂frameAverage d) *
            (∑ i : SignedSlot d, slotSize i^50)^2) := by
  have h₁ := P.regularPrice_pos C.nonneg
  have h₂ := C.S_nonneg
  have h₃ := s.pos.trans_le s.gap
  have h₄ := slotFactor_ge he hq
  have hr : 0 ≤ ∫ U, P.remainder C w g U ∂frameAverage d :=
    integral_nonneg (fun U => P.remainder_nonneg C w g hw U)
  rw [(integral_slotCharges ε q (P.charge_int C w g z)).2]
  refine (slotCharges_bound he hq (slotDecay P.b) (fun i => (slotDecay_pos _ _).le)
    (by positivity) (by positivity) (P.charge_mean C s hp hw)).trans ?_
  have hn : 0 ≤ ∑ i : SignedSlot d, slotSize i^50*slotDecay P.b i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg (by linarith only [slotSize_ge i]) _)
      (slotDecay_pos _ _).le
  gcongr

end GridPrecision
end HighDimensionalNeumannPolya
