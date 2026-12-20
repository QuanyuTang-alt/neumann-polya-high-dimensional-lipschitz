module

public import HighDimensionalNeumannPolya.GridAccuracy
public import HighDimensionalNeumannPolya.GridFarCharge
public import HighDimensionalNeumannPolya.GridChargeMean

/-! A common rotation-dependent majorant, uniform in the spectral
threshold and in the trial time, with uniformly vanishing integral. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
namespace GridPrecision
variable {P : GridPrecision} {C : GridSource d} {w g z : ℝ} {U : OrthogonalFrame d}
open GridSource Filter
variable {ε : ℝ≥0} {q J η L : ℝ} (P C)

theorem deviation_int (ε : ℝ≥0) (q w g z : ℝ) :
    Integrable (P.deviation C ε q w g z) (frameAverage d) :=
  ((integrable_const _).add ((integral_slotCharges ε q (P.charge_int C w g z)).1.const_mul 2)).add
    ((P.remainder_int C w g).const_mul _)

set_option maxHeartbeats 800000 in
theorem deviation_mean (s : GridSmallScale d g z) (hp : 0 < volume (C.Ω : Set (Point d)))
    (hw : 0 ≤ w) (h : GridCostRange d ε q) (hu : slotFactor ε q ≤ d)
    (hJ : (∑ i : SignedSlot d, slotSize i^50 * slotDecay P.b i) ≤ J) :
    (∫ U, P.deviation C ε q w g z U ∂frameAverage d) ≤
      z*P.overallPrice C.L ε q J * (C.S*w) := by
  have hi := (integral_slotCharges ε q (P.charge_int C w g z)).1.const_mul 2
  have hr : 0 ≤ ∫ U, P.remainder C w g U ∂frameAverage d :=
    integral_nonneg (fun U => P.remainder_nonneg C w g hw U)
  have hl := mul_le_mul_of_nonneg_right s.dim (mul_nonneg C.S_nonneg hw)
  have hv := P.slots_mean C s hp hw h.positive h.bottom hJ
  have hf := (h.far_charge hu hr).trans (P.remainder_average C s hp hw)
  have hj : Integrable (fun U => (d:ℝ)⁻¹*(C.S*w) + 2*slotCharges ε q (P.charge C w g z U))
      (frameAverage d) := (integrable_const _).add hi
  unfold deviation
  rw [integral_add hj ((P.remainder_int C w g).const_mul _),
    integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul,
    integral_const_mul,integral_const_mul]
  refine (add_le_add (add_le_add hl (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2)))
    le_rfl).trans ?_
  unfold overallPrice
  linarith only [hf]

theorem eventual_deviation (he : 0 < (ε:ℝ)) (hq : 0 < q) (hL : 0 ≤ L) (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop, GridCostRange d ε q ∧ P.K ≤ d ∧ ∃ g z, GridSmallScale d g z ∧
      ∀ (C : GridSource d), C.L = L → 0 < volume (C.Ω : Set (Point d)) → ∀ w : ℝ, 0 ≤ w →
      (∫ U, P.deviation C ε q w g z U ∂frameAverage d) ≤ η*(C.S*w) := by
  obtain ⟨J,_,hJ⟩ := slotWeight_sum P.decay 50
  have hu := slotFactor_ge he hq
  have hr := P.regularPrice_pos hL
  have hf := farConstant_pos hL P.a gridHighOrder
  have hk := P.positive
  have hu' : 0 < P.overallPrice L ε q J := by unfold overallPrice; positivity
  have hb (x : ℝ) : ∀ᶠ d : ℕ in atTop, x ≤ (d:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)
  filter_upwards [gridCostRange_eventually he hq,hb P.K,hb (slotFactor ε q),
    exists_gridSmallScale (div_pos hη hu')] with d h hK hc hs
  obtain ⟨g,z,s,hz⟩ := hs
  refine ⟨h,hK,g,z,s,fun C hC hp w hw => (P.deviation_mean C s hp hw h hc (hJ d)).trans ?_⟩
  rw [hC]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hu').mp hz) (mul_nonneg C.S_nonneg hw)

end GridPrecision
end HighDimensionalNeumannPolya
