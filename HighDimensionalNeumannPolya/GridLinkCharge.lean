module

public import HighDimensionalNeumannPolya.PacketCellBound
public import HighDimensionalNeumannPolya.GridRectangleIntegral
public import HighDimensionalNeumannPolya.GridWeightedMass

/-! Nonnegative charges indexed by the three stopping levels and the
parameter cell. -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped Classical InnerProductSpace
namespace HighDimensionalNeumannPolya

variable {d : ℕ} {ι ι' K J : Type}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]

namespace FreePacket
variable (D : FreePacket d ι K) (E : FreePacket d ι' J) (s : ParameterSlice d 24)
  (U : J →L[ℂ] K) (S : Finset ι) (T : Finset ι')

def projected : ι → NoiseSpace := s.project ∘ D.y

def cellCharge (e : GridLevel) (a : NoiseIndex) (x : NoiseSpace) :=
  e.rectangleSum a (D.projected s) (E.projected s) S T
    (fun I J' => capNorm (D.link E s U I J' x))

def levelCharge (e : GridLevel) (x : NoiseSpace) :=
  ∑ a ∈ activeParameterGrid e.level, (gridCube e.level a).indicator
    (D.cellCharge E s U S T e a) x

omit [CompleteSpace K] [CompleteSpace J] in
theorem cellCharge_nonneg (e : GridLevel) (a : NoiseIndex) (x : NoiseSpace) :
    0 ≤ D.cellCharge E s U S T e a x :=
  e.rectangleSum_nonneg a (fun _ _ => capNorm_nonneg _)

omit [CompleteSpace K] [CompleteSpace J] in
theorem levelCharge_nonneg (e : GridLevel) (x : NoiseSpace) :
    0 ≤ D.levelCharge E s U S T e x := by
  exact Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => D.cellCharge_nonneg _ _ _ _ _ _ _ _) _

omit [CompleteSpace K] [CompleteSpace J] in
theorem levelCharge_eq (e : GridLevel) {x : NoiseSpace} (hx : ∀ i, |x i| ≤ 1) :
    D.levelCharge E s U S T e x = D.cellCharge E s U S T e (gridOwner e.level x) x := by
  unfold levelCharge
  rw [Finset.sum_eq_single_of_mem _ (activeGrid_mem e.level hx),
    indicator_of_mem ((mem_gridCube _ _ _).mpr rfl)]
  intro j _ hj
  exact indicator_of_notMem (fun h => hj ((mem_gridCube _ _ _).mp h).symm) _

variable [FiniteDimensional ℂ K] [FiniteDimensional ℂ J]

theorem cellCharge_integrable (e : GridLevel) (a : NoiseIndex) :
    Integrable (D.cellCharge E s U S T e a) s.law :=
  e.integrable_rectangleSum a (D.law_integrable E s U)

theorem levelCharge_integrable (e : GridLevel) :
    Integrable (D.levelCharge E s U S T e) s.law := by
  unfold levelCharge
  exact integrable_finsetSum _ fun a _ =>
    (D.cellCharge_integrable E s U S T e a).indicator (gridCube_measurable _ _)

theorem levelCharge_integral (e : GridLevel) :
    (∫ x, D.levelCharge E s U S T e x ∂s.law) =
      ∑ a ∈ activeParameterGrid e.level,
        e.rectangleSum a (D.projected s) (E.projected s) S T
          (fun I J' => ∫ x in gridCube e.level a, capNorm (D.link E s U I J' x) ∂s.law) := by
  unfold levelCharge
  rw [integral_finsetSum _ (fun a _ =>
    (D.cellCharge_integrable E s U S T e a).indicator (gridCube_measurable _ _))]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_indicator (gridCube_measurable _ _)]
  exact e.integral_rectangleSum a (fun i j => (D.law_integrable E s U i j).restrict)

end FreePacket
end HighDimensionalNeumannPolya
