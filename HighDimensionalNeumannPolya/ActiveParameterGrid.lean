module

public import HighDimensionalNeumannPolya.GridIncidenceMass
public import HighDimensionalNeumannPolya.CellSignRegion

/-! A finite list of parameter cells at each scale. Its doubled volume
is bounded independently of the level and the ambient dimension. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace HighDimensionalNeumannPolya

abbrev NoiseSpace := ParameterSpace 24
abbrev NoiseIndex := Fin 24 → ℤ

def gridStep : ℝ := 1/1000000

theorem gridStep_pos : 0 < gridStep := by norm_num [gridStep]
theorem gridStep_le : gridStep ≤ 1/10 := by norm_num [gridStep]

theorem sqrt_noise_le : Real.sqrt (Fintype.card (Fin 24)) ≤ 5 := by
  rw [Fintype.card_fin, Real.sqrt_le_iff]
  norm_num

theorem gridStep_small : Real.sqrt (Fintype.card (Fin 24)) * gridStep ≤ 1/20000 :=
  (mul_le_mul_of_nonneg_right sqrt_noise_le gridStep_pos.le).trans (by norm_num [gridStep])

def gridRadius (l : ℕ) := gridStep * dyadicScale l
def gridCenter (l : ℕ) (j : NoiseIndex) : NoiseSpace := dyadicGridCenter gridStep l j
def gridOwner (l : ℕ) (y : NoiseSpace) := dyadicGridIndex gridStep l y
def gridCube (l : ℕ) (j : NoiseIndex) := dyadicGridCell gridStep l j
def gridMass (l : ℕ) (j : NoiseIndex) := volume.real (doubledDyadicGridCell gridStep l j)

theorem gridRadius_pos (l : ℕ) : 0 < gridRadius l := mul_pos gridStep_pos (dyadicScale_pos _)

theorem gridRadius_le (l : ℕ) : gridRadius l ≤ 1 :=
  (mul_le_of_le_one_right gridStep_pos.le (dyadicScale_le_one l)).trans
    (gridStep_le.trans (by norm_num))

theorem gridOwner_center (l : ℕ) (j : NoiseIndex) : gridOwner l (gridCenter l j) = j :=
  dyadicGridIndex_center gridStep_pos _ _

theorem gridCenter_close (l : ℕ) (x : NoiseSpace) :
    ‖x - gridCenter l (gridOwner l x)‖ ≤ 1 := by
  have h := closedCoordinateCell_norm_sub_le (gridRadius_pos l).le
    (ownDyadicGridCenter_mem_full gridStep_pos l x)
  rw [gridRadius, ← mul_assoc] at h
  exact h.trans ((mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg _) gridStep_pos.le) (dyadicScale_le_one _)).trans
    (gridStep_small.trans (by norm_num)))

theorem gridCube_measurable (l : ℕ) (j : NoiseIndex) : MeasurableSet (gridCube l j) := by
  unfold gridCube dyadicGridCell halfOpenCoordinateCell
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  exact (measurableSet_le measurable_const (PiLp.continuous_apply 2 _ i).measurable).inter
    (measurableSet_lt (PiLp.continuous_apply 2 _ i).measurable measurable_const)

theorem mem_gridCube (l : ℕ) (j : NoiseIndex) (x : NoiseSpace) :
    x ∈ gridCube l j ↔ gridOwner l x = j := mem_dyadicGridCell_iff gridStep_pos _ _ _

def activeParameterGrid (l : ℕ) : Finset NoiseIndex :=
  (gridNeighbors gridStep l 0 (⌈6 / gridRadius l⌉₊ + 1)).filter
    (fun j => ‖gridCenter l j‖ ≤ 6)

theorem activeGrid_bound {l : ℕ} {j : NoiseIndex} (h : j ∈ activeParameterGrid l) :
    ‖gridCenter l j‖ ≤ 6 := (Finset.mem_filter.mp h).2

theorem activeGrid_mem (l : ℕ) {x : NoiseSpace} (hx : ∀ i, |x i| ≤ 1) :
    gridOwner l x ∈ activeParameterGrid l := by
  have hx' := norm_le_sqrt_card_mul_of_coordinate_bound x zero_le_one hx
  have hc : ‖gridCenter l (gridOwner l x)‖ ≤ 6 := by
    have h := gridCenter_close l x
    rw [norm_sub_rev] at h
    linarith only [h,hx',sqrt_noise_le,norm_sub_norm_le (gridCenter l (gridOwner l x)) x]
  refine Finset.mem_filter.mpr ⟨gridNeighbors_mem gridStep_pos l ?_,hc⟩
  rw [sub_zero]
  change ‖gridCenter l (gridOwner l x)‖ ≤ 6 / gridRadius l * gridRadius l
  rwa [div_mul_cancel₀ _ (gridRadius_pos l).ne']

theorem gridMass_nonneg (l : ℕ) (j : NoiseIndex) : 0 ≤ gridMass l j := measureReal_nonneg

theorem gridMass_eq (l : ℕ) (j : NoiseIndex) : gridMass l j = (2*gridRadius l)^24 := by
  rw [gridMass, doubledDyadicGridCell, volume_real_closedCoordinateCell _
    (dyadicGridWidth_pos gridStep_pos _).le, Fintype.card_fin]
  rfl

theorem activeGrid_mass (l : ℕ) :
    ∑ j ∈ activeParameterGrid l, gridMass l j ≤ 34^24 := by
  let M := ⌈6 / gridRadius l⌉₊
  have hh := gridRadius_pos l
  have hM : (M:ℝ) < 6 / gridRadius l + 1 := Nat.ceil_lt_add_one (by positivity)
  have hb : ((2 * ((M:ℝ)+1) + 1) * (2*gridRadius l)) ≤ 34 := by
    have h := mul_lt_mul_of_pos_right hM hh
    rw [add_mul, div_mul_cancel₀ _ hh.ne'] at h
    linarith only [h, gridRadius_le l]
  simp only [gridMass_eq, Finset.sum_const, nsmul_eq_mul]
  have hcard := Finset.card_filter_le (gridNeighbors gridStep l (0 : NoiseSpace) (M+1))
    (fun j => ‖gridCenter l j‖ ≤ 6)
  rw [gridNeighbors_card, Fintype.card_fin] at hcard
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hcard)
    (by positivity : 0 ≤ (2*gridRadius l)^24)).trans
  push_cast
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hb _

end HighDimensionalNeumannPolya
