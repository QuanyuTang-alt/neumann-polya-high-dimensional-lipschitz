module

public import HighDimensionalNeumannPolya.ActiveParameterGrid
public import HighDimensionalNeumannPolya.SelectedStripDirection

/-! Finite frequency partitions and the cell selection at one triple of
dyadic levels. Evaluation of the decision uses only the cell centers. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace HighDimensionalNeumannPolya

variable {ι : Type*}

def frequencyCells (Y : ι → NoiseSpace) (S : Finset ι) (l : ℕ) :=
  S.image (fun i => gridOwner l (Y i))

def frequencyCell (Y : ι → NoiseSpace) (S : Finset ι) (l : ℕ) (j : NoiseIndex) :=
  S.filter (fun i => gridOwner l (Y i) = j)

theorem frequencyCell_sum {A : Type*} [AddCommMonoid A]
    (Y : ι → NoiseSpace) (S : Finset ι) (l : ℕ) (f : ι → A) :
    ∑ j ∈ frequencyCells Y S l, ∑ i ∈ frequencyCell Y S l j, f i = ∑ i ∈ S, f i :=
  Finset.sum_fiberwise_of_maps_to (s := S) (t := frequencyCells Y S l) (g := fun i => gridOwner l (Y i))
    (fun _ hi => Finset.mem_image_of_mem (fun i => gridOwner l (Y i)) hi) f

theorem frequencyCell_bound {Y : ι → NoiseSpace} {S : Finset ι} {l : ℕ}
    {L : ℝ} (hY : ∀ i ∈ S, ‖Y i‖ + 7 ≤ L)
    {j : NoiseIndex} (hj : j ∈ frequencyCells Y S l)
    {a : NoiseSpace} (ha : ‖a‖ ≤ 6) : ‖gridCenter l j + a‖ ≤ L := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
  have h := gridCenter_close l (Y i)
  rw [norm_sub_rev] at h
  exact (norm_add_le _ _).trans (by
    linarith only [h,ha,hY i hi,norm_sub_norm_le (gridCenter l (gridOwner l (Y i))) (Y i)])

abbrev GridLevel := ℕ × ℕ × ℕ

namespace GridLevel

def left (e : GridLevel) := e.1 + e.2.2
def right (e : GridLevel) := e.2.1 + e.2.2
def level (e : GridLevel) := max e.1 e.2.1 + e.2.2
def scale (e : GridLevel) := dyadicScale e.level
def width (e : GridLevel) := gridRadius e.level
def reverse (e : GridLevel) : GridLevel := (e.2.1, e.1, e.2.2)

def picks (e : GridLevel) (a i j : NoiseIndex) :=
  GridSelection gridStep e.1 e.2.1 e.2.2 (gridCenter e.left i) (gridCenter e.right j)
    (gridCenter e.level a)

variable (e : GridLevel)

theorem scale_pos : 0 < e.scale := dyadicScale_pos _
theorem scale_le : e.scale ≤ 1 := dyadicScale_le_one _
theorem width_pos : 0 < e.width := gridRadius_pos _
theorem width_le : e.width ≤ 1 := gridRadius_le _
theorem width_eq : e.width = gridStep * e.scale := rfl
@[simp] theorem reverse_reverse : e.reverse.reverse = e := rfl
@[simp] theorem reverse_left : e.reverse.left = e.right := rfl
@[simp] theorem reverse_right : e.reverse.right = e.left := rfl
@[simp] theorem reverse_level : e.reverse.level = e.level := by simp [reverse,level,max_comm]
@[simp] theorem reverse_scale : e.reverse.scale = e.scale := by simp [scale]

theorem picks_swap (a i j : NoiseIndex) : e.reverse.picks a j i ↔ e.picks a i j := by
  unfold picks
  rw [reverse_left, reverse_right, reverse_level]
  exact ⟨fun h => h.swap, fun h => h.swap⟩

theorem picks_actual (y z x : NoiseSpace) :
    e.picks (gridOwner e.level x) (gridOwner e.left y) (gridOwner e.right z) ↔
      GridSelection gridStep e.1 e.2.1 e.2.2 y z x := by
  refine ⟨fun h => ?_, fun h => h.centers gridStep_pos⟩
  unfold picks at h
  exact h.transport (gridOwner_center _ _).symm (gridOwner_center _ _).symm
    (gridOwner_center _ _).symm

theorem partner_count {Y : ι → NoiseSpace} {S : Finset ι} {L : ℝ} (hL : 4 ≤ L)
    (hY : ∀ i ∈ S, ‖Y i‖ + 7 ≤ L)
    {a : NoiseIndex} (ha : a ∈ activeParameterGrid e.level) (i : NoiseIndex) :
    (((frequencyCells Y S e.right).filter (fun j => e.picks a i j)).card : ℝ) * e.scale ≤
      gridTubeCost 24 gridStep L (4*L) := by
  have hs : e.scale ≤ dyadicScale e.2.2 := by
    rw [scale, level, dyadicScale_add_eq_mul]
    exact mul_le_of_le_one_left (dyadicScale_pos _).le (dyadicScale_le_one _)
  apply (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans
  have h := grid_partner_bound gridStep_pos gridStep_small hL
    (n := e.1) (m := e.2.1) (k := e.2.2) (a := gridCenter e.level a)
    (y := gridCenter e.left i)
    ((frequencyCells Y S e.right).filter (fun j => e.picks a i j))
    (fun _ hj => ⟨(Finset.mem_filter.mp hj).2,
      frequencyCell_bound hY (Finset.mem_filter.mp hj).1 (activeGrid_bound ha)⟩)
  rw [Fintype.card_fin] at h
  exact h

end GridLevel
end HighDimensionalNeumannPolya
