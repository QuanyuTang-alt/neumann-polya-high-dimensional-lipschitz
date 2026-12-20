module

public import HighDimensionalNeumannPolya.TailEndpoint

/-! A one-sided partition for the divided difference of the
positive part. Only the exterior energy is discretized. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {q : ℝ} {Ω : Opens (Point d)}
namespace TailComm
variable {T δ M : ℝ}
variable {x y : ℝ} {n j : ℕ}

def width (δ : ℝ) (n : ℕ) := (n:ℝ)*δ^2

def inside (x : ℝ) := if 0 < x then (1:ℝ) else 0

def fraction (δ : ℝ) (j : ℕ) (x : ℝ) :=
  if 0 < x then x / (x + ((j:ℝ)+1)*δ^2) else 0

def cell (δ : ℝ) (j : ℕ) (y : ℝ) :=
  if (j:ℝ)*δ^2 ≤ -y ∧ -y < ((j:ℝ)+1)*δ^2 then (1:ℝ) else 0

theorem fraction_mem (δ : ℝ) (j : ℕ) (x : ℝ) : fraction δ j x ∈ Icc (0:ℝ) 1 := by
  unfold fraction
  split
  · exact ⟨by positivity,div_le_one_of_le₀ (le_add_of_nonneg_right (by positivity)) (by positivity)⟩
  exact ⟨le_rfl,zero_le_one⟩

theorem cell_zero (δ : ℝ) (j : ℕ) (hy : 0 < y) : cell δ j y = 0 := by
  apply ite_eq_right
  exact fun h => (neg_neg_of_pos hy).not_ge ((show (0:ℝ) ≤ j*δ^2 by positivity).trans h.1)

theorem cell_out (δ : ℝ) (hj : j < n) (hy : width δ n ≤ -y) : cell δ j y = 0 := by
  apply ite_eq_right
  have hh : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
  exact fun h => h.2.not_ge ((mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans hy)

def coeff (δ : ℝ) (n : ℕ) (x y : ℝ) :=
  ∑ j ∈ Finset.range n, fraction δ j x * cell δ j y

theorem coeff_pos (δ : ℝ) (n : ℕ) (x : ℝ) (hy : 0 < y) : coeff δ n x y = 0 := by
  simp [coeff,cell_zero δ _ hy]

theorem coeff_neg (δ : ℝ) (n : ℕ) (hx : x ≤ 0) (y : ℝ) : coeff δ n x y = 0 := by
  simp [coeff,fraction,not_lt.mpr hx]

theorem coeff_out (x : ℝ) (hy : width δ n ≤ -y) : coeff δ n x y = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  rw [cell_out δ (Finset.mem_range.mp hj) hy,mul_zero]

theorem coeff_eq (hδ : 0 < δ) (x : ℝ) (hy : y ≤ 0) (hy' : -y < width δ n) :
    ∃ j : ℕ, (j:ℝ)*δ^2 ≤ -y ∧ -y < ((j:ℝ)+1)*δ^2 ∧
      coeff δ n x y = fraction δ j x := by
  let j := ⌊-y/δ^2⌋₊
  have hn : 0 ≤ -y/δ^2 := div_nonneg (neg_nonneg.mpr hy) (sq_nonneg _)
  have he (i : ℕ) : j = i ↔ (i:ℝ)*δ^2 ≤ -y ∧ -y < ((i:ℝ)+1)*δ^2 := by
    rw [show j = ⌊-y/δ^2⌋₊ from rfl,Nat.floor_eq_iff hn,
      le_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  have h := (he j).mp rfl
  have hj : j < n := (Nat.floor_lt hn).mpr ((div_lt_iff₀ (by positivity)).mpr hy')
  refine ⟨j,h.1,h.2,?_⟩
  rw [coeff,Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
  · rw [cell,ite_eq_left h,mul_one]
  intro i _ hi
  rw [cell,ite_eq_right (mt (he i).mpr (Ne.symm hi)),mul_zero]

def residual (δ : ℝ) (n : ℕ) (x y : ℝ) :=
  max y 0 - max x 0 - (y-x) * (inside x * inside y + (coeff δ n x y + coeff δ n y x))

theorem residual_swap (δ : ℝ) (n : ℕ) (x y : ℝ) :
    residual δ n x y = -residual δ n y x := by
  unfold residual
  ring

theorem residual_inside (δ : ℝ) (n : ℕ) (hx : 0 < x) (hy : 0 < y) :
    residual δ n x y = 0 := by
  simp [residual,inside,hx,hy,max_eq_left hx.le,max_eq_left hy.le,
    coeff_pos δ n x hy,coeff_pos δ n y hx]

theorem residual_outside (δ : ℝ) (n : ℕ) (hx : x ≤ 0) (hy : y ≤ 0) :
    residual δ n x y = 0 := by
  simp [residual,inside,not_lt.mpr hx,max_eq_right hx,max_eq_right hy,
    coeff_neg δ n hx,coeff_neg δ n hy]

end TailComm
end HighDimensionalNeumannPolya
