module

public import HighDimensionalNeumannPolya.DyadicCoordinateGrid

/-! Three offsets suffice for a displacement cutoff, with no
smoothness needed on the grid indicators. -/

@[expose] public noncomputable section
namespace HighDimensionalNeumannPolya

def coordBin (h x : ℝ) := ⌊x/h⌋
def binOffsets : Finset ℤ := Finset.Icc (-1) 1

theorem binOffsets_card : binOffsets.card = 3 := by decide

variable {h x y : ℝ} {n : ℤ}

theorem coordBin_bounds (hh : 0 < h) (x : ℝ) :
    (coordBin h x:ℝ)*h ≤ x ∧ x < ((coordBin h x:ℝ)+1)*h :=
  ⟨(le_div_iff₀ hh).mp (Int.floor_le _),(div_lt_iff₀ hh).mp (Int.lt_floor_add_one _)⟩

theorem coordBin_shift (hh : 0 < h) (x : ℝ) (hn : n ∈ binOffsets) :
    |x-((coordBin h x+n:ℤ):ℝ)*h| ≤ 2*h := by
  have hu : (-1:ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  have hv : (n:ℝ) ≤ 1 := by exact_mod_cast (Finset.mem_Icc.mp hn).2
  rw [Int.cast_add,abs_le]
  have hp := coordBin_bounds hh x
  constructor <;> nlinarith only [hp.1,hp.2,mul_le_mul_of_nonneg_right hu hh.le,
    mul_le_mul_of_nonneg_right hv hh.le,hh]

theorem coordBin_near (hh : 0 < h) (hxy : |x-y| < h) :
    coordBin h x - coordBin h y ∈ binOffsets := by
  have hx := coordBin_bounds hh x
  have hy := coordBin_bounds hh y
  have h₁ : (coordBin h x:ℝ) < (coordBin h y:ℝ)+2 := by
    apply lt_of_mul_lt_mul_right _ hh.le
    linarith only [hx.1,hy.2,(abs_lt.mp hxy).2]
  have h₂ : (coordBin h y:ℝ) < (coordBin h x:ℝ)+2 := by
    apply lt_of_mul_lt_mul_right _ hh.le
    linarith only [hy.1,hx.2,(abs_lt.mp hxy).1]
  have h₃ : coordBin h x < coordBin h y + 2 := by exact_mod_cast h₁
  have h₄ : coordBin h y < coordBin h x + 2 := by exact_mod_cast h₂
  rw [binOffsets,Finset.mem_Icc]
  omega

theorem coordBin_far (hh : 0 < h) (hne : coordBin h x - coordBin h y ∉ binOffsets) :
    h ≤ |x-y| :=
  le_of_not_gt fun hxy => hne (coordBin_near hh hxy)

end HighDimensionalNeumannPolya
