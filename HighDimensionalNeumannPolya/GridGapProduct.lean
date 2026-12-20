module

public import HighDimensionalNeumannPolya.GridFarBound

/-! A separated factor times a matrix with small coordinate tails.
The near part of the product only sees the far part of the second
factor. No commutator of the second factor is needed here. -/

@[expose] public noncomputable section
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
variable {d : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {b : OrthonormalBasis ι ℂ H} {y : ι → Point d} {k : Fin d}
  {A B : H →L[ℂ] H} {g s r m s' r' m' : ℝ}

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem gridEntry_mul (b : OrthonormalBasis ι ℂ H) (A B : H →L[ℂ] H) (i j : ι) :
    gridEntry b (A*B) i j = ∑ l, gridEntry b A i l * gridEntry b B l j := by
  rw [gridEntry,mul_apply_eq_comp,← b.sum_repr (B (b j)),map_sum,inner_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_smul,inner_smul_right,b.repr_apply_apply,mul_comm]
  rfl

theorem coordBin_close {h x z : ℝ} (hh : 0 < h)
    (hn : coordBin h x - coordBin h z ∈ binOffsets) : |x-z| < 2*h := by
  have hx := coordBin_bounds hh x
  have hz := coordBin_bounds hh z
  have hu : (coordBin h x:ℝ) - coordBin h z ≤ 1 := by exact_mod_cast (Finset.mem_Icc.mp hn).2
  have hl : (-1:ℝ) ≤ (coordBin h x:ℝ) - coordBin h z := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  rw [abs_lt]
  constructor <;> linarith only [hx.1,hx.2,hz.1,hz.2,mul_le_mul_of_nonneg_right hu hh.le,
    mul_le_mul_of_nonneg_right hl hh.le]

omit [FiniteDimensional ℂ H] in
theorem GridGap.near_product (ha : GridGap b y k (4*g) A) (hg : 0 < g) (B : H →L[ℂ] H) :
    nearMask b (gridAxis y k) g (A*B) =
      nearMask b (gridAxis y k) g (A*farMask b (gridAxis y k) g B) := by
  apply gridEntry_ext b
  intro i j
  rw [nearMask_entry,nearMask_entry,gridEntry_mul,gridEntry_mul]
  split
  · rename_i he
    apply Finset.sum_congr rfl
    intro l _
    rw [farMask_entry]
    split
    · rename_i hl
      have ht := (abs_sub_le (gridAxis y k i) (gridAxis y k j) (gridAxis y k l)).trans_lt
        (add_lt_add (coordBin_close hg he) (by rw [abs_sub_comm]; exact coordBin_close hg hl))
      have hu : |(y i-y l) k| < 4*g := by
        rw [PiLp.sub_apply]
        unfold gridAxis at ht
        linarith only [ht]
      rw [GridGap.iff_zero.mp ha i l hu,zero_mul,zero_mul]
    · rfl
  · rfl

theorem GridGap.near_product_trace (ha : GridGap b y k (4*g) A) (hg : 0 < g)
    (hb : GridFarBound b y g B m') (hm : hilbertSchmidtNorm A ≤ m) :
    traceNorm (nearMask b (gridAxis y k) g (A*B)) ≤ 3*(m*m') := by
  rw [ha.near_product hg]
  refine (nearMask_trace b _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact (traceNorm_hilbertSchmidt_mul_le (isHilbertSchmidt_of_finiteDimensional_domain _)
    (isHilbertSchmidt_of_finiteDimensional_domain _)).trans
      (mul_le_mul hm (hb k) (hilbertSchmidtNorm_nonneg _) ((hilbertSchmidtNorm_nonneg _).trans hm))

end HighDimensionalNeumannPolya
