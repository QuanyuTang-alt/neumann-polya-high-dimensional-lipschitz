module

public import HighDimensionalNeumannPolya.GridRotationConjugation
public import HighDimensionalNeumannPolya.GridInputOutput
public import HighDimensionalNeumannPolya.PrimaryGridCount

/-! Exact input/output identity for the averaged counts on a shared grid. -/

@[expose] public noncomputable section
open MeasureTheory
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
variable {d : ℕ} {ι H : Type} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (b : OrthonormalBasis ι ℂ H) (y : ι → Point d)
  (qs : List (PrimaryAngularStep d)) {Z : H →L[ℂ] H}

def gridDiagonalTrial (Z : H →L[ℂ] H) (i : PrimarySlots qs.length) := gridTrial b y qs i i Z

def gridOffTrial (Z : H →L[ℂ] H) :=
  table (fun i j => if i = j then 0 else gridTrial b y qs i j Z)

theorem gridOffTrial_entry (Z : H →L[ℂ] H) (i j : PrimarySlots qs.length) :
    rowEntry (gridOffTrial b y qs Z) i j = if i=j then 0 else gridTrial b y qs i j Z :=
  rowEntry_table _ _ _

theorem gridInputTrial_self (hz : IsSelfAdjoint Z) (i : PrimarySlots qs.length) :
    IsSelfAdjoint (gridInputTrial b y qs i Z) := by
  have h : IsSelfAdjoint (gridInput b y qs i) := basisDiag_self b _
  rw [gridInputTrial,isSelfAdjoint_iff,star_mul,star_mul,h.star_eq,hz.star_eq,mul_assoc]

theorem gridTrial_adjoint (hz : IsSelfAdjoint Z) (i j : PrimarySlots qs.length) :
    (gridTrial b y qs i j Z).adjoint = gridTrial b y qs j i Z := by
  rw [← gridTrial_conjugate,← gridTrial_conjugate,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  have h (a : PrimarySlots qs.length) : IsSelfAdjoint (gridRotationBlock b y qs a k) :=
    basisDiag_self b _
  change star (_ * _ * _) = _
  rw [star_mul,star_mul,(h i).star_eq,(h j).star_eq,
    (gridInputTrial_self b y qs hz k).star_eq,mul_assoc]

theorem gridOffTrial_self (hz : IsSelfAdjoint Z) : IsSelfAdjoint (gridOffTrial b y qs Z) := by
  apply table_self
  intro i j
  by_cases h : i=j
  · subst j
    simp
  · simp only [ite_eq_right h,ite_eq_right (Ne.symm h),gridTrial_adjoint b y qs hz]

namespace PrimaryGrid
variable (G : PrimaryGrid d ι H)

theorem conjugate_trial (Z : H →L[ℂ] H) (p : PrimarySpace d) :
    rowFamily (G.row (gridDiagonalTrial G.b G.y qs Z)) p - gridOffTrial G.b G.y qs Z =
    gridRotatedDiagonal G.b G.y qs (fun n => G.op (gridInputTrial G.b G.y qs n Z) p) := by
  apply rowEntry_ext
  intro i j
  rw [rowEntry_sub,gridOffTrial_entry,rowFamily,rowEntry_diagonal,gridRotatedDiagonal_entry]
  simp only [row,op,mul_sub,sub_mul,Finset.sum_sub_distrib,gridTrial_conjugate]
  rw [← gridRotatedDiagonal_entry,free,gridSquare,gridRotatedDiagonal_free]
  split <;> simp_all only [gridDiagonalTrial,sub_zero]

theorem coupled_trial [FiniteDimensional ℂ H] (hz : IsSelfAdjoint Z) (f : Bool) :
    G.coupled f (gridDiagonalTrial G.b G.y qs Z) (gridOffTrial G.b G.y qs Z) =
      ∑ n, G.mean f (gridInputTrial G.b G.y qs n Z) := by
  have hh (n : PrimarySlots qs.length) := G.self_op (gridInputTrial_self G.b G.y qs hz n)
  unfold coupled mean
  rw [← integral_finsetSum _ (fun n _ => negRealCount_integrable f
    (G.measurable_op (gridInputTrial G.b G.y qs n Z)) (hh n))]
  apply integral_congr_ae
  filter_upwards with p
  rw [conjugate_trial,gridRotatedDiagonal_count _ _ _ _ (fun n => hh n p)]

end PrimaryGrid
end HighDimensionalNeumannPolya
