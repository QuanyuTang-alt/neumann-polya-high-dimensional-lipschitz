module

public import HighDimensionalNeumannPolya.GridSplitActions
public import HighDimensionalNeumannPolya.CoordinateMaskAlgebra
public import HighDimensionalNeumannPolya.GridCoordinateMoment

/-! The high-moment hypothesis needed in the angular comparison, and
its stability under entry restrictions and diagonal commutators. -/

@[expose] public noncomputable section
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
variable {d : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {b : OrthonormalBasis ι ℂ H} {y : ι → Point d} {k : Fin d}
  {A B : H →L[ℂ] H} {g s r m s' r' m' : ℝ}

def gridAxis (y : ι → Point d) (j : Fin d) (i : ι) := y i j

def GridFarBound (b : OrthonormalBasis ι ℂ H) (y : ι → Point d) (g : ℝ)
    (A : H →L[ℂ] H) (m : ℝ) : Prop :=
  ∀ j, hilbertSchmidtNorm (farMask b (gridAxis y j) g A) ≤ m

namespace GridFarBound

theorem of_moments (hg : 0 < g) (n : ℕ) (hm : 0 ≤ m)
    (h : ∀ j, gridCoordinateMoment b (gridAxis y j) A n ≤ g^(2*n) * m^2) :
    GridFarBound b y g A m :=
  fun j => farMask_hs_moment_bound b _ A hg n hm (h j)

theorem near (ha : GridFarBound b y g A m) (z : ι → ℝ) (h : ℝ) :
    GridFarBound b y g (nearMask b z h A) m := by
  intro i
  have he : farMask b (gridAxis y i) g (nearMask b z h A) =
      nearMask b z h (farMask b (gridAxis y i) g A) := by
    apply gridEntry_ext b
    intro j k
    simp only [farMask_entry,nearMask_entry]
    split_ifs <;> rfl
  rw [he]
  exact (nearMask_hs b z h _).trans (ha i)

theorem bracket (ha : GridFarBound b y g A m) {a : ι → ℝ} (hr : 0 ≤ r)
    (hx : ∀ i, |a i| ≤ r) : GridFarBound b y g (gridBracket b A a) (2*r*m) := by
  intro i
  rw [farMask_bracket]
  exact (gridBracket_hs_le b a _ hr hx).trans (mul_le_mul_of_nonneg_left (ha i) (by positivity))

theorem split (ha : GridFarBound b y g A m) (hg : 0 < g)
    (ht : traceNorm A ≤ r) (hn : traceNorm (nearMask b (gridAxis y k) g A) ≤ s) :
    GridSplit b y g A s (4*r) m := by
  have h := GridSplit.onlyGap (farMask_gap b A (y:=y) k hg)
    ((farMask_trace b (gridAxis y k) (h:=g) A).trans (mul_le_mul_of_nonneg_left ht
      (by norm_num : (0:ℝ) ≤ 4))) (ha k)
  have hi := (GridSplit.small hn).add h
  change GridSplit b y g (nearMask b (gridAxis y k) g A + farMask b (gridAxis y k) g A)
    (s+0) (0+4*r) (0+m) at hi
  simpa only [nearMask_farMask,add_zero,zero_add] using hi

theorem angular (ha : GridFarBound b y g A m) (hg : 0 < g) (ht : traceNorm A ≤ r)
    (j : Fin d) {ψ : ℝ → ℝ} {L : ℝ} (hl : 0 ≤ L)
    (hu : ∀ t, |ψ t| ≤ 1) (hv : ∀ u v, |ψ u-ψ v| ≤ L*|u-v|) :
    GridSplit b y g (gridBracket b A (ψ ∘ gridAxis y j)) (12*L*g*r) (8*r) (2*m) := by
  have hx (i : ι) : |(ψ ∘ gridAxis y j) i| ≤ 1 := hu _
  have hb := ha.bracket zero_le_one hx
  have ht' := (gridBracket_trace_le b _ A zero_le_one hx).trans
    (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2*1))
  have hn := (nearMask_bracket_trace b (gridAxis y j) A hg hl hv).trans
    (mul_le_mul_of_nonneg_left ht (by positivity))
  simpa only [mul_one,← mul_assoc,show (4:ℝ)*2 = 8 by norm_num] using hb.split hg ht' hn

end GridFarBound
end HighDimensionalNeumannPolya
