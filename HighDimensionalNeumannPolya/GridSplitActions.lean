module

public import HighDimensionalNeumannPolya.GridSplit

/-! Summation and contraction rules for separated matrix entries. -/

@[expose] public noncomputable section
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
variable {d : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {b : OrthonormalBasis ι ℂ H} {y : ι → Point d} {k : Fin d}
  {A B : H →L[ℂ] H} {g s r m s' r' m' : ℝ}

namespace GridSplit
variable {a : ι → ℝ}

theorem left (ha : GridSplit b y g A s r m) (hx : ∀ i, |a i| ≤ 1) :
    GridSplit b y g (basisDiag b a * A) s r m := by
  have hn := basisDiag_norm b zero_le_one hx
  have ht (Z : H →L[ℂ] H) : traceNorm (basisDiag b a * Z) ≤ traceNorm Z :=
    (finiteTrace_left Z _).trans (mul_le_of_le_one_left (traceNorm_nonneg _) hn)
  obtain ⟨S,D,he,hu,hg,hv,hw⟩ := ha
  exact ⟨basisDiag b a * S,fun i => basisDiag b a * D i,by
    rw [he,mul_add,Finset.mul_sum],(ht _).trans hu,fun i => (hg i).left a,
    fun i => (ht _).trans (hv i),fun i => (hilbertSchmidtNorm_mul_contraction_left
      (isHilbertSchmidt_of_finiteDimensional_domain _) hn).trans (hw i)⟩

theorem right (ha : GridSplit b y g A s r m) (hx : ∀ i, |a i| ≤ 1) :
    GridSplit b y g (A * basisDiag b a) s r m := by
  have hn := basisDiag_norm b zero_le_one hx
  have ht (Z : H →L[ℂ] H) : traceNorm (Z * basisDiag b a) ≤ traceNorm Z :=
    (finiteTrace_right Z _).trans (mul_le_of_le_one_left (traceNorm_nonneg _) hn)
  obtain ⟨S,D,he,hu,hg,hv,hw⟩ := ha
  exact ⟨S * basisDiag b a,fun i => D i * basisDiag b a,by
    rw [he,add_mul,Finset.sum_mul],(ht _).trans hu,fun i => (hg i).right a,
    fun i => (ht _).trans (hv i),fun i => (hilbertSchmidtNorm_mul_contraction_right
      (isHilbertSchmidt_of_finiteDimensional_domain _) hn).trans (hw i)⟩

theorem bracket (ha : GridSplit b y g A s r m) (hx : ∀ i, |a i| ≤ 1) :
    GridSplit b y g (gridBracket b A a) (2*s) (2*r) (2*m) := by
  simpa only [two_mul,gridBracket] using (ha.left hx).sub (ha.right hx)

theorem sum {α : Type} (t : Finset α) {U : α → H →L[ℂ] H} {v w z : α → ℝ}
    (h : ∀ i ∈ t, GridSplit b y g (U i) (v i) (w i) (z i)) :
    GridSplit b y g (∑ i ∈ t, U i) (∑ i ∈ t, v i) (∑ i ∈ t, w i) (∑ i ∈ t, z i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact small (by simp)
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

theorem sum_const {α : Type} (t : Finset α) {U : α → H →L[ℂ] H}
    (h : ∀ i ∈ t, GridSplit b y g (U i) s r m) :
    GridSplit b y g (∑ i ∈ t, U i) (t.card*s) (t.card*r) (t.card*m) := by
  simpa only [Finset.sum_const,nsmul_eq_mul] using
    sum t (v:=fun _ => s) (w:=fun _ => r) (z:=fun _ => m) h

theorem trace_bound (ha : GridSplit b y g A s r m) :
    traceNorm A ≤ s + (d:ℝ)*r := by
  obtain ⟨S,D,he,ht,_,hv,_⟩ := ha
  rw [he]
  refine (finiteTrace_add _ _).trans (add_le_add ht ?_)
  refine (traceNorm_finiteSum _ _).trans ((Finset.sum_le_sum fun i _ => hv i).trans_eq ?_)
  simp

end GridSplit
end HighDimensionalNeumannPolya
