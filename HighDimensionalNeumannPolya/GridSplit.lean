module

public import HighDimensionalNeumannPolya.GridGapAlgebra
public import HighDimensionalNeumannPolya.HilbertSchmidtPolynomial
public import HighDimensionalNeumannPolya.FiniteTraceInequalities
public import HighDimensionalNeumannPolya.TraceContinuity

/-! A trace-small part and one separated part per coordinate. The
Hilbert–Schmidt bound is on the norm so that costs add under sums. -/

@[expose] public noncomputable section
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
variable {d : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {b : OrthonormalBasis ι ℂ H} {y : ι → Point d} {k : Fin d}
  {A B : H →L[ℂ] H} {g s r m s' r' m' : ℝ}

def GridSplit (b : OrthonormalBasis ι ℂ H) (y : ι → Point d) (g : ℝ)
    (A : H →L[ℂ] H) (s r m : ℝ) : Prop :=
  ∃ (S : H →L[ℂ] H) (D : Fin d → H →L[ℂ] H), A = S + ∑ k, D k ∧ traceNorm S ≤ s ∧
    (∀ k, GridGap b y k g (D k)) ∧ (∀ k, traceNorm (D k) ≤ r) ∧
    (∀ k, hilbertSchmidtNorm (D k) ≤ m)

namespace GridSplit

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem mono (ha : GridSplit b y g A s r m) (hs : s ≤ s') (hr : r ≤ r') (hm : m ≤ m') :
    GridSplit b y g A s' r' m' := by
  obtain ⟨S,D,he,ht,hg,hu,hv⟩ := ha
  exact ⟨S,D,he,ht.trans hs,hg,fun i => (hu i).trans hr,fun i => (hv i).trans hm⟩

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem small (ha : traceNorm A ≤ s) : GridSplit b y g A s 0 0 :=
  ⟨A,fun _ => 0,by simp,ha,fun _ => GridGap.zero,by simp,by
    simp [hilbertSchmidtNorm,hilbertSchmidtSq_zero]⟩

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem onlyGap (hk : GridGap b y k g A) (hr : traceNorm A ≤ r) (hm : hilbertSchmidtNorm A ≤ m) :
    GridSplit b y g A 0 r m := by
  refine ⟨0,fun j => if j=k then A else 0,by simp,by simp,?_,?_,?_⟩
  · intro j
    dsimp only
    split
    · subst j
      exact hk
    · exact GridGap.zero
  · intro j
    dsimp only
    split
    · exact hr
    · rw [traceNorm_zero]; exact (traceNorm_nonneg _).trans hr
  · intro j
    dsimp only
    split
    · exact hm
    · simpa only [hilbertSchmidtNorm,hilbertSchmidtSq_zero,ENNReal.toReal_zero,Real.sqrt_zero]
        using (hilbertSchmidtNorm_nonneg A).trans hm

theorem add (ha : GridSplit b y g A s r m) (hb : GridSplit b y g B s' r' m') :
    GridSplit b y g (A+B) (s+s') (r+r') (m+m') := by
  obtain ⟨S,D,he,ht,hg,hu,hv⟩ := ha
  obtain ⟨S',D',he',ht',hg',hu',hv'⟩ := hb
  exact ⟨S+S',fun i => D i + D' i,by rw [he,he',Finset.sum_add_distrib]; abel,
    (finiteTrace_add _ _).trans (add_le_add ht ht'),fun i => (hg i).add (hg' i),
    fun i => (finiteTrace_add _ _).trans (add_le_add (hu i) (hu' i)),
    fun i => (hilbertSchmidtNorm_add_le (isHilbertSchmidt_of_finiteDimensional_domain _)
      (isHilbertSchmidt_of_finiteDimensional_domain _)).trans (add_le_add (hv i) (hv' i))⟩

theorem smul (ha : GridSplit b y g A s r m) (z : ℂ) :
    GridSplit b y g (z • A) (‖z‖*s) (‖z‖*r) (‖z‖*m) := by
  obtain ⟨S,D,he,ht,hg,hu,hv⟩ := ha
  refine ⟨z • S,fun i => z • D i,by rw [he,smul_add,Finset.smul_sum],?_,
    fun i => (hg i).smul z,?_,?_⟩
  · rw [traceNorm_smul (isTraceClass_of_finiteDimensional_domain _)]
    exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)
  · intro i
    rw [traceNorm_smul (isTraceClass_of_finiteDimensional_domain _)]
    exact mul_le_mul_of_nonneg_left (hu i) (norm_nonneg _)
  · intro i
    rw [hilbertSchmidtNorm_smul_finite (isHilbertSchmidt_of_finiteDimensional_domain _)]
    exact mul_le_mul_of_nonneg_left (hv i) (norm_nonneg _)

theorem sub (ha : GridSplit b y g A s r m) (hb : GridSplit b y g B s' r' m') :
    GridSplit b y g (A-B) (s+s') (r+r') (m+m') := by
  simpa only [sub_eq_add_neg,neg_one_smul,norm_neg,norm_one,one_mul] using ha.add (hb.smul (-1))

omit [FiniteDimensional ℂ H] in
theorem adjoint (ha : GridSplit b y g A s r m) : GridSplit b y g A.adjoint s r m := by
  obtain ⟨S,D,he,ht,hg,hu,hv⟩ := ha
  exact ⟨S.adjoint,fun i => (D i).adjoint,by rw [he,map_add,map_sum],
    by rwa [traceNorm_adjoint],fun i => (hg i).adjoint,
    fun i => by rw [traceNorm_adjoint]; exact hu i,
    fun i => by rw [hilbertSchmidtNorm_adjoint]; exact hv i⟩

end GridSplit
end HighDimensionalNeumannPolya
