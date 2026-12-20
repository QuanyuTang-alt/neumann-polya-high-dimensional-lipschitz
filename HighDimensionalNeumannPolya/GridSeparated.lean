module

public import HighDimensionalNeumannPolya.GridSplitActions
public import HighDimensionalNeumannPolya.GridCoupledRows

/-! Separated matrices and their projection to prescribed endpoint
supports, independently of any spectral parameter. -/

@[expose] public noncomputable section
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
variable {d : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {b : OrthonormalBasis ι ℂ H} {y : ι → Point d} {k : Fin d}
  {A B : H →L[ℂ] H} {g s r m s' r' m' : ℝ}

def GridSeparated (b : OrthonormalBasis ι ℂ H) (y : ι → Point d)
    (g : ℝ) (A : H →L[ℂ] H) (r m : ℝ) : Prop :=
  ∃ D : Fin d → H →L[ℂ] H, A = ∑ k, D k ∧ (∀ k, GridGap b y k g (D k)) ∧
    (∀ k, traceNorm (D k) ≤ r) ∧ (∀ k, hilbertSchmidtNorm (D k) ≤ m)

namespace GridSeparated

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem of_split (ha : GridSplit b y g A s r m) :
    ∃ S : H →L[ℂ] H, traceNorm S ≤ s ∧ GridSeparated b y g (A-S) r m := by
  obtain ⟨S,D,he,ht,hg,hu,hv⟩ := ha
  exact ⟨S,ht,D,by rw [he,add_sub_cancel_left],hg,hu,hv⟩

omit [FiniteDimensional ℂ H] in
theorem adjoint (ha : GridSeparated b y g A r m) : GridSeparated b y g A.adjoint r m := by
  obtain ⟨D,he,hg,hu,hv⟩ := ha
  exact ⟨fun i => (D i).adjoint,by rw [he,map_sum],fun i => (hg i).adjoint,
    fun i => by rw [traceNorm_adjoint]; exact hu i,
    fun i => by rw [hilbertSchmidtNorm_adjoint]; exact hv i⟩

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem zero (hr : 0 ≤ r) (hm : 0 ≤ m) :
    GridSeparated b y g (0 : H →L[ℂ] H) r m :=
  ⟨fun _ => 0,by simp,fun _ => GridGap.zero,fun _ => by simpa,
    fun _ => by simpa [hilbertSchmidtNorm,hilbertSchmidtSq_zero]⟩

theorem trace (ha : GridSeparated b y g A r m) : traceNorm A ≤ d*r := by
  obtain ⟨D,he,_,hu,_⟩ := ha
  rw [he]
  exact (traceNorm_finiteSum _ _).trans
    ((Finset.sum_le_sum (fun k _ => hu k)).trans_eq (by simp))

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem pieces (ha : GridSeparated b y g A r m) :
    ∃ Y : Fin d → H →L[ℂ] H, A = ∑ k, Y k ∧ (∀ k, GridGap b y k g (Y k)) ∧
      (∀ k, traceNorm (Y k) ≤ r) ∧ interactionMass Y ≤ d*m^2 := by
  obtain ⟨D,he,hg,hu,hv⟩ := ha
  exact ⟨D,he,hg,hu,(Finset.sum_le_sum (s:=Finset.univ)
    (fun k _ => pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) (hv k) 2)).trans_eq (by simp)⟩

theorem project (ha : GridSeparated b y g A r m) {u v : ι → ℝ}
    (hu : ∀ i, |u i| ≤ 1) (hv : ∀ i, |v i| ≤ 1) :
    GridSeparated b y g (basisDiag b u * A * basisDiag b v) r m := by
  obtain ⟨D,he,hg,h₁,h₂⟩ := ha
  have h₃ := basisDiag_norm b zero_le_one hu
  have h₄ := basisDiag_norm b zero_le_one hv
  refine ⟨fun k => basisDiag b u * D k * basisDiag b v,by
    rw [he,Finset.mul_sum,Finset.sum_mul],fun k => ((hg k).left _).right _,?_,?_⟩
  · intro k
    dsimp only
    rw [mul_assoc]
    exact (finiteTrace_contract _ h₃ h₄).trans (h₁ k)
  · intro k
    dsimp only
    rw [mul_assoc]
    exact (finiteHS_sandwich_contraction _ h₃ h₄).trans (h₂ k)

end GridSeparated
end HighDimensionalNeumannPolya
