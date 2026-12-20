module

public import HighDimensionalNeumannPolya.GridSeparated
public import HighDimensionalNeumannPolya.PrimaryGridBracket

/-! Compression of a split to the active endpoints. -/

@[expose] public noncomputable section
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
variable {d : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {b : OrthonormalBasis ι ℂ H} {y : ι → Point d} {k : Fin d}
  {A B : H →L[ℂ] H} {g s r m s' r' m' : ℝ}

namespace PrimaryGrid
variable (G : PrimaryGrid d ι H)

open Classical in
def activeWeight (q : RowDirection d) (i : ι) : ℝ := if G.active q i then 1 else 0

def activeOperator (q : RowDirection d) := basisDiag G.b (G.activeWeight q)

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem activeWeight_bound (q : RowDirection d) (i : ι) : |G.activeWeight q i| ≤ 1 := by
  unfold activeWeight
  split <;> norm_num

omit [FiniteDimensional ℂ H] in
theorem activeOperator_norm (q : RowDirection d) : ‖G.activeOperator q‖ ≤ 1 :=
  basisDiag_norm G.b zero_le_one (G.activeWeight_bound q)

omit [FiniteDimensional ℂ H] in
theorem activeOperator_self (q : RowDirection d) : (G.activeOperator q).adjoint = G.activeOperator q :=
  (basisDiag_self G.b _).adjoint_eq

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem activeOperator_zero {q : RowDirection d} {a : ι} (ha : ¬ G.active q a) :
    G.activeOperator q (G.b a) = 0 := by
  rw [activeOperator,basisDiag_apply,activeWeight,ite_eq_right ha,Complex.ofReal_zero,zero_smul]

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem activeOperator_right {q : RowDirection d}
    (ha : ∀ a, ¬ G.active q a → A (G.b a) = 0) :
    A * G.activeOperator q = A := by
  apply basis_ext G.b
  intro a
  by_cases h : G.active q a
  · rw [mul_apply_eq_comp,activeOperator,basisDiag_apply,activeWeight,ite_eq_left h,
      Complex.ofReal_one,one_smul]
  · rw [mul_apply_eq_comp,G.activeOperator_zero h,map_zero,ha a h]

omit [FiniteDimensional ℂ H] in
theorem activeOperator_left {q : RowDirection d}
    (ha : ∀ a, ¬ G.active q a → A.adjoint (G.b a) = 0) :
    G.activeOperator q * A = A := by
  have h := congrArg ContinuousLinearMap.adjoint (G.activeOperator_right ha)
  rwa [ContinuousLinearMap.adjoint_adjoint,ContinuousLinearMap.mul_def,
    ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,
    G.activeOperator_self,← ContinuousLinearMap.mul_def] at h

variable {G} {p q : RowDirection d}

def BlockSplit (G : PrimaryGrid d ι H) (g : ℝ) (p q : RowDirection d)
    (A S : H →L[ℂ] H) (s r m : ℝ) : Prop :=
  traceNorm S ≤ s ∧ GridSeparated G.b G.y g (A-S) r m ∧
    (∀ a, ¬ G.active q a → S (G.b a) = 0) ∧
    (∀ a, ¬ G.active p a → S.adjoint (G.b a) = 0)

theorem blockSplit_of_gridSplit (ha : GridSplit G.b G.y g A s r m)
    (hi : ∀ a, ¬ G.active p a → A.adjoint (G.b a) = 0)
    (hj : ∀ a, ¬ G.active q a → A (G.b a) = 0) :
    ∃ S, G.BlockSplit g p q A S s r m := by
  obtain ⟨S,hs,hd⟩ := GridSeparated.of_split ha
  refine ⟨G.activeOperator p * S * G.activeOperator q,?_,?_,?_,?_⟩
  · rw [mul_assoc]
    exact (finiteTrace_contract S (G.activeOperator_norm p) (G.activeOperator_norm q)).trans hs
  · have h := hd.project (G.activeWeight_bound p) (G.activeWeight_bound q)
    change GridSeparated _ _ _ (G.activeOperator p * (A-S) * G.activeOperator q) _ _ at h
    rwa [mul_sub,sub_mul,G.activeOperator_left hi,G.activeOperator_right hj] at h
  · intro a h
    rw [mul_apply_eq_comp,G.activeOperator_zero h,map_zero]
  · intro a h
    simp only [ContinuousLinearMap.mul_def,ContinuousLinearMap.adjoint_comp,G.activeOperator_self,
      ContinuousLinearMap.comp_apply,G.activeOperator_zero h,map_zero]

end PrimaryGrid
end HighDimensionalNeumannPolya
