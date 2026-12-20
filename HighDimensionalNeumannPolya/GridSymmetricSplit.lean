module

public import HighDimensionalNeumannPolya.GridProjectedSplit
public import HighDimensionalNeumannPolya.RowEntryOperations

/-! Choose one decomposition per unordered pair of distinct rows.
The opposite block is its adjoint. -/

@[expose] public noncomputable section
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
variable {d : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {b : OrthonormalBasis ι ℂ H} {y : ι → Point d} {k : Fin d}
  {A B : H →L[ℂ] H} {g s r m s' r' m' : ℝ}

namespace PrimaryGrid
variable {G : PrimaryGrid d ι H} {p q : RowDirection d}

omit [FiniteDimensional ℂ H] in
theorem BlockSplit.adjoint (ha : G.BlockSplit g p q A B s r m) :
    G.BlockSplit g q p A.adjoint B.adjoint s r m := by
  obtain ⟨ht,hs,hi,hj⟩ := ha
  exact ⟨by rwa [traceNorm_adjoint],by rw [← map_sub]; exact hs.adjoint,hj,
    by rwa [ContinuousLinearMap.adjoint_adjoint]⟩

omit [FiniteDimensional ℂ H] in
theorem BlockSplit.zero (hs : 0 ≤ s) (hr : 0 ≤ r) (hm : 0 ≤ m) :
    G.BlockSplit g p q 0 0 s r m := by
  exact ⟨by simpa,by rw [sub_zero]; exact GridSeparated.zero hr hm,by simp,by simp⟩

variable {ρ : Type} [Fintype ρ] {q : ρ → RowDirection d}
  {A : Copies ρ H →L[ℂ] Copies ρ H} {w : ρ → ρ → ℝ}

theorem symmetric_split (ha : IsSelfAdjoint A) (hz : ∀ i, rowEntry A i i = 0)
    (hs : G.SmallSupport q A) (hb : ∀ i j, GridSplit G.b G.y g (rowEntry A i j) (w i j) r m)
    (hw : ∀ i j, w i j = w j i) (hn : ∀ i, 0 ≤ w i i) (hr : 0 ≤ r) (hm : 0 ≤ m) :
    ∃ S : Copies ρ H →L[ℂ] Copies ρ H, IsSelfAdjoint S ∧ G.SmallSupport q S ∧
      (∀ i j, traceNorm (rowEntry S i j) ≤ w i j) ∧
      ∀ i j, GridSeparated G.b G.y g (rowEntry (A-S) i j) r m := by
  have h (i j : ρ) := blockSplit_of_gridSplit (hb i j) (p:=q i) (q:=q j)
    (by rw [rowEntry_self ha]; exact hs i j) (hs j i)
  choose T ht using h
  let e := Fintype.equivFin ρ
  let U (i j : ρ) := if e i < e j then T i j else if e j < e i then (T j i).adjoint else 0
  have hu (i j : ρ) : (U i j).adjoint = U j i := by
    rcases lt_trichotomy (e i) (e j) with h|h|h
    · simp [U,h,h.asymm]
    · simp [U,h]
    · simp [U,h,h.asymm]
  have hv (i j : ρ) : G.BlockSplit g (q i) (q j) (rowEntry A i j) (U i j) (w i j) r m := by
    unfold U
    rcases lt_trichotomy (e i) (e j) with h|h|h
    · rw [ite_eq_left h]
      exact ht i j
    · have he := e.injective h
      subst j
      simp only [lt_self_iff_false,↓reduceIte,hz]
      exact BlockSplit.zero (hn i) hr hm
    · rw [ite_eq_right h.asymm,ite_eq_left h,← rowEntry_self ha j i,hw i j]
      exact (ht j i).adjoint
  refine ⟨table U,table_self hu,?_,?_,?_⟩
  · intro i j
    rw [rowEntry_table]
    exact (hv j i).2.2.1
  · intro i j
    rw [rowEntry_table]
    exact (hv i j).1
  · intro i j
    rw [rowEntry_sub,rowEntry_table]
    exact (hv i j).2.1

end PrimaryGrid
end HighDimensionalNeumannPolya
