module

public import HighDimensionalNeumannPolya.PrimaryGridCount
public import HighDimensionalNeumannPolya.RowBracket

/-! Control of the diagonal shifts by the signed one-coordinate
bounds. Both the original and shifted operators act on the full grid. -/

@[expose] public noncomputable section
open MeasureTheory Filter
namespace HighDimensionalNeumannPolya
namespace PrimaryGrid

variable {d : ℕ} {ι ρ H : Type} [Fintype ι] [Fintype ρ]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] (G : PrimaryGrid d ι H)

def weightCost (q : ρ → RowDirection d) (S : Copies ρ H →L[ℂ] Copies ρ H) :=
  ∑ i, G.countCost (q i) * ∑ j, traceNorm (rowEntry S j i)

def shifted (W : ρ → H →L[ℂ] H) (S : Copies ρ H →L[ℂ] Copies ρ H) (e : Bool) (i : ρ) :=
  W i + signedMajorant S e i

variable {G} {W : ρ → H →L[ℂ] H} {S : Copies ρ H →L[ℂ] Copies ρ H}
  {q : ρ → RowDirection d}

def SmallSupport (G : PrimaryGrid d ι H) (q : ρ → RowDirection d)
    (S : Copies ρ H →L[ℂ] Copies ρ H) : Prop :=
  ∀ i j k, ¬ G.active (q i) k → rowEntry S j i (G.b k) = 0

omit [FiniteDimensional ℂ H] in
theorem SmallSupport.shift (h : G.SmallSupport q S) (e : Bool) (i : ρ)
    (hw : G.Admissible (q i) (W i)) : G.Admissible (q i) (shifted W S e i) := by
  refine ⟨hw.self.add (signedMajorant_self _ _ _),?_⟩
  intro k hk
  rw [shifted,add_apply,hw.support k hk,zero_add]
  exact signedMajorant_kill (fun j => h i j k hk) e

theorem SmallSupport.mean (h : G.SmallSupport q S) (e : Bool)
    (hw : ∀ i, G.Admissible (q i) (W i)) :
    |(∑ i, G.mean false (shifted W S e i)) - ∑ i, G.mean false (W i)| ≤ G.weightCost q S := by
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  have hh := mean_sub (hw i) (signedMajorant_self S e i)
    (fun k hk => signedMajorant_kill (fun j => h i j k hk) e) false false
  exact hh.trans (mul_le_mul_of_nonneg_left (signedMajorant_trace _ _ _) (G.countCost_nonneg _))

omit [FiniteDimensional ℂ H] in
theorem rowShift_eq (G : PrimaryGrid d ι H) (W : ρ → H →L[ℂ] H)
    (S : Copies ρ H →L[ℂ] Copies ρ H) (e : Bool) :
    rowShift (G.row W) S e = G.row (shifted W S e) := by
  funext i p
  simp only [rowShift,row,op,shifted,sub_sub]

end PrimaryGrid
end HighDimensionalNeumannPolya
