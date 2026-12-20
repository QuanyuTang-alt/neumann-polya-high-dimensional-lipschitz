module

public import HighDimensionalNeumannPolya.GridSmoothedBracket

/-! Summing the coordinate estimates for the square of the physical
displacement and for a vector coefficient paired with the displacement. -/

@[expose] public noncomputable section
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
variable {d : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {b : OrthonormalBasis ι ℂ H} {y : ι → Point d} {k : Fin d}
  {A B : H →L[ℂ] H} {g s r m s' r' m' : ℝ}

def gridDisplacement (b : OrthonormalBasis ι ℂ H) (y : ι → Point d) (A : H →L[ℂ] H) :=
  ∑ i, gridBracket b (gridBracket b A (gridAxis y i)) (gridAxis y i)

def gridGradient (b : OrthonormalBasis ι ℂ H) (y : ι → Point d) (V : Fin d → H →L[ℂ] H) :=
  ∑ i, gridBracket b (V i) (gridAxis y i)

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem gridBracket_sum {α : Type} (t : Finset α) (Z : α → H →L[ℂ] H) (x : ι → ℝ) :
    gridBracket b (∑ i ∈ t, Z i) x = ∑ i ∈ t, gridBracket b (Z i) x := by
  simp only [gridBracket,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]

variable {L : ℝ} {ψ : ℝ → ℝ}

theorem GridFarBound.displacement (ha : GridFarBound b y g A m)
    (hg : 0 < g) (j : Fin d) (hp : AngularProfile ψ L)
    (hr : 0 ≤ r) (hx : ∀ i a, |gridAxis y i a| ≤ r)
    (u : Fin d → ℝ) (hu : ∀ i, traceNorm (gridBracket b B (gridAxis y i)) ≤ u i)
    (he : traceNorm (A-B) ≤ s) :
    GridSplit b y g (gridBracket b (gridDisplacement b y A) (ψ ∘ gridAxis y j))
      (12*L*g*secondNearCost g (d*s) (∑ i, u i))
      (8*secondNearCost g (d*s) (∑ i, u i) + 8*(2*r*((∑ i, u i)+2*r*(d*s))))
      (d*(4*(2*r*(2*r*m)))) := by
  have h := GridSplit.sum Finset.univ (fun i _ => ha.angular_second hg i j hp hr (hx i) (hu i) he)
  rw [gridDisplacement,gridBracket_sum]
  simp only [secondNearCost,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  unfold secondNearCost
  refine h.mono ?_ ?_ ?_ <;> exact le_of_eq (by ring)

theorem gridGradient_angular {V : Fin d → H →L[ℂ] H}
    (ha : ∀ i, GridFarBound b y g (V i) m) (hg : 0 < g)
    (j : Fin d) (hp : AngularProfile ψ L) (hr : 0 ≤ r) (hx : ∀ i a, |gridAxis y i a| ≤ r)
    (v : Fin d → ℝ) (ht : ∀ i, traceNorm (V i) ≤ v i) :
    GridSplit b y g (gridBracket b (gridGradient b y V) (ψ ∘ gridAxis y j))
      (12*L*g*(12*g*(∑ i, v i)))
      (8*(12*g*(∑ i, v i)) + 8*(2*r*(∑ i, v i))) (d*(4*(2*r*m))) := by
  have h := GridSplit.sum Finset.univ (fun i _ => (ha i).angular_linear hg (ht i) i j
    hr (hx i) hp)
  rw [gridGradient,gridBracket_sum]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  exact h.mono le_rfl le_rfl (le_of_eq (by ring))

end HighDimensionalNeumannPolya
