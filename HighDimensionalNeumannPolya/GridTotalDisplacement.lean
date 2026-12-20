module

public import HighDimensionalNeumannPolya.GridDisplacement

/-! Total costs for coordinate sums. -/

@[expose] public noncomputable section
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
variable {d : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {b : OrthonormalBasis ι ℂ H} {y : ι → Point d} {k : Fin d}
  {A B : H →L[ℂ] H} {g s r m s' r' m' : ℝ}
variable {L v : ℝ} {ψ : ℝ → ℝ}

theorem GridFarBound.displacement_total (ha : GridFarBound b y g A m)
    (hg : 0 < g) (j : Fin d) (hp : AngularProfile ψ L)
    (hr : 0 ≤ r) (hx : ∀ i a, |gridAxis y i a| ≤ r)
    (hu : ∑ i, traceNorm (gridBracket b B (gridAxis y i)) ≤ v)
    (he : traceNorm (A-B) ≤ s) :
    GridSplit b y g (gridBracket b (gridDisplacement b y A) (ψ ∘ gridAxis y j))
      (12*L*g*secondNearCost g (d*s) v)
      (8*secondNearCost g (d*s) v + 8*(2*r*(v+2*r*(d*s)))) (d*(4*(2*r*(2*r*m)))) := by
  have := hp.nonneg
  have hh := ha.displacement hg j hp hr hx (fun i => traceNorm (gridBracket b B (gridAxis y i)))
    (fun i => le_rfl) he
  have h' : secondNearCost g (d*s) (∑ i, traceNorm (gridBracket b B (gridAxis y i))) ≤
      secondNearCost g (d*s) v :=
    add_le_add_left (mul_le_mul_of_nonneg_left hu (by positivity)) _
  exact hh.mono (mul_le_mul_of_nonneg_left h' (by positivity)) (add_le_add
    (mul_le_mul_of_nonneg_left h' (by norm_num))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add_left hu _) (by positivity))
      (by norm_num))) le_rfl

theorem gridGradient_total {V : Fin d → H →L[ℂ] H}
    (ha : ∀ i, GridFarBound b y g (V i) m) (hg : 0 < g)
    (j : Fin d) (hp : AngularProfile ψ L) (hr : 0 ≤ r) (hx : ∀ i a, |gridAxis y i a| ≤ r)
    (ht : ∑ i, traceNorm (V i) ≤ v) :
    GridSplit b y g (gridBracket b (gridGradient b y V) (ψ ∘ gridAxis y j))
      (12*L*g*(12*g*v)) (8*(12*g*v) + 8*(2*r*v)) (d*(4*(2*r*m))) := by
  have := hp.nonneg
  have hh := gridGradient_angular ha hg j hp hr hx (fun i => traceNorm (V i)) (fun _ => le_rfl)
  have hh₁ := mul_le_mul_of_nonneg_left ht (show 0 ≤ 12*g by positivity)
  exact hh.mono (mul_le_mul_of_nonneg_left hh₁ (by positivity))
    (add_le_add (mul_le_mul_of_nonneg_left hh₁ (by norm_num)) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ht (by positivity)) (by norm_num))) le_rfl

end HighDimensionalNeumannPolya
