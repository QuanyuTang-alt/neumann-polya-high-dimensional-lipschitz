module

public import HighDimensionalNeumannPolya.GridFilteredBracket

/-! Bounds for the indicator and for its second displacement. Only
the original indicator enters the high coordinate moments. -/

@[expose] public noncomputable section
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
variable {d : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {b : OrthonormalBasis ι ℂ H} {y : ι → Point d} {k : Fin d}
  {A B : H →L[ℂ] H} {g s r m s' r' m' : ℝ}

variable {L h : ℝ} {ψ : ℝ → ℝ}

theorem gridBracket_trace_smooth (x : ι → ℝ) (hr : 0 ≤ r) (hx : ∀ i, |x i| ≤ r)
    (hu : traceNorm (gridBracket b B x) ≤ h) (he : traceNorm (A-B) ≤ s) :
    traceNorm (gridBracket b A x) ≤ h + 2*r*s := by
  have hb := (gridBracket_trace_le b x (A-B) hr hx).trans
    (mul_le_mul_of_nonneg_left he (by positivity))
  have hh := finiteTrace_add (gridBracket b B x) (gridBracket b (A-B) x)
  rw [← gridBracket_add,add_sub_cancel] at hh
  exact hh.trans (add_le_add hu hb)

theorem GridFarBound.angular_smooth (ha : GridFarBound b y g A m)
    (hg : 0 < g) (j : Fin d) (hp : AngularProfile ψ L)
    (hu : traceNorm (gridBracket b B (ψ ∘ gridAxis y j)) ≤ h) (he : traceNorm (A-B) ≤ s) :
    GridSplit b y g (gridBracket b A (ψ ∘ gridAxis y j))
      (3*h + 12*L*g*s) (4*(h+2*s)) (2*m) := by
  have hx (i : ι) : |(ψ ∘ gridAxis y j) i| ≤ 1 := hp.bound _
  have hb := ha.bracket zero_le_one hx
  have ht := gridBracket_trace_smooth _ zero_le_one hx hu he
  rw [mul_one] at hb ht
  apply hb.split hg ht (k:=j)
  have hh := finiteTrace_add
    (nearMask b (gridAxis y j) g (gridBracket b B (ψ ∘ gridAxis y j)))
    (nearMask b (gridAxis y j) g (gridBracket b (A-B) (ψ ∘ gridAxis y j)))
  rw [← nearMask_add,← gridBracket_add,add_sub_cancel] at hh
  have hl := hp.nonneg
  exact hh.trans (add_le_add
    ((nearMask_trace b _ _).trans (mul_le_mul_of_nonneg_left hu (by norm_num)))
    ((nearMask_bracket_trace b _ _ hg hl hp.lip).trans
      (mul_le_mul_of_nonneg_left he (by positivity))))

def secondNearCost (g s h : ℝ) := 12*g*h + 12*g*(12*g*s)

theorem gridBracket_quadratic_near (x : ι → ℝ) (hg : 0 < g)
    (hu : traceNorm (gridBracket b B x) ≤ h) (he : traceNorm (A-B) ≤ s) :
    traceNorm (nearMask b x g (gridBracket b (gridBracket b A x) x)) ≤ secondNearCost g s h := by
  have hh := finiteTrace_add
    (nearMask b x g (gridBracket b (gridBracket b B x) x))
    (nearMask b x g (gridBracket b (gridBracket b (A-B) x) x))
  rw [← nearMask_add,← gridBracket_add,← gridBracket_add,add_sub_cancel] at hh
  exact hh.trans (add_le_add
    ((nearMask_linear_trace b x _ hg).trans (mul_le_mul_of_nonneg_left hu (by positivity)))
    ((nearMask_quadratic_trace b x _ hg).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity))))

theorem GridFarBound.angular_second (ha : GridFarBound b y g A m)
    (hg : 0 < g) (i j : Fin d) (hp : AngularProfile ψ L)
    (hr : 0 ≤ r) (hx : ∀ a, |gridAxis y i a| ≤ r)
    (hu : traceNorm (gridBracket b B (gridAxis y i)) ≤ h) (he : traceNorm (A-B) ≤ s) :
    GridSplit b y g
      (gridBracket b (gridBracket b (gridBracket b A (gridAxis y i)) (gridAxis y i))
        (ψ ∘ gridAxis y j))
      (12*L*g*secondNearCost g s h)
      (8*secondNearCost g s h + 8*(2*r*(h+2*r*s))) (4*(2*r*(2*r*m))) :=
  ((ha.bracket hr hx).bracket hr hx).angular_mask hg
    ((gridBracket_trace_le b _ _ hr hx).trans
      (mul_le_mul_of_nonneg_left (gridBracket_trace_smooth _ hr hx hu he) (by positivity)))
    (gridBracket_quadratic_near _ hg hu he) j hp

end HighDimensionalNeumannPolya
