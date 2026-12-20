module

public import HighDimensionalNeumannPolya.MonotoneDoubleTrace
public import HighDimensionalNeumannPolya.SharpOperators

/-! Nonnegative trace of the actual double commutator against an increasing
spectral cutoff of the sharp positive operator. -/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem momentumDoubleCommutator_weighted_nonneg
    {A : FreeL2 d →L[ℂ] FreeL2 d} (hc : IsTraceClass A) (hp : A.IsPositive)
    (e : TraceEigenbasis A) (t : ℝ)
    (w : e.ι → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hm : ∀ i j, e.val i ≤ e.val j → w i ≤ w j) :
    0 ≤ ∑' i, w i * realDiagonal (momentumDoubleCommutator t A) (e.b i) := by
  let D := fun j : Fin d => multiplierCommutator (shellMomentumSymbol t j)
    (multiplierCommutator (shellMomentumSymbol t j) A)
  have ht (j : Fin d) : IsTraceClass (D j) :=
    (multiplierCommutator_trace_zero _ (multiplierCommutator_trace_zero _ hc).1).1
  have hn (j : Fin d) : 0 ≤ ∑' i, w i * realDiagonal (D j) (e.b i) :=
    e.double_commutator_nonneg hc hp (shellMomentumMultiplier_selfAdjoint t j) w hw hm
  suffices h : ∀ s : Finset (Fin d), 0 ≤ ∑' i, w i * realDiagonal (∑ j ∈ s, D j) (e.b i) from
    h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [realDiagonal]
  | @insert j s hj ih =>
    have hsum := IsTraceClass.finset_sum s D (fun j _ => ht j)
    simp_rw [Finset.sum_insert hj, realDiagonal_add, mul_add]
    rw [Summable.tsum_add (summable_weighted_diagonal e.b w hw (ht j))
      (summable_weighted_diagonal e.b w hw hsum)]
    exact add_nonneg (hn j) ih

theorem sharpDouble_upper_nonneg (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (e : TraceEigenbasis (sharpC Ω))
    (r : ℝ) :
    0 ≤ ∑' i, if r < e.val i then
      realDiagonal (momentumDoubleCommutator 0 (sharpC Ω)) (e.b i) else 0 := by
  let w := fun i => if r < e.val i then (1 : ℝ) else 0
  have hw (i : e.ι) : 0 ≤ w i ∧ w i ≤ 1 := by unfold w; split <;> norm_num
  have hm (i j : e.ι) (h : e.val i ≤ e.val j) : w i ≤ w j := by
    unfold w
    split_ifs <;> linarith
  simpa only [w, ite_mul, one_mul, zero_mul] using
    momentumDoubleCommutator_weighted_nonneg (sharpC_isTraceClass Ω hfinite)
      (sharpC_positive Ω) e 0 w hw hm

end HighDimensionalNeumannPolya
