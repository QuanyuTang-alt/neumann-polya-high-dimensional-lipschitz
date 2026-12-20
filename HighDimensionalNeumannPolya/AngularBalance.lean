module

public import HighDimensionalNeumannPolya.AngularSlope
public import HighDimensionalNeumannPolya.AngularCutoffBound

/-! Isolate the original input. After summing all the other
terms, only a dimension-independent geometric factor is lost. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {ε : ℝ≥0} {t l : ℝ} {A : Set (Point d)}
  {R : ℕ → Quadrature A}
variable {a δ T : ℝ}
open scoped ContDiff
open AngularCountRow

def originalRow (d : ℕ) := input (primaryCentralSlot (signedSteps d).length)

def angularFactor (ε : ℝ≥0) :=
  (1-Real.exp (-(sourceColumnWordRate ε / 4 / 2)))⁻¹

theorem angularFactor_pos (ε : ℝ≥0) : 0 < angularFactor ε := by
  exact inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (neg_neg_of_pos (half_pos (div_pos (sourceColumnWordRate_pos ε) (by norm_num))))))

def balance (F : AngularCountRow d → ℝ) :=
  (∑ i : SignedSlot d, F (input i)) - ∑ i : SignedSlot d, F (output i)

theorem balance_sub (F G : AngularCountRow d → ℝ) :
    balance (fun D => F D - G D) = balance F - balance G := by
  unfold balance
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  ring

theorem balance_bound (F : AngularCountRow d → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ (D : AngularCountRow d) (q : RowDirection d), D.Regular q →
      |F D| ≤ B * rowDecay ε q) :
    |F (originalRow d)| ≤ |balance F| + 2 * B * angularFactor ε := by
  let j := primaryCentralSlot (signedSteps d).length
  have hh (w : Finset (SignedSlot d)) (u : SignedSlot d → AngularCountRow d)
      (hu : ∀ i ∈ w, (u i).Regular (slotDirection i)) :
      |∑ i ∈ w, F (u i)| ≤ B * angularFactor ε := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hs : ∑ i ∈ w, slotDecay (sourceColumnWordRate ε / 4) i ≤ angularFactor ε :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ =>
        (slotDecay_pos _ i).le)).trans (slotDecay_sum (by
          exact div_pos (sourceColumnWordRate_pos ε) (by norm_num)) d)
    apply le_trans _ (mul_le_mul_of_nonneg_left hs hB)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => (h _ _ (hu i hi)).trans_eq
      (congrArg (B * ·) (rowDecay_slot ε i))
  have ho := hh Finset.univ output (fun i _ => regular_output i)
  have hi := hh (Finset.univ.erase j) input (by
    intro i hmem
    have hn : slotDirection i ≠ none := fun he =>
      (Finset.mem_erase.mp hmem).1 ((primaryRowLabel_none_iff (signedSteps d) i).mp he)
    obtain ⟨k,hk⟩ := Option.ne_none_iff_exists'.mp hn
    exact hk.symm ▸ regular_input i k hk)
  have he : balance F = (∑ i ∈ Finset.univ.erase j, F (input i)) +
      F (originalRow d) - ∑ i : SignedSlot d, F (output i) := by
    rw [balance,← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    rfl
  have hb := abs_le.mp (le_refl |balance F|)
  apply abs_le.mpr
  constructor <;> linarith only [he,hb.1,hb.2,(abs_le.mp hi).1,(abs_le.mp hi).2,
    (abs_le.mp ho).1,(abs_le.mp ho).2]

namespace GridSource

variable (C : GridSource d)

def relativeCount (ε : ℝ≥0) (ha : 0 < a) (ht : 0 < t) (l : ℝ) :=
  (originalRow d).error ε ha ht l C

def net (ε : ℝ≥0) (ha : 0 < a) (ht : 0 < t) (l : ℝ) :=
  balance (fun D => D.error ε ha ht l C)

theorem net_eq (hε : 0 < (ε:ℝ)) (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) :
    C.net ε ha ht l = angularDifference ε ht l (trial C ε ha ht).operator :=
  error_cancel hε ha ht hl C

end GridSource
end HighDimensionalNeumannPolya
