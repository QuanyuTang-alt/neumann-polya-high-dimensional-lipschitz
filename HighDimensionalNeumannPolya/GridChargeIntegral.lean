module

public import HighDimensionalNeumannPolya.GridCharge

/-! Integrating the rotation costs without any bound on their maximum. -/

@[expose] public noncomputable section
open MeasureTheory
open scoped NNReal
namespace HighDimensionalNeumannPolya
variable {d : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {w : X → SignedSlot d → SignedSlot d → PrimaryRotationFactor d → ℝ}

private theorem integral_list_weights {ι : Type*} {f : X → ι → ℝ}
    (hi : ∀ i, Integrable (fun x => f x i) μ) (l : List ι) :
    Integrable (fun x => (l.map (f x)).sum) μ ∧
    (∫ x, (l.map (f x)).sum ∂μ) = (l.map fun i => ∫ x, f x i ∂μ).sum := by
  induction l with
  | nil => simp
  | cons i l h =>
    simp only [List.map_cons,List.sum_cons]
    exact ⟨(hi i).add h.1,by rw [integral_add (hi i) h.1,h.2]⟩

theorem integral_signedCharge (hi : ∀ i j p, Integrable (fun x => w x i j p) μ)
    (i j : SignedSlot d) :
    Integrable (fun x => signedCharge (w x) i j) μ ∧
    (∫ x, signedCharge (w x) i j ∂μ) =
      signedCharge (fun a b p => ∫ x, w x a b p ∂μ) i j := by
  have ht (n : SignedSlot d) :=
    integral_list_weights (f:=fun x => w x i j) (hi i j)
      ((primarySplittingRowFactors (signedSteps d) i n).getD [])
  unfold signedCharge rotationBlockCharge rotationRowCharge
  refine ⟨integrable_finsetSum _ (fun n _ => (ht n).1),?_⟩
  rw [integral_finsetSum _ (fun n _ => (ht n).1)]
  exact Finset.sum_congr rfl fun n _ => (ht n).2

theorem integral_slotCharges (ε : ℝ≥0) (q : ℝ)
    (hi : ∀ i j p, Integrable (fun x => w x i j p) μ) :
    Integrable (fun x => slotCharges ε q (w x)) μ ∧
    (∫ x, slotCharges ε q (w x) ∂μ) =
      slotCharges ε q (fun a b p => ∫ x, w x a b p ∂μ) := by
  have ht (i j : SignedSlot d) : Integrable (fun x => signedCharge (w x) j i + signedCharge (w x) i j) μ :=
    (integral_signedCharge hi j i).1.add (integral_signedCharge hi i j).1
  have hu (i : SignedSlot d) := (integrable_finsetSum Finset.univ
    (fun j _ => ht i j)).const_mul (slotPrice ε q i)
  unfold slotCharges
  refine ⟨integrable_finsetSum _ (fun i _ => hu i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hu i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul,integral_finsetSum _ (fun j _ => ht i j)]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [integral_add (integral_signedCharge hi j i).1 (integral_signedCharge hi i j).1,
    (integral_signedCharge hi j i).2,(integral_signedCharge hi i j).2]

end HighDimensionalNeumannPolya
