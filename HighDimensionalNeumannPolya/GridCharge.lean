module

public import HighDimensionalNeumannPolya.SignedSlotSum

/-! A single weighted charge dominates both the direct count
comparison and the extra terms of every row reference. -/

@[expose] public noncomputable section
open scoped NNReal
namespace HighDimensionalNeumannPolya
variable {d : ℕ} {ε : ℝ≥0} {q : ℝ}

def slotFactor (ε : ℝ≥0) (q : ℝ) := 1 + rowCountConstant * RowDirection.factor ε q
def slotPrice (ε : ℝ≥0) (q : ℝ) (i : SignedSlot d) :=
  slotFactor ε q * slotSize i ^ 48

theorem slotFactor_ge (he : 0 < (ε:ℝ)) (hq : 0 < q) : 1 ≤ slotFactor ε q := by
  have := rowCountConstant_pos
  have := primaryDensityCost_nonneg zero_lt_one
  have := primaryDensityCost_nonneg he
  have := rowHeight_pos hq
  exact le_add_of_nonneg_right (by unfold RowDirection.factor; positivity)

theorem slotPrice_ge (he : 0 < (ε:ℝ)) (hq : 0 < q) (i : SignedSlot d) : 1 ≤ slotPrice ε q i :=
  one_le_mul_of_one_le_of_one_le (slotFactor_ge he hq)
    (one_le_pow₀ (by linarith only [slotSize_ge i]))

theorem slotPrice_ge_cost (he : 0 < (ε:ℝ)) (hq : 0 < q) (i : SignedSlot d) :
    rowCountConstant * RowDirection.cost (primaryRowLabel (signedSteps d) i) ε q ≤ slotPrice ε q i := by
  have h := mul_le_mul_of_nonneg_left
    (RowDirection.cost_le (primaryRowLabel (signedSteps d) i) he hq) rowCountConstant_pos.le
  rw [← mul_assoc] at h
  refine h.trans (mul_le_mul (le_add_of_nonneg_left zero_le_one) ?_ (by positivity)
    (zero_le_one.trans (slotFactor_ge he hq)))
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [slotSize,← slotDegree,Nat.cast_add,Nat.cast_one]
  linarith

def slotCharges (ε : ℝ≥0) (q : ℝ)
    (w : SignedSlot d → SignedSlot d → PrimaryRotationFactor d → ℝ) :=
  ∑ i, slotPrice ε q i * ∑ j, (signedCharge w j i + signedCharge w i j)

variable {w : SignedSlot d → SignedSlot d → PrimaryRotationFactor d → ℝ}

theorem slotCharges_nonneg (he : 0 < (ε:ℝ)) (hq : 0 < q) (hw : ∀ i j k, 0 ≤ w i j k) :
    0 ≤ slotCharges ε q w :=
  Finset.sum_nonneg fun i _ => mul_nonneg (zero_le_one.trans (slotPrice_ge he hq i))
    (Finset.sum_nonneg fun j _ => add_nonneg (signedCharge_nonneg hw j i) (signedCharge_nonneg hw i j))

theorem row_le_slotCharges (he : 0 < (ε:ℝ)) (hq : 0 < q) (hw : ∀ i j k, 0 ≤ w i j k)
    (i : SignedSlot d) :
    ∑ j, (signedCharge w j i + signedCharge w i j) ≤ slotCharges ε q w := by
  have hn (a : SignedSlot d) : 0 ≤ ∑ j, (signedCharge w j a + signedCharge w a j) :=
    Finset.sum_nonneg fun j _ => add_nonneg (signedCharge_nonneg hw j a) (signedCharge_nonneg hw a j)
  exact (le_mul_of_one_le_left (hn i) (slotPrice_ge he hq i)).trans
    (Finset.single_le_sum (fun j _ => mul_nonneg
      (zero_le_one.trans (slotPrice_ge he hq j)) (hn j)) (Finset.mem_univ i))

theorem PrimaryGrid.blockCharge_le {ι H : Type} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (G : PrimaryGrid d ι H)
    (hw : ∀ i j k, 0 ≤ w i j k) :
    G.blockCharge (primaryRowLabel (signedSteps d)) (signedCharge w) ≤
      slotCharges G.ε G.t₀ w :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (slotPrice_ge_cost G.positive G.bottom i) (Finset.sum_nonneg fun _ _ =>
      add_nonneg (signedCharge_nonneg hw _ _) (signedCharge_nonneg hw _ _))

end HighDimensionalNeumannPolya
