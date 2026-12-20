module

public import HighDimensionalNeumannPolya.GridCharge

/-! Row and column sums for the rotation error. -/

@[expose] public noncomputable section
open scoped NNReal
namespace HighDimensionalNeumannPolya
variable {d : ℕ} {ε : ℝ≥0} {q K L : ℝ}
  {w : SignedSlot d → SignedSlot d → PrimaryRotationFactor d → ℝ}

theorem rotationBlockSize_slot (i : SignedSlot d) :
    rotationBlockSize (signedSteps d) i ≤ 4*slotSize i^2 := by
  have he : (primaryRowStage (signedSteps d).length i:ℝ) ≤ 2*slotRank i :=
    by exact_mod_cast primaryRowStage_le_twice_index _ i
  unfold rotationBlockSize slotSize
  rw [show ∀ x : ℝ, 4*x^2 = 2*x*(2*x) by intro; ring]
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

theorem slotSize_pow (i : SignedSlot d) {k l : ℕ} (h : k ≤ l) :
    slotSize i^k ≤ slotSize i^l := pow_le_pow_right₀ (by linarith only [slotSize_ge i]) h

theorem signedCharge_pair (he : 0 < (ε:ℝ)) (hq : 0 < q)
    (i j : SignedSlot d) (hK : 0 ≤ K)
    (hw : ∀ p, w i j p ≤ K) (hv : ∀ p, w j i p ≤ K) :
    slotPrice ε q i * (signedCharge w j i + signedCharge w i j) ≤
      8*slotFactor ε q * (slotSize i^50 * slotSize j^50) * K := by
  have hh : 0 ≤ slotFactor ε q := zero_le_one.trans (slotFactor_ge he hq)
  have hi := slotSize_ge i
  have hj := slotSize_ge j
  have ht (a b : SignedSlot d) (h : ∀ p, w a b p ≤ K) :
      signedCharge w a b ≤ 4*slotSize a^2*K :=
    (rotationBlockCharge_bound (signedSteps d) a _ hK h).trans
      (mul_le_mul_of_nonneg_right (rotationBlockSize_slot a) hK)
  rw [mul_add]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (ht j i hv)
    (zero_le_one.trans (slotPrice_ge he hq i)))
    (mul_le_mul_of_nonneg_left (ht i j hw) (zero_le_one.trans (slotPrice_ge he hq i))))
  have hu := mul_le_mul (slotSize_pow i (by decide : 48 ≤ 50))
    (slotSize_pow j (by decide : 2 ≤ 50)) (sq_nonneg _) (by positivity)
  have hz := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=50)
    (show 1 ≤ slotSize j by linarith)) (show 0 ≤ slotSize i^50 by positivity)
  rw [mul_one] at hz
  have hx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add hu hz) hh) hK
  unfold slotPrice
  linarith only [hx]

theorem slotCharges_bound (he : 0 < (ε:ℝ)) (hq : 0 < q) (f : SignedSlot d → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hw : ∀ i j p, w i j p ≤ K * (f i*f j) + L) :
    slotCharges ε q w ≤ 8*slotFactor ε q *
      (K * (∑ i, slotSize i^50 * f i)^2 + L * (∑ i : SignedSlot d, slotSize i^50)^2) := by
  unfold slotCharges
  simp_rw [sq,Finset.sum_mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  refine (signedCharge_pair he hq i j (add_nonneg (mul_nonneg hK
    (mul_nonneg (hf i) (hf j))) hL) (hw i j) (fun p => ?_)).trans_eq (by ring)
  simpa only [mul_comm (f j) (f i)] using hw j i p

end HighDimensionalNeumannPolya
