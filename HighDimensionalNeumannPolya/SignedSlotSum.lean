module

public import HighDimensionalNeumannPolya.GridTrialComparison
public import HighDimensionalNeumannPolya.CutoffPolynomialBounds
public import Mathlib.Analysis.SpecificLimits.Normed

/-! Uniform summation of polynomial row losses against the angular
gain, including the terminal row. -/

@[expose] public noncomputable section
namespace HighDimensionalNeumannPolya

theorem primaryRowPosition_injective (n : ℕ) : Function.Injective (primaryRowPosition n) := by
  induction n with
  | zero => intro i j _; cases i; cases j; rfl
  | succ n ih =>
    intro i j he
    cases i <;> cases j <;> simp only [primaryRowPosition,Nat.succ.injEq] at *
    · rfl
    · omega
    · omega
    · exact congrArg some (ih he)

variable {d : ℕ}

def slotRank (i : SignedSlot d) := primaryRowIndex (signedSteps d).length i
def slotSize (i : SignedSlot d) := 2+(slotRank i:ℝ)
def slotDecay (a : ℝ) (i : SignedSlot d) := Real.exp (-a * slotRank i)

theorem slotSize_ge (i : SignedSlot d) : 2 ≤ slotSize i := le_add_of_nonneg_right (by positivity)
theorem slotDecay_pos (a : ℝ) (i : SignedSlot d) : 0 < slotDecay a i := Real.exp_pos _

theorem slotDecay_le {a : ℝ} (ha : 0 ≤ a) (i : SignedSlot d) : slotDecay a i ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

theorem slotDegree (i : SignedSlot d) :
    RowDirection.degree (primaryRowLabel (signedSteps d) i) + 1 = slotRank i := by
  cases h : primaryRowLabel (signedSteps d) i with
  | some q => exact (primaryCompleteRowIndex_eq_coordinate i q h).symm
  | none =>
    rw [(primaryRowLabel_none_iff _ i).mp h]
    exact (primaryCompleteSplitting_central_index d).symm

theorem slotDecay_sum {a : ℝ} (ha : 0 < a) (d : ℕ) :
    ∑ i : SignedSlot d, slotDecay a i ≤ (1-Real.exp (-(a/2)))⁻¹ := by
  let q := Real.exp (-(a/2))
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hq₀ : 0 ≤ q := (Real.exp_pos _).le
  have hs := summable_geometric_of_lt_one hq₀ hq
  let p := primaryRowPosition (signedSteps d).length
  have hb (i : SignedSlot d) : slotDecay a i ≤ q ^ (p i) := by
    have hu : (p i:ℝ) ≤ 2*slotRank i := by
      exact_mod_cast (show p i ≤ 2*slotRank i by unfold p slotRank primaryRowIndex; omega)
    unfold slotDecay q
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left hu ha.le]
  refine (Finset.sum_le_sum (s:=Finset.univ) fun i _ => hb i).trans ?_
  have ht := hs.sum_le_tsum (Finset.univ.image p) (fun i _ => pow_nonneg hq₀ _)
  rw [tsum_geometric_of_lt_one hq₀ hq,
    Finset.sum_image (primaryRowPosition_injective _).injOn] at ht
  exact ht

theorem slotWeight_sum {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d, ∑ i : SignedSlot d, slotSize i^k * slotDecay a i ≤ K := by
  obtain ⟨C,hC,hf⟩ := (((CutoffPolynomialBound.const 2).add CutoffPolynomialBound.id).pow k
    ).exponential_absorption ha
  have hh : 0 < 1-Real.exp (-(a/2/2)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  refine ⟨C*(1-Real.exp (-(a/2/2)))⁻¹,by positivity,fun d => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (slotDecay_sum (half_pos ha) d) hC)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have he := hf (slotRank i) (by positivity)
  rw [abs_of_nonneg (by positivity),show -a*(slotRank i:ℝ)/2 = -(a/2)*slotRank i by ring] at he
  exact he

end HighDimensionalNeumannPolya
