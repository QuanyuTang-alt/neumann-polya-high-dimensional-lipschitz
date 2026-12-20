module

public import HighDimensionalNeumannPolya.SlotRootControl
public import HighDimensionalNeumannPolya.TrialCommPower

/-! The loss in the angular derivative is absorbed in half of the
exponential gain, uniformly including the central row. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}

theorem slotGradient_decay :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ d, ∀ i : SignedSlot d,
      slotGradient (slotRank i)^2 * Real.exp (-(↑(primaryCompleteRowBand i).card:ℝ)/32) ≤
        H * slotDecay (1/64) i := by
  have hc : CutoffPolynomialBound slotGradient :=
    (CutoffPolynomialBound.const 1).add (((CutoffPolynomialBound.const 2).mul
      CutoffPolynomialBound.id).mul (CutoffPolynomialBound.const _))
  obtain ⟨H,hH,hf⟩ := (hc.pow 2).shifted_exponential_absorption (by norm_num : (0:ℝ) < 1/32)
  refine ⟨H,hH,fun d i => ?_⟩
  have he : (slotRank i:ℝ) - 1 = (primaryCompleteRowBand i).card := by
    rw [slotRank,← primaryCompleteRowBand_card_index,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  have h := hf (slotRank i) (by positivity)
  rw [abs_of_nonneg (sq_nonneg _),he,show ∀ x : ℝ, -(1/32)*x = -x/32 by intro; ring,
    show ∀ x : ℝ, -(1/32)*x/2 = -(1/64)*x by intro; ring] at h
  exact h

theorem slotCommPower_uniform (ε : ℝ≥0) {a T : ℝ} (ha : 0 < a) (hT : 0 ≤ T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ d : ℕ in Filter.atTop,
      ∀ t, 0 ≤ t → t ≤ T → ∀ C : GridSource d, 0 < volume (C.Ω : Set (Point d)) →
        commPower (positionIndicator C.Ω) (frozenRootSymbol ε a t) ≤
          ENNReal.ofReal (K*(C.S*unitWeyl d)) ∧
        ∀ i : SignedSlot d, commPower (positionIndicator C.Ω) (slotRoot ε a t i) ≤
          ENNReal.ofReal (K*slotDecay (1/64) i*(C.S*unitWeyl d)) := by
  obtain ⟨H,hH,hf⟩ := slotGradient_decay
  obtain ⟨K,hK,hc⟩ := rootCommutators_eventually ε hT
  let m := sourcePhysicalRootConstant ε a ha
  have hm := sourcePhysicalRootConstant_nonneg ε ha
  refine ⟨(1+4*H)*m^2*K,by positivity,?_⟩
  filter_upwards [hc,Filter.eventually_ge_atTop 1] with d hd hd' t ht ht' C hp
  have hs := mul_nonneg C.S_nonneg (unitWeyl_pos hd').le
  refine ⟨((hd t ht ht').root ha C hp).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (sq_nonneg _) (by linarith only [hH] : 1 ≤ 1+4*H)) hK) hs)),?_⟩
  intro i
  have hh := hd t ht ht' C hp _ _ (physicalSlotRoot_support ε ha t i)
    (physicalSlotRoot_smooth ε ha t i) (physicalSlotRoot_control ε ha t i)
    _ (physicalSlotRoot_band ε t i a) (physicalSlotRoot_lower ε ha t i)
  have he : physicalRealSymbol (physicalSlotRoot ε a t i) = slotRoot ε a t i :=
    funext (physicalSlotRoot_value ε t i a)
  rw [he] at hh
  refine hh.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hs))
  have hx := mul_le_mul_of_nonneg_right (hf d i) (show 0 ≤ 4*m^2*K by positivity)
  have hy := mul_nonneg (mul_nonneg (sq_nonneg m) hK) (slotDecay_pos (1/64) i).le
  unfold m at *
  linarith only [hx,hy]

end HighDimensionalNeumannPolya
