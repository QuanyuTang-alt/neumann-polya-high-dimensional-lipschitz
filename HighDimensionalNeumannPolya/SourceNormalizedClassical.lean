module

public import HighDimensionalNeumannPolya.SourceInverseDenominator
public import HighDimensionalNeumannPolya.FrozenClassical

/-!
The normalized free symbol is the genuine scalar `m / (d_r² + l m_c)`.
It is represented by the same inverse-denominator multipliers as the trial.
Its strict counting set is the translated momentum ball, with exact Weyl
volume under the source's explicit large-energy conditions.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point)

variable {d : ℕ}

theorem cutoffM_nonneg_all (a x : ℝ) : 0 ≤ FrozenTrial.cutoffM a x := by
  have hk := FrozenTrial.cutoffRoot_nonneg a x
  have hklo := FrozenTrial.cutoffRoot_le_sqrt a x
  by_cases hx : 0 ≤ x
  · have hs := Real.sq_sqrt hx
    have h : FrozenTrial.cutoffH a x ≤ x := by
      unfold FrozenTrial.cutoffH
      nlinarith only [hk, hklo, hs, Real.sqrt_nonneg x]
    have hh : 0 ≤ FrozenTrial.cutoffH a x := sq_nonneg _
    unfold FrozenTrial.cutoffM
    have hp := mul_nonneg hh (sub_nonneg.mpr h)
    nlinarith only [hp, mul_nonneg hx hh]
  · have hz : FrozenTrial.cutoffRoot a x = 0 := by
      rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hx)] at hklo
      exact le_antisymm hklo hk
    simp only [FrozenTrial.cutoffM, FrozenTrial.cutoffH, hz, zero_pow (by decide : 2 ≠ 0),
      mul_zero, sub_zero, le_refl]

theorem cutoffM_le_positive_sq_all (a x : ℝ) :
    FrozenTrial.cutoffM a x ≤ max x 0 ^ 2 := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx]
    unfold FrozenTrial.cutoffM
    nlinarith only [sq_nonneg (x - FrozenTrial.cutoffH a x)]
  · have hz : FrozenTrial.cutoffRoot a x = 0 := by
      have h := FrozenTrial.cutoffRoot_le_sqrt a x
      rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hx)] at h
      exact le_antisymm h (FrozenTrial.cutoffRoot_nonneg a x)
    simp only [FrozenTrial.cutoffM, FrozenTrial.cutoffH, hz,
      zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero,
      max_eq_right (le_of_not_ge hx), le_refl]

def sourceCutoffMWeight (ε : ℝ≥0) (R : ℝ≥0) (p t a : ℝ) : FrequencyWeight d R where
  symbol := fun ξ => FrozenTrial.cutoffM a (frozenXSymbol ε p t ξ)
  measurable := by
    let x := frozenXSymbol (d := d) ε p t
    have hx : Continuous x := frozenXSymbol_continuous ε p t
    have hk : Continuous (fun ξ => FrozenTrial.cutoffRoot a (x ξ)) :=
      (FrozenTrial.cutoffRoot_continuous a).comp hx
    exact (((continuous_const.mul hx).mul (hk.pow 2)).sub ((hk.pow 2).pow 2)).measurable
  bound := ⟨(|p| + |t| + (regularizationWeight (d := d) ε R).bound) ^ 2, sq_nonneg _⟩
  abs_le ξ hξ := by
    rw [abs_of_nonneg (cutoffM_nonneg_all _ _)]
    apply (cutoffM_le_positive_sq_all _ _).trans
    have hg := (regularizationWeight (d := d) ε R).abs_le ξ hξ
    change |regularization ε ξ| ≤ (regularizationWeight (d := d) ε R).bound at hg
    have hx : frozenXSymbol ε p t ξ ≤ |p| + |t| + (regularizationWeight (d := d) ε R).bound := by
      unfold frozenXSymbol
      linarith only [hg, le_abs_self p, le_abs_self t, le_abs_self (regularization ε ξ),
        sq_nonneg ‖physicalMomentum ξ‖]
    have hmax : max (frozenXSymbol ε p t ξ) 0 ≤
        |p| + |t| + (regularizationWeight (d := d) ε R).bound :=
      max_le hx (by positivity)
    exact pow_le_pow_left₀ (le_max_right _ _) hmax 2

def sourceNormalizedClassicalSymbol (ε : ℝ≥0) (p t a l : ℝ) (r ξ : Point d) : ℝ :=
  FrozenTrial.cutoffM a (frozenXSymbol ε p t ξ) /
    ((frozenDSymbol ε t r ξ) ^ 2 +
      l * FrozenTrial.centralCutoff (‖physicalMomentum ξ‖ ^ 2 / p))

def sourceNormalizedClassicalWeight (ε : ℝ≥0) (R : ℝ≥0)
    (p t a l : ℝ) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) : FrequencyWeight d R :=
  ((sourceInverseDenominatorWeight ε R p t l ht hl r hr).mul
    (sourceCutoffMWeight ε R p t a)).mul
      (sourceInverseDenominatorWeight ε R p t l ht hl r hr)

theorem sourceNormalizedClassicalWeight_symbol (ε : ℝ≥0) (R : ℝ≥0)
    (p t a l : ℝ) (ht : 0 < t) (hl : 0 ≤ l) (r ξ : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    (sourceNormalizedClassicalWeight ε R p t a l ht hl r hr).symbol ξ =
      sourceNormalizedClassicalSymbol ε p t a l r ξ := by
  let b := (sourceDenominatorSquareWeight ε R p t l r).symbol ξ
  have hb : 0 ≤ b := (sq_pos_of_pos ht).le.trans
    (sourceDenominatorSquareWeight_ge ε R p t l ht.le hl r hr ξ)
  change (Real.sqrt b)⁻¹ * FrozenTrial.cutoffM a (frozenXSymbol ε p t ξ) *
    (Real.sqrt b)⁻¹ = _
  calc
    _ = FrozenTrial.cutoffM a (frozenXSymbol ε p t ξ) / (Real.sqrt b) ^ 2 := by
      rw [div_eq_mul_inv, pow_two, mul_inv]
      ring
    _ = _ := by
      rw [Real.sq_sqrt hb]
      change FrozenTrial.cutoffM a (frozenXSymbol ε p t ξ) /
        (sourceDenominatorSquareWeight ε R p t l r).symbol ξ = _
      rw [sourceDenominatorSquareWeight_symbol]
      rfl

theorem sourceNormalizedClassicalWeight_operator (ε : ℝ≥0) (R : ℝ≥0)
    (p t a l : ℝ) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    (sourceNormalizedClassicalWeight ε R p t a l ht hl r hr).operator =
      inverseDenominatorSqrt (sourceDenominatorSquare ε R p t l r) *
        (sourceCutoffMWeight ε R p t a).operator *
          inverseDenominatorSqrt (sourceDenominatorSquare ε R p t l r) := by
  let w := sourceInverseDenominatorWeight ε R p t l ht hl r hr
  let m : FrequencyWeight d R := sourceCutoffMWeight ε R p t a
  let W : frequencySpace (d := d) R →L[ℂ] frequencySpace (d := d) R := w.operator
  let M : frequencySpace (d := d) R →L[ℂ] frequencySpace (d := d) R := m.operator
  let B := sourceDenominatorSquare ε R p t l r
  have hw : W = inverseDenominatorSqrt B :=
    (sourceInverseDenominatorWeight_operator ε R p t l ht hl r hr).symm
  have hm : (w.mul m).operator = W * M := FrequencyWeight.mul_operator w m
  change ((w.mul m).mul w).operator = inverseDenominatorSqrt B * M * inverseDenominatorSqrt B
  calc
    _ = (w.mul m).operator * W := FrequencyWeight.mul_operator (w.mul m) w
    _ = W * M * W := congrArg
      (fun T : frequencySpace (d := d) R →L[ℂ] frequencySpace (d := d) R => T * W) hm
    _ = _ := congrArg₂
      (fun X Y : frequencySpace (d := d) R →L[ℂ] frequencySpace (d := d) R => X * M * Y) hw hw

theorem sourceNormalizedClassical_counting_iff (ε : ℝ≥0) {p t a l : ℝ} (r ξ : Point d)
    (hp : 8 ≤ p) (hpε : 256 * (ε : ℝ) ^ 2 ≤ p) (ha : 0 < a) (hat : a ≤ t)
    (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    1 < sourceNormalizedClassicalSymbol ε p t a l r ξ ↔
      ‖physicalMomentum ξ + r‖ ^ 2 < p := by
  have ht : 0 < t := ha.trans_le hat
  have hD : 0 < (frozenDSymbol ε t r ξ) ^ 2 +
      l * FrozenTrial.centralCutoff (‖physicalMomentum ξ‖ ^ 2 / p) := by
    have hg := frozenDSymbol_ge ε t r ξ hr
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (ht.trans_le hg))
      (mul_nonneg hl (FrozenTrial.centralCutoff_nonneg _))
  rw [sourceNormalizedClassicalSymbol, lt_div_iff₀ hD, one_mul]
  exact classical_counting_iff_uniform ε r ξ hp hpε ha hat hl hl2 hr

theorem sourceNormalizedClassical_counting_set (ε : ℝ≥0) {p t a l : ℝ} (r : Point d)
    (hp : 8 ≤ p) (hpε : 256 * (ε : ℝ) ^ 2 ≤ p) (ha : 0 < a) (hat : a ≤ t)
    (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    {ξ : Point d | 1 < sourceNormalizedClassicalSymbol ε p t a l r ξ} =
      Metric.ball (classicalBallCenter r) (classicalBallRadius p) := by
  ext ξ
  exact (sourceNormalizedClassical_counting_iff ε r ξ hp hpε ha hat hl hl2 hr).trans
    (classicalBall_iff (lt_of_lt_of_le (by norm_num) hp) r ξ)

theorem sourceNormalizedClassical_volume_eq_weyl (hd : 0 < d) (ε : ℝ≥0) {p t a l : ℝ}
    (r : Point d) (V : ℝ) (hp : 8 ≤ p) (hpε : 256 * (ε : ℝ) ^ 2 ≤ p)
    (ha : 0 < a) (hat : a ≤ t) (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    V * volume.real {ξ : Point d | 1 < sourceNormalizedClassicalSymbol ε p t a l r ξ} =
      weyl d V p := by
  rw [sourceNormalizedClassical_counting_set ε r hp hpε ha hat hl hl2 hr,
    volume_classicalBall hd (lt_of_lt_of_le (by norm_num) hp) r, weyl]
  ring

end HighDimensionalNeumannPolya.ComplexNeumann
