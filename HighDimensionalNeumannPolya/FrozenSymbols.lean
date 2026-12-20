module

public import HighDimensionalNeumannPolya.FrozenCutoff
public import HighDimensionalNeumannPolya.FrozenTrial

/-!
The manuscript's explicit regularization and frozen scalar symbols in
mathlib frequency coordinates. The regularization controls every allowed
translation and has bounds independent of the dimension.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point)
open FrozenTrial (cutoffRoot cutoffH cutoffM centralCutoff)

variable {d : ℕ}

def decayWeight (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) ^ 2

theorem decayWeight_pos (n : ℕ) : 0 < decayWeight n := by
  unfold decayWeight
  positivity

theorem decayWeight_le_telescoping (n : ℕ) :
    decayWeight n ≤ 2 / ((n : ℝ) + 1) - 2 / ((n : ℝ) + 2) := by
  unfold decayWeight
  field_simp
  nlinarith only [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]

theorem sum_decayWeight_range (n : ℕ) :
    ∑ i ∈ Finset.range n, decayWeight i ≤ 2 - 2 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := decayWeight_le_telescoping n
    simp only [Nat.cast_add, Nat.cast_one]
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
    linarith only [ih, h]

theorem sum_decayWeight_le_two (d : ℕ) :
    ∑ i : Fin d, decayWeight i.val ≤ 2 := by
  rw [Fin.sum_univ_eq_sum_range]
  exact (sum_decayWeight_range d).trans (sub_le_self _ (by positivity))

def physicalMomentum (ξ : Point d) : Point d := (2 * Real.pi) • ξ

theorem physicalMomentum_apply (ξ : Point d) (i : Fin d) :
    physicalMomentum ξ i = 2 * Real.pi * ξ i := rfl

theorem norm_physicalMomentum (ξ : Point d) :
    ‖physicalMomentum ξ‖ = 2 * Real.pi * ‖ξ‖ := by
  rw [physicalMomentum, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]

def regularization (ε : ℝ≥0) (ξ : Point d) : ℝ :=
  20 * ε * ∑ i : Fin d, decayWeight i.val *
    Real.sqrt (1 + (physicalMomentum ξ i) ^ 2)

theorem regularization_nonneg (ε : ℝ≥0) (ξ : Point d) :
    0 ≤ regularization ε ξ := by
  unfold regularization
  exact mul_nonneg (by positivity) (Finset.sum_nonneg
    fun i _ => mul_nonneg (decayWeight_pos i.val).le (Real.sqrt_nonneg _))

theorem regularization_continuous (ε : ℝ≥0) :
    Continuous (regularization (d := d) ε) := by
  unfold regularization physicalMomentum
  fun_prop

theorem abs_le_sqrt_one_add_sq (x : ℝ) :
    |x| ≤ Real.sqrt (1 + x ^ 2) := by
  have h := Real.sq_sqrt (by positivity : 0 ≤ 1 + x ^ 2)
  nlinarith only [h, sq_abs x, abs_nonneg x, Real.sqrt_nonneg (1 + x ^ 2)]

theorem sqrt_one_add_sq_le (x : ℝ) :
    Real.sqrt (1 + x ^ 2) ≤ 1 + |x| := by
  have h := Real.sq_sqrt (by positivity : 0 ≤ 1 + x ^ 2)
  nlinarith only [h, sq_abs x, abs_nonneg x, Real.sqrt_nonneg (1 + x ^ 2)]

theorem regularization_le (ε : ℝ≥0) (ξ : Point d) :
    regularization ε ξ ≤ 40 * ε * (1 + ‖physicalMomentum ξ‖) := by
  have hs : ∑ i : Fin d, decayWeight i.val *
      Real.sqrt (1 + (physicalMomentum ξ i) ^ 2) ≤
        (∑ i : Fin d, decayWeight i.val) * (1 + ‖physicalMomentum ξ‖) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (decayWeight_pos _).le
    have hi : |physicalMomentum ξ i| ≤ ‖physicalMomentum ξ‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (physicalMomentum ξ) i
    exact (sqrt_one_add_sq_le _).trans
      (add_le_add le_rfl hi)
  have hsum := mul_le_mul_of_nonneg_right (sum_decayWeight_le_two d)
    (by positivity : 0 ≤ 1 + ‖physicalMomentum ξ‖)
  have h := mul_le_mul_of_nonneg_left (hs.trans hsum)
    (by positivity : 0 ≤ 20 * (ε : ℝ))
  exact h.trans_eq (by ring)

def frozenXSymbol (ε : ℝ≥0) (p t : ℝ) (ξ : Point d) : ℝ :=
  p + t + regularization ε ξ - ‖physicalMomentum ξ‖ ^ 2

def frozenDSymbol (ε : ℝ≥0) (t : ℝ) (r ξ : Point d) : ℝ :=
  t + regularization ε ξ + 2 * ⟪physicalMomentum ξ, r⟫_ℝ + ‖r‖ ^ 2

theorem frozenDSymbol_ge (ε : ℝ≥0) (t : ℝ) (r ξ : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    t ≤ frozenDSymbol ε t r ξ := by
  have hi (i : Fin d) :
      0 ≤ 20 * ε * (decayWeight i.val *
        Real.sqrt (1 + (physicalMomentum ξ i) ^ 2)) +
          2 * (physicalMomentum ξ i * r i) := by
    have hab : |physicalMomentum ξ i * r i| ≤
        ε * decayWeight i.val * Real.sqrt (1 + (physicalMomentum ξ i) ^ 2) := by
      rw [abs_mul]
      calc
        _ ≤ |physicalMomentum ξ i| * (ε * decayWeight i.val) :=
          mul_le_mul_of_nonneg_left (hr i) (abs_nonneg _)
        _ ≤ Real.sqrt (1 + (physicalMomentum ξ i) ^ 2) *
            (ε * decayWeight i.val) :=
          mul_le_mul_of_nonneg_right (abs_le_sqrt_one_add_sq _)
            (mul_nonneg ε.coe_nonneg (decayWeight_pos _).le)
        _ = _ := by ring
    have hlow := (neg_abs_le (physicalMomentum ξ i * r i)).trans'
      (neg_le_neg hab)
    have hnon : 0 ≤ ε * decayWeight i.val *
        Real.sqrt (1 + (physicalMomentum ξ i) ^ 2) :=
      mul_nonneg (mul_nonneg ε.coe_nonneg (decayWeight_pos _).le) (Real.sqrt_nonneg _)
    nlinarith only [hlow, hnon]
  have hs := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hi i)
  have hinner : ⟪physicalMomentum ξ, r⟫_ℝ =
      ∑ i : Fin d, physicalMomentum ξ i * r i := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  rw [frozenDSymbol, regularization, hinner]
  linarith only [hs, sq_nonneg ‖r‖]

theorem frozenXSymbol_sub_D (ε : ℝ≥0) (p t : ℝ) (r ξ : Point d) :
    frozenXSymbol ε p t ξ - frozenDSymbol ε t r ξ =
      p - ‖physicalMomentum ξ + r‖ ^ 2 := by
  rw [frozenXSymbol, frozenDSymbol, norm_add_sq_real]
  ring

def physicalSupportRadius (ε : ℝ≥0) (p t : ℝ) : ℝ :=
  |p| + |t| + 80 * ε + 1

theorem physicalSupportRadius_pos (ε : ℝ≥0) (p t : ℝ) :
    0 < physicalSupportRadius ε p t := by
  unfold physicalSupportRadius
  positivity

def frozenFrequencyRadius (ε : ℝ≥0) (p t : ℝ) : ℝ≥0 :=
  ⟨physicalSupportRadius ε p t / (2 * Real.pi),
    div_nonneg (physicalSupportRadius_pos ε p t).le (by positivity)⟩

theorem frozenXSymbol_neg_outside (ε : ℝ≥0) (p t : ℝ) (ξ : Point d)
    (hξ : frozenFrequencyRadius ε p t < ‖ξ‖) :
    frozenXSymbol ε p t ξ < 0 := by
  have hu : physicalSupportRadius ε p t < ‖physicalMomentum ξ‖ := by
    rw [norm_physicalMomentum]
    simpa only [mul_comm] using
      (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hξ
  have hreg := regularization_le ε ξ
  have hA : 0 ≤ |p| + |t| + 40 * (ε : ℝ) := by positivity
  have hB : 0 ≤ 40 * (ε : ℝ) := by positivity
  have hmul : (|p| + |t| + 40 * ε) ≤
      (|p| + |t| + 40 * ε) * ‖physicalMomentum ξ‖ := by
    apply le_mul_of_one_le_right hA
    have hR : 1 ≤ physicalSupportRadius ε p t := by
      unfold physicalSupportRadius
      linarith only [abs_nonneg p, abs_nonneg t, ε.coe_nonneg]
    exact hR.trans hu.le
  unfold physicalSupportRadius at hu
  unfold frozenXSymbol
  nlinarith only [hreg, hu, hmul, le_abs_self p, le_abs_self t,
    norm_nonneg (physicalMomentum ξ), hA, hB]

theorem frozenCutoff_zero_outside (ε : ℝ≥0) (p t : ℝ) {a : ℝ}
    (ha : 0 < a) (ξ : Point d) (hξ : frozenFrequencyRadius ε p t < ‖ξ‖) :
    cutoffRoot a (frozenXSymbol ε p t ξ) = 0 :=
  FrozenTrial.cutoffRoot_zero ha
    ((frozenXSymbol_neg_outside ε p t ξ hξ).le.trans (by positivity))

end HighDimensionalNeumannPolya.ComplexNeumann
