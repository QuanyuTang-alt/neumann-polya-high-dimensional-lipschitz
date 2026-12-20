module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
Finite telescoping along increasing dyadic cutoffs. The bound has a
constant independent of the length of the telescope, allowing exact
eventual stationarity to identify an untruncated trace.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace HighDimensionalNeumannPolya

def expandingDyadicRadius (R : ℝ) (n : ℕ) : ℝ := (2 : ℝ) ^ n * R

theorem nat_add_one_le_two_pow (n : ℕ) : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    nlinarith only [ih, Nat.cast_nonneg (α := ℝ) n]

theorem expandingDyadicRadius_ge_add {R : ℝ} (hR : 1 ≤ R) (n : ℕ) :
    R + n ≤ expandingDyadicRadius R n := by
  have h := mul_le_mul_of_nonneg_right (nat_add_one_le_two_pow n)
    (zero_le_one.trans hR)
  have hn := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (α := ℝ) n)
  dsimp only [expandingDyadicRadius]
  nlinarith only [h, hn]

theorem expandingDyadicRadius_ge {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    R ≤ expandingDyadicRadius R n := by
  have h := (show (1 : ℝ) ≤ 2 by norm_num)
  simpa only [one_mul, expandingDyadicRadius] using
    mul_le_mul_of_nonneg_right (one_le_pow₀ h) hR

theorem expandingDyadicRadius_succ (R : ℝ) (n : ℕ) :
    expandingDyadicRadius R (n + 1) = 2 * expandingDyadicRadius R n := by
  simp only [expandingDyadicRadius, pow_succ]
  ring

theorem sum_geometric_le_inv {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    (∑ k ∈ Finset.range n, q ^ k) ≤ 1 / (1 - q) := by
  apply (le_div_iff₀ (sub_pos.mpr hq1)).mpr
  rw [geom_sum_mul_of_le_one hq1.le]
  exact sub_le_self _ (pow_nonneg hq n)

theorem sum_expandingDyadic_decay_le {η R : ℝ} (hη : 0 < η) (hR : 1 ≤ R) (n : ℕ) :
    (∑ k ∈ Finset.range n, Real.exp (-η * expandingDyadicRadius R k)) ≤
      Real.exp (-η * R) / (1 - Real.exp (-η)) := by
  have hq : 0 ≤ Real.exp (-η) := (Real.exp_pos _).le
  have hq1 : Real.exp (-η) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hη)
  have hterm (k : ℕ) : Real.exp (-η * expandingDyadicRadius R k) ≤
      Real.exp (-η * R) * Real.exp (-η) ^ k := by
    calc
      _ ≤ Real.exp (-η * (R + k)) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonpos_left (expandingDyadicRadius_ge_add hR k)
          (neg_nonpos.mpr hη.le)
      _ = _ := by
        rw [mul_add, Real.exp_add, ← Real.exp_nat_mul]
        rw [mul_comm (-η) (k : ℝ)]
  calc
    _ ≤ ∑ k ∈ Finset.range n, Real.exp (-η * R) * Real.exp (-η) ^ k :=
      Finset.sum_le_sum (fun k _ => hterm k)
    _ = Real.exp (-η * R) * ∑ k ∈ Finset.range n, Real.exp (-η) ^ k :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (-η * R) * (1 / (1 - Real.exp (-η))) :=
      mul_le_mul_of_nonneg_left (sum_geometric_le_inv hq hq1 n) (Real.exp_pos _).le
    _ = _ := by ring

theorem norm_sequence_sub_le_sum {H : Type*} [SeminormedAddCommGroup H]
    (g : ℕ → H) (n : ℕ) :
    ‖g n - g 0‖ ≤ ∑ k ∈ Finset.range n, ‖g (k + 1) - g k‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have he : g (n + 1) - g 0 = (g (n + 1) - g n) + (g n - g 0) := by
      abel
    rw [he]
    exact (norm_add_le _ _).trans (by linarith only [ih])

theorem norm_dyadic_telescope_le {H : Type*} [SeminormedAddCommGroup H]
    (g : ℝ → H) {C B η R : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hη : 0 < η)
    (hR : 1 ≤ R)
    (hstep : ∀ k : ℕ, ‖g (expandingDyadicRadius R (k + 1)) -
      g (expandingDyadicRadius R k)‖ ≤
        C * Real.exp (-η * expandingDyadicRadius R k) * B)
    (n : ℕ) :
    ‖g (expandingDyadicRadius R n) - g R‖ ≤
      C * B * Real.exp (-η * R) / (1 - Real.exp (-η)) := by
  have h := norm_sequence_sub_le_sum (fun k => g (expandingDyadicRadius R k)) n
  simp only [expandingDyadicRadius, pow_zero, one_mul] at h
  calc
    _ ≤ ∑ k ∈ Finset.range n,
        ‖g (expandingDyadicRadius R (k + 1)) - g (expandingDyadicRadius R k)‖ := h
    _ ≤ ∑ k ∈ Finset.range n, C * Real.exp (-η * expandingDyadicRadius R k) * B :=
      Finset.sum_le_sum (fun k _ => hstep k)
    _ = C * B * ∑ k ∈ Finset.range n, Real.exp (-η * expandingDyadicRadius R k) := by
      simp only [Finset.mul_sum]
      congr 1
      funext k
      ring
    _ ≤ C * B * (Real.exp (-η * R) / (1 - Real.exp (-η))) :=
      mul_le_mul_of_nonneg_left (sum_expandingDyadic_decay_le hη hR n)
        (mul_nonneg hC hB)
    _ = _ := by ring

end HighDimensionalNeumannPolya
