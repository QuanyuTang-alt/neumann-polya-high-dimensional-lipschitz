module

public import HighDimensionalNeumannPolya.SourceColumnHeatSplit

/-!
The scalar near/far layer estimates for the actual position column.
The damping time is chosen explicitly; polynomial absorption gives a
common positive decay rate independent of every layer index.
-/

@[expose] public noncomputable section

open scoped NNReal

namespace HighDimensionalNeumannPolya

def sourceColumnWordRate (ε : ℝ≥0) : ℝ := sourcePositionWordRate ε / 8

theorem sourceColumnWordRate_pos (ε : ℝ≥0) : 0 < sourceColumnWordRate ε :=
  div_pos (sourcePositionWordRate_pos ε) (by norm_num)

def sourceColumnHeatTime (c : ℝ) (n : ℕ) : ℝ≥0 :=
  ⟨Real.exp (-c * (n : ℝ) / 2), (Real.exp_pos _).le⟩

theorem sourceColumnHeatTime_pos (c : ℝ) (n : ℕ) :
    0 < sourceColumnHeatTime c n := Real.exp_pos _

theorem sourceColumnHeatTime_le_one {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    sourceColumnHeatTime c n ≤ 1 := by
  change Real.exp (-c * (n : ℝ) / 2) ≤ 1
  exact Real.exp_le_one_iff.mpr (by
    nlinarith only [mul_nonneg hc (Nat.cast_nonneg n)])

theorem sourceColumn_near_scalar_decay {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ m n j : ℕ, n ≤ 2 * m + 10 →
      ((n : ℝ) + 3) ^ N * Real.exp (-c * ((m : ℝ) + (j : ℝ))) ≤
        Q * Real.exp (-(c / 8) * ((max m n : ℕ) + (j : ℝ))) := by
  have hp : CutoffPolynomialBound (fun R : ℝ => (2 * R + 13) ^ N) :=
    ((CutoffPolynomialBound.const 2).mul CutoffPolynomialBound.id |>.add
      (CutoffPolynomialBound.const 13)).pow N
  obtain ⟨Q, hQ, h⟩ := hp.exponential_absorption hc
  refine ⟨Q * Real.exp (5 * c / 4), by positivity, ?_⟩
  intro m n j hn
  have hn' : (n : ℝ) ≤ 2 * (m : ℝ) + 10 := by exact_mod_cast hn
  have hmax : (max m n : ℕ) ≤ 2 * (m : ℝ) + 10 := by
    rw [Nat.cast_max]
    exact max_le (by nlinarith only [Nat.cast_nonneg (α := ℝ) m]) hn'
  have habs := h (m : ℝ) (Nat.cast_nonneg m)
  rw [abs_of_nonneg (by positivity)] at habs
  have hpoly := pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ) + 3)
    (show (n : ℝ) + 3 ≤ 2 * (m : ℝ) + 13 by linarith) N
  have he : -c * ((m : ℝ) + (j : ℝ)) = -c * (m : ℝ) + -c * (j : ℝ) := by ring
  rw [he, Real.exp_add, ← mul_assoc]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le) (Real.exp_pos _).le).trans
  apply (mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le).trans
  rw [mul_assoc, ← Real.exp_add]
  have hcompare : -c * (m : ℝ) / 2 + -c * (j : ℝ) ≤
      5 * c / 4 + -(c / 8) * ((max m n : ℕ) + (j : ℝ)) := by
    nlinarith only [mul_nonneg hc.le (sub_nonneg.mpr hmax),
      mul_nonneg hc.le (Nat.cast_nonneg m), mul_nonneg hc.le (Nat.cast_nonneg j)]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcompare) hQ).trans_eq
    (by rw [Real.exp_add]; ring)

theorem sourceColumn_far_scalar_decay {c QE QC : ℝ}
    (hc : 0 < c) (hQE : 0 ≤ QE) (hQC : 0 ≤ QC) (N : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ m₁ m₂ n j : ℕ, m₁ ≤ n → m₂ ≤ n →
      QE * ((n : ℝ) + 3) ^ N * ((sourceColumnHeatTime c n : ℝ) / 2) *
          Real.exp (-c * ((max m₁ m₂ : ℕ) + (j : ℝ))) +
        2 * QC * ((m₁ : ℝ) + 3) ^ N * ((m₂ : ℝ) + 3) ^ N /
          (sourceColumnHeatTime c n : ℝ) * Real.exp (-(2 * c) * ((n : ℝ) + (j : ℝ))) ≤
        Q * Real.exp (-(c / 8) * ((max (max m₁ m₂) n : ℕ) + (j : ℝ))) := by
  have hp : CutoffPolynomialBound (fun R : ℝ => (R + 3) ^ (2 * N)) :=
    (CutoffPolynomialBound.id.add (CutoffPolynomialBound.const 3)).pow (2 * N)
  obtain ⟨Q, hQ, h⟩ := hp.exponential_absorption (div_pos hc (by norm_num : (0 : ℝ) < 2))
  refine ⟨(QE + 2 * QC) * Q, by positivity, ?_⟩
  intro m₁ m₂ n j hm₁ hm₂
  have hm₁' : (m₁ : ℝ) ≤ n := by exact_mod_cast hm₁
  have hm₂' : (m₂ : ℝ) ≤ n := by exact_mod_cast hm₂
  have hmax : max (max m₁ m₂) n = n := max_eq_right (max_le hm₁ hm₂)
  rw [hmax]
  have hpoly₁ : ((n : ℝ) + 3) ^ N ≤ ((n : ℝ) + 3) ^ (2 * N) :=
    pow_le_pow_right₀ (by nlinarith only [Nat.cast_nonneg (α := ℝ) n]) (by omega)
  have hpoly₂ : ((m₁ : ℝ) + 3) ^ N * ((m₂ : ℝ) + 3) ^ N ≤
      ((n : ℝ) + 3) ^ (2 * N) := by
    rw [show 2 * N = N + N by omega, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) N)
      (pow_le_pow_left₀ (by positivity) (by linarith) N) (by positivity) (by positivity)
  have hfirst : QE * ((n : ℝ) + 3) ^ N * ((sourceColumnHeatTime c n : ℝ) / 2) *
      Real.exp (-c * ((max m₁ m₂ : ℕ) + (j : ℝ))) ≤
        QE * ((n : ℝ) + 3) ^ (2 * N) *
          Real.exp (-c * (n : ℝ) / 2 - c * (j : ℝ)) := by
    change QE * ((n : ℝ) + 3) ^ N * (Real.exp (-c * (n : ℝ) / 2) / 2) *
      Real.exp (-c * ((max m₁ m₂ : ℕ) + (j : ℝ))) ≤ _
    have he : Real.exp (-c * ((max m₁ m₂ : ℕ) + (j : ℝ))) ≤
        Real.exp (-c * (j : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hc.le (Nat.cast_nonneg (max m₁ m₂))])
    calc
      _ ≤ QE * ((n : ℝ) + 3) ^ (2 * N) * Real.exp (-c * (n : ℝ) / 2) *
          Real.exp (-c * (j : ℝ)) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hpoly₁ hQE)
          (by linarith only [(Real.exp_pos (-c * (n : ℝ) / 2)).le])
          (by positivity) (by positivity)) he (by positivity) (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hsecond : 2 * QC * ((m₁ : ℝ) + 3) ^ N * ((m₂ : ℝ) + 3) ^ N /
      (sourceColumnHeatTime c n : ℝ) * Real.exp (-(2 * c) * ((n : ℝ) + (j : ℝ))) ≤
        2 * QC * ((n : ℝ) + 3) ^ (2 * N) *
          Real.exp (-c * (n : ℝ) / 2 - c * (j : ℝ)) := by
    change 2 * QC * ((m₁ : ℝ) + 3) ^ N * ((m₂ : ℝ) + 3) ^ N /
      Real.exp (-c * (n : ℝ) / 2) * Real.exp (-(2 * c) * ((n : ℝ) + (j : ℝ))) ≤ _
    rw [div_eq_mul_inv, ← Real.exp_neg, mul_assoc, ← Real.exp_add]
    have he : Real.exp (-(-c * (n : ℝ) / 2) + -(2 * c) * ((n : ℝ) + (j : ℝ))) ≤
        Real.exp (-c * (n : ℝ) / 2 - c * (j : ℝ)) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_nonneg hc.le (Nat.cast_nonneg n),
        mul_nonneg hc.le (Nat.cast_nonneg j)]
    have hp' : 2 * QC * ((m₁ : ℝ) + 3) ^ N * ((m₂ : ℝ) + 3) ^ N ≤
        2 * QC * ((n : ℝ) + 3) ^ (2 * N) := by
      simpa only [mul_assoc] using
        (mul_le_mul_of_nonneg_left hpoly₂ (by positivity : 0 ≤ 2 * QC))
    exact mul_le_mul hp' he (by positivity) (by positivity)
  have habs := h (n : ℝ) (Nat.cast_nonneg n)
  rw [abs_of_nonneg (by positivity)] at habs
  have hcommon : ((n : ℝ) + 3) ^ (2 * N) *
      Real.exp (-c * (n : ℝ) / 2 - c * (j : ℝ)) ≤
        Q * Real.exp (-(c / 8) * ((n : ℝ) + (j : ℝ))) := by
    have he : -c * (n : ℝ) / 2 - c * (j : ℝ) =
        -(c / 2) * (n : ℝ) + -c * (j : ℝ) := by ring
    rw [he, Real.exp_add, ← mul_assoc]
    apply (mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le).trans
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      nlinarith only [mul_nonneg hc.le (Nat.cast_nonneg n),
        mul_nonneg hc.le (Nat.cast_nonneg j)])) hQ
  apply (add_le_add hfirst hsecond).trans
  calc
    _ = (QE + 2 * QC) * (((n : ℝ) + 3) ^ (2 * N) *
        Real.exp (-c * (n : ℝ) / 2 - c * (j : ℝ))) := by ring
    _ ≤ (QE + 2 * QC) * (Q * Real.exp (-(c / 8) * ((n : ℝ) + (j : ℝ)))) :=
      mul_le_mul_of_nonneg_left hcommon (by positivity)
    _ = _ := by ring

end HighDimensionalNeumannPolya
