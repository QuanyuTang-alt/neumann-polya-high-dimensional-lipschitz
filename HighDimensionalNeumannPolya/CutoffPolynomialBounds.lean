module

public import HighDimensionalNeumannPolya.PolynomialSphereEnvelope

/-!
Explicit polynomial growth on nonnegative cutoff radii and its absorption
into an exponential. The constants do not contain a dimension or a domain.
-/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

def CutoffPolynomialBound (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R → |f R| ≤ C * (1 + R) ^ N

namespace CutoffPolynomialBound

theorem const (c : ℝ) : CutoffPolynomialBound (fun _ => c) :=
  ⟨|c|, 0, abs_nonneg _, fun _ _ => by rw [pow_zero, mul_one]⟩

theorem id : CutoffPolynomialBound (fun R => R) :=
  ⟨1, 1, by norm_num, fun R hR => by rw [abs_of_nonneg hR, pow_one, one_mul]; linarith⟩

theorem add {f g : ℝ → ℝ} (hf : CutoffPolynomialBound f) (hg : CutoffPolynomialBound g) :
    CutoffPolynomialBound (fun R => f R + g R) := by
  obtain ⟨C, N, hC, hf⟩ := hf
  obtain ⟨D, M, hD, hg⟩ := hg
  refine ⟨C + D, N + M, add_nonneg hC hD, ?_⟩
  intro R hR
  have hbase : 1 ≤ 1 + R := by linarith
  exact ((abs_add_le _ _).trans (add_le_add (hf R hR) (hg R hR))).trans
    ((add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase (Nat.le_add_right N M)) hC)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase (Nat.le_add_left M N)) hD)).trans_eq
        (by ring))

theorem mul {f g : ℝ → ℝ} (hf : CutoffPolynomialBound f) (hg : CutoffPolynomialBound g) :
    CutoffPolynomialBound (fun R => f R * g R) := by
  obtain ⟨C, N, hC, hf⟩ := hf
  obtain ⟨D, M, hD, hg⟩ := hg
  refine ⟨C * D, N + M, mul_nonneg hC hD, ?_⟩
  intro R hR
  rw [abs_mul]
  exact (mul_le_mul (hf R hR) (hg R hR) (abs_nonneg _) (by positivity)).trans_eq
    (by rw [pow_add]; ring)

theorem pow {f : ℝ → ℝ} (hf : CutoffPolynomialBound f) (N : ℕ) :
    CutoffPolynomialBound (fun R => f R ^ N) := by
  induction N with
  | zero => simpa only [pow_zero] using const 1
  | succ N ih => simpa only [pow_succ] using ih.mul hf

theorem sqrt {f : ℝ → ℝ} (hf : CutoffPolynomialBound f) :
    CutoffPolynomialBound (fun R => Real.sqrt (f R)) := by
  obtain ⟨C, N, hC, hf⟩ := hf
  refine ⟨1 + C, N, by positivity, ?_⟩
  intro R hR
  have hroot : Real.sqrt (f R) ≤ 1 + |f R| := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have h := le_abs_self (f R)
    nlinarith only [h, abs_nonneg (f R), sq_nonneg (f R)]
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  have hone : 1 ≤ (1 + R) ^ N := one_le_pow₀ (by linarith)
  exact hroot.trans ((add_le_add hone (hf R hR)).trans_eq (by ring))

theorem double {f : ℝ → ℝ} (hf : CutoffPolynomialBound f) :
    CutoffPolynomialBound (fun R => f (2 * R)) := by
  obtain ⟨C, N, hC, hf⟩ := hf
  refine ⟨C * 2 ^ N, N, by positivity, ?_⟩
  intro R hR
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + 2 * R)
    (show 1 + 2 * R ≤ 2 * (1 + R) by linarith) N
  exact (hf (2 * R) (by positivity)).trans
    ((mul_le_mul_of_nonneg_left hp hC).trans_eq (by rw [mul_pow]; ring))

theorem of_abs_le {f g : ℝ → ℝ} (hg : CutoffPolynomialBound g)
    (h : ∀ R : ℝ, 0 ≤ R → |f R| ≤ |g R|) : CutoffPolynomialBound f := by
  obtain ⟨C, N, hC, hg⟩ := hg
  exact ⟨C, N, hC, fun R hR => (h R hR).trans (hg R hR)⟩

theorem exponential_absorption {f : ℝ → ℝ} (hf : CutoffPolynomialBound f)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R →
      |f R| * Real.exp (-η * R) ≤ C * Real.exp (-η * R / 2) := by
  obtain ⟨C, N, hC, hf⟩ := hf
  let D := (N.factorial : ℝ) / (η / 2) ^ N
  refine ⟨C * D * Real.exp (η / 2), by dsimp only [D]; positivity, ?_⟩
  intro R hR
  have hp := polynomial_le_scaled_exp N (show 0 < η / 2 by linarith)
    (show 0 ≤ 1 + R by positivity)
  apply (mul_le_mul_of_nonneg_right (hf R hR) (Real.exp_pos _).le).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC)
    (Real.exp_pos _).le).trans_eq
  dsimp only [D]
  simp only [mul_assoc, ← Real.exp_add]
  congr 3
  ring

theorem shifted_exponential_absorption {f : ℝ → ℝ} (hf : CutoffPolynomialBound f)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R →
      |f R| * Real.exp (-η * (R - 1)) ≤ C * Real.exp (-η * R / 2) := by
  obtain ⟨C, hC, h⟩ := hf.exponential_absorption hη
  refine ⟨C * Real.exp η, by positivity, ?_⟩
  intro R hR
  have he : Real.exp (-η * (R - 1)) = Real.exp (-η * R) * Real.exp η := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (h R hR) (Real.exp_pos _).le).trans_eq (by ring)

end CutoffPolynomialBound

end HighDimensionalNeumannPolya
