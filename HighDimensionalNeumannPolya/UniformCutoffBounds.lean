module

public import HighDimensionalNeumannPolya.ConvexExponentialBudgets

/-! Cutoff growth with one constant before an entire parameter family. -/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

def UniformCutoffPolynomialBound {ι : Type*} (f : ι → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ i R, 0 ≤ R → |f i R| ≤ C * (1 + R) ^ N

def UniformCutoffExponentialBound {ι : Type*} (η : ℝ) (f : ι → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i R, 0 ≤ R → |f i R| ≤ C * Real.exp (-η * R)

namespace UniformCutoffPolynomialBound

variable {ι : Type*}

theorem of_scalar {f : ℝ → ℝ} (hf : CutoffPolynomialBound f) :
    UniformCutoffPolynomialBound (fun (_ : ι) R => f R) := by
  obtain ⟨C, N, hC, hf⟩ := hf
  exact ⟨C, N, hC, fun _ R hR => hf R hR⟩

theorem param {z : ι → ℝ} {C : ℝ} (hC : 0 ≤ C) (hz : ∀ i, |z i| ≤ C) :
    UniformCutoffPolynomialBound (fun i _ => z i) :=
  ⟨C, 0, hC, fun i _ _ => by simpa only [pow_zero, mul_one] using hz i⟩

theorem add {f g : ι → ℝ → ℝ}
    (hf : UniformCutoffPolynomialBound f) (hg : UniformCutoffPolynomialBound g) :
    UniformCutoffPolynomialBound (fun i R => f i R + g i R) := by
  obtain ⟨C, N, hC, hf⟩ := hf
  obtain ⟨D, M, hD, hg⟩ := hg
  refine ⟨C + D, N + M, add_nonneg hC hD, ?_⟩
  intro i R hR
  have hb : 1 ≤ 1 + R := by linarith
  exact ((abs_add_le _ _).trans (add_le_add (hf i R hR) (hg i R hR))).trans
    ((add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (Nat.le_add_right N M)) hC)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (Nat.le_add_left M N)) hD)).trans_eq
        (by ring))

theorem mul {f g : ι → ℝ → ℝ}
    (hf : UniformCutoffPolynomialBound f) (hg : UniformCutoffPolynomialBound g) :
    UniformCutoffPolynomialBound (fun i R => f i R * g i R) := by
  obtain ⟨C, N, hC, hf⟩ := hf
  obtain ⟨D, M, hD, hg⟩ := hg
  refine ⟨C * D, N + M, mul_nonneg hC hD, ?_⟩
  intro i R hR
  rw [abs_mul]
  exact (mul_le_mul (hf i R hR) (hg i R hR) (abs_nonneg _) (by positivity)).trans_eq
    (by rw [pow_add]; ring)

theorem exponential_absorption {f : ι → ℝ → ℝ}
    (hf : UniformCutoffPolynomialBound f) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i R, 0 ≤ R →
      |f i R| * Real.exp (-η * R) ≤ C * Real.exp (-η * R / 2) := by
  obtain ⟨C, N, hC, hf⟩ := hf
  have hb : CutoffPolynomialBound (fun R => C * (1 + R) ^ N) :=
    (CutoffPolynomialBound.const C).mul
      (((CutoffPolynomialBound.const 1).add CutoffPolynomialBound.id).pow N)
  obtain ⟨D, hD, hbound⟩ := hb.exponential_absorption hη
  refine ⟨D, hD, fun i R hR => ?_⟩
  exact (mul_le_mul_of_nonneg_right
    ((hf i R hR).trans (le_abs_self _)) (Real.exp_pos _).le).trans (hbound R hR)

end UniformCutoffPolynomialBound

namespace UniformCutoffExponentialBound

variable {ι : Type*}

theorem of_scalar {η : ℝ} {f : ℝ → ℝ} (hf : CutoffExponentialBound η f) :
    UniformCutoffExponentialBound η (fun (_ : ι) R => f R) := by
  obtain ⟨C, hC, hf⟩ := hf
  exact ⟨C, hC, fun _ R hR => hf R hR⟩

theorem add {η : ℝ} {f g : ι → ℝ → ℝ}
    (hf : UniformCutoffExponentialBound η f) (hg : UniformCutoffExponentialBound η g) :
    UniformCutoffExponentialBound η (fun i R => f i R + g i R) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  refine ⟨C + D, add_nonneg hC hD, fun i R hR => ?_⟩
  exact ((abs_add_le _ _).trans (add_le_add (hf i R hR) (hg i R hR))).trans_eq (by ring)

theorem const_mul {η : ℝ} {f : ι → ℝ → ℝ}
    (hf : UniformCutoffExponentialBound η f) (z : ℝ) :
    UniformCutoffExponentialBound η (fun i R => z * f i R) := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨|z| * C, mul_nonneg (abs_nonneg _) hC, fun i R hR => ?_⟩
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (hf i R hR) (abs_nonneg _)).trans_eq (by ring)

theorem mono {η θ : ℝ} {f : ι → ℝ → ℝ}
    (hf : UniformCutoffExponentialBound η f) (hθ : θ ≤ η) :
    UniformCutoffExponentialBound θ f := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨C, hC, fun i R hR => (hf i R hR).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith only [hθ, hR])) hC

theorem mul_polynomial {η : ℝ} {f g : ι → ℝ → ℝ}
    (hf : UniformCutoffExponentialBound η f) (hg : UniformCutoffPolynomialBound g)
    (hη : 0 < η) :
    UniformCutoffExponentialBound (η / 2) (fun i R => f i R * g i R) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg.exponential_absorption hη
  refine ⟨C * D, mul_nonneg hC hD, fun i R hR => ?_⟩
  rw [abs_mul]
  calc
    _ ≤ C * Real.exp (-η * R) * |g i R| :=
      mul_le_mul_of_nonneg_right (hf i R hR) (abs_nonneg _)
    _ = C * (|g i R| * Real.exp (-η * R)) := by ring
    _ ≤ C * (D * Real.exp (-η * R / 2)) := mul_le_mul_of_nonneg_left (hg i R hR) hC
    _ = _ := by rw [show -η * R / 2 = -(η / 2) * R by ring]; ring

end UniformCutoffExponentialBound

end HighDimensionalNeumannPolya
