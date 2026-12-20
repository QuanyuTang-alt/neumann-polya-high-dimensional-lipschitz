module

public import HighDimensionalNeumannPolya.EdgeProfiles
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-! Uniform convergence of all five actual regularized profiles. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace HighDimensionalNeumannPolya

theorem abs_power_difference_le_degree {k l : ℝ}
    (hk : |k| ≤ 1) (hl : |l| ≤ 1) (n : ℕ) :
    |k ^ n - l ^ n| ≤ n * |k - l| := by
  have hm : max |k| |l| ≤ 1 := max_le hk hl
  have hp : max |k| |l| ^ (n - 1) ≤ 1 :=
    (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg k)) hm (n - 1)).trans_eq (one_pow _)
  calc
    _ ≤ |k - l| * n * max |k| |l| ^ (n - 1) := abs_pow_sub_pow_le k l n
    _ ≤ |k - l| * n := mul_le_of_le_one_right (by positivity) hp
    _ = _ := mul_comm _ _

theorem edgeProfile_lipschitz_on_unit {x k l : ℝ}
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hk : |k| ≤ 1) (hl : |l| ≤ 1) (b : EdgeKind) :
    |edgeProfile (fun _ => k) b x - edgeProfile (fun _ => l) b x| ≤
      8 * |k - l| := by
  have h₂ := abs_power_difference_le_degree hk hl 2
  have h₃ := abs_power_difference_le_degree hk hl 3
  have h₄ := abs_power_difference_le_degree hk hl 4
  norm_num only [Nat.cast_ofNat] at h₂ h₃ h₄
  have hxmul : |x * (k - l)| ≤ |k - l| := by
    rw [abs_mul, abs_of_nonneg hx]
    exact mul_le_of_le_one_left (abs_nonneg _) hx1
  have hxmul₂ : |2 * x * (k ^ 2 - l ^ 2)| ≤ 2 * |k ^ 2 - l ^ 2| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_right (by linarith only [hx1]) (abs_nonneg _)
  cases b with
  | root =>
    change |k - l| ≤ _
    nlinarith only [abs_nonneg (k - l)]
  | square =>
    change |k * k - l * l| ≤ _
    rw [← pow_two, ← pow_two]
    nlinarith only [h₂, abs_nonneg (k - l)]
  | xroot =>
    change |x * k - x * l| ≤ _
    rw [← mul_sub]
    nlinarith only [hxmul, abs_nonneg (k - l)]
  | defect =>
    calc
      _ = |x * (k - l) - (k ^ 3 - l ^ 3)| := by
        congr 1
        dsimp only [edgeProfile]
        ring
      _ ≤ |x * (k - l)| + |k ^ 3 - l ^ 3| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (x * (k - l)) (k ^ 3 - l ^ 3)
      _ ≤ _ := by nlinarith only [hxmul, h₃, abs_nonneg (k - l)]
  | numerator =>
    calc
      _ = |2 * x * (k ^ 2 - l ^ 2) - (k ^ 4 - l ^ 4)| := by
        congr 1
        dsimp only [edgeProfile]
        ring
      _ ≤ |2 * x * (k ^ 2 - l ^ 2)| + |k ^ 4 - l ^ 4| := by
        simpa only [Real.norm_eq_abs] using
          norm_sub_le (2 * x * (k ^ 2 - l ^ 2)) (k ^ 4 - l ^ 4)
      _ ≤ _ := by nlinarith only [hxmul₂, h₂, h₄]

theorem regularizedEdgeProfile_eq_sharp {a x : ℝ} (ha : 0 < a) (hx : a ≤ x)
    (b : EdgeKind) : regularizedEdgeProfile a b x = sharpEdgeProfile b x := by
  cases b <;> simp only [regularizedEdgeProfile, sharpEdgeProfile, edgeProfile,
    FrozenTrial.cutoffRoot_eq_sqrt ha hx]

private theorem edgeProfile_eval (f : ℝ → ℝ) (b : EdgeKind) (x : ℝ) :
    edgeProfile (fun _ => f x) b x = edgeProfile f b x := by
  cases b <;> rfl

theorem regularizedEdgeProfile_error_le {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (b : EdgeKind) (x : ℝ) :
    ‖regularizedEdgeProfile a b x - sharpEdgeProfile b x‖ ≤ 8 * Real.sqrt a := by
  by_cases hxa : a ≤ x
  · rw [regularizedEdgeProfile_eq_sharp ha hxa, sub_self, norm_zero]
    positivity
  · by_cases hx : x ≤ 0
    · rw [(regularizedEdgeProfile_bounds ha b).zero x hx,
        (sharpEdgeProfile_bounds b).zero x hx, sub_self, norm_zero]
      positivity
    · have hx0 : 0 < x := lt_of_not_ge hx
      have hx1 : x ≤ 1 := (le_of_not_ge hxa).trans ha1
      have hs1 : Real.sqrt x ≤ 1 := Real.sqrt_le_one.mpr hx1
      have hk : |FrozenTrial.cutoffRoot a x| ≤ 1 := by
        rw [abs_of_nonneg (FrozenTrial.cutoffRoot_nonneg _ _)]
        exact (FrozenTrial.cutoffRoot_le_sqrt a x).trans hs1
      have hl : |Real.sqrt x| ≤ 1 := by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        exact hs1
      have he := edgeProfile_lipschitz_on_unit hx0.le hx1 hk hl b
      have heq : edgeProfile (fun _ => FrozenTrial.cutoffRoot a x) b x =
          regularizedEdgeProfile a b x := edgeProfile_eval (FrozenTrial.cutoffRoot a) b x
      have heq' : edgeProfile (fun _ => Real.sqrt x) b x = sharpEdgeProfile b x :=
        edgeProfile_eval Real.sqrt b x
      rw [heq, heq', ← Real.norm_eq_abs] at he
      exact he.trans (mul_le_mul_of_nonneg_left
        (FrozenTrial.abs_cutoffRoot_sub_sqrt_le ha x) (by norm_num))

theorem regularizedEdgeProfile_uniform_convergence (b : EdgeKind) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ a : ℝ, 0 < a → a < δ →
        ∀ x : ℝ, ‖regularizedEdgeProfile a b x - sharpEdgeProfile b x‖ < ε := by
  intro ε hε
  refine ⟨min 1 ((ε / 8) ^ 2), lt_min (by norm_num) (by positivity), ?_⟩
  intro a ha haδ x
  have ha1 : a ≤ 1 := (lt_min_iff.mp haδ).1.le
  have hasq : a < (ε / 8) ^ 2 := (lt_min_iff.mp haδ).2
  apply (regularizedEdgeProfile_error_le ha ha1 b x).trans_lt
  have hsa : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have hsa2 := Real.sq_sqrt ha.le
  nlinarith only [hasq, hsa, hsa2, hε]

end HighDimensionalNeumannPolya
