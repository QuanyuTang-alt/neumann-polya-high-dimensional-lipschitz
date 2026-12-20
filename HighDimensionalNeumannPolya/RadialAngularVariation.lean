module

public import HighDimensionalNeumannPolya.GaussianAngularCoupling

/-!
Radial variation of the actual spherical angular mean on s <= d/4.
The Lipschitz constant and derivative bound are of order 1/d.
The derivative bound alone does not claim differentiability.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

def radialAngularMean (ε : ℝ≥0) (r : Point d) (a : ℝ × ℝ → ℝ) (s : ℝ) : ℝ :=
  sphereAngularMean ε r a (Real.sqrt ((d : ℝ) / 2 - s))

theorem sqrt_shell_sub_le (hd : 0 < d) {s t : ℝ}
    (hs : s ≤ (d : ℝ) / 4) (ht : t ≤ (d : ℝ) / 4) :
    |Real.sqrt ((d : ℝ) / 2 - s) - Real.sqrt ((d : ℝ) / 2 - t)| ≤
      |s - t| / Real.sqrt d := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hD := Real.sqrt_pos.mpr hdpos
  have hD2 := Real.sq_sqrt hd0
  have hs2 := Real.sq_sqrt (show 0 ≤ (d : ℝ) / 2 - s by linarith only [hd0, hs])
  have ht2 := Real.sq_sqrt (show 0 ≤ (d : ℝ) / 2 - t by linarith only [hd0, ht])
  have hs0 := Real.sqrt_nonneg ((d : ℝ) / 2 - s)
  have ht0 := Real.sqrt_nonneg ((d : ℝ) / 2 - t)
  have hslo : Real.sqrt d / 2 ≤ Real.sqrt ((d : ℝ) / 2 - s) := by
    nlinarith only [hs2, hD2, hs, hs0, hD]
  have htlo : Real.sqrt d / 2 ≤ Real.sqrt ((d : ℝ) / 2 - t) := by
    nlinarith only [ht2, hD2, ht, ht0, hD]
  have he : t - s = (Real.sqrt ((d : ℝ) / 2 - s) -
      Real.sqrt ((d : ℝ) / 2 - t)) * (Real.sqrt ((d : ℝ) / 2 - s) +
        Real.sqrt ((d : ℝ) / 2 - t)) := by
    nlinarith only [hs2, ht2]
  have hprod : |s - t| = |Real.sqrt ((d : ℝ) / 2 - s) -
      Real.sqrt ((d : ℝ) / 2 - t)| * (Real.sqrt ((d : ℝ) / 2 - s) +
        Real.sqrt ((d : ℝ) / 2 - t)) := by
    conv_lhs => rw [abs_sub_comm s t, he, abs_mul,
      abs_of_pos (show 0 < Real.sqrt ((d : ℝ) / 2 - s) +
        Real.sqrt ((d : ℝ) / 2 - t) by linarith only [hslo, htlo, hD])]
  apply (le_div_iff₀ hD).mpr
  rw [hprod]
  exact mul_le_mul_of_nonneg_left (by linarith only [hslo, htlo]) (abs_nonneg _)

theorem radialAngularMean_sub_le (hd : 0 < d)
    (ε : ℝ≥0) (r : Point d) {a : ℝ × ℝ → ℝ} {K : ℝ≥0}
    (ha : LipschitzWith K a) {s t : ℝ}
    (hs : s ≤ (d : ℝ) / 4) (ht : t ≤ (d : ℝ) / 4) :
    |radialAngularMean ε r a s - radialAngularMean ε r a t| ≤
      (K * (40 * ε + ‖r‖) / d) * |s - t| := by
  have h := sphereAngularMean_sub_le hd ε r
    (Real.sqrt ((d : ℝ) / 2 - s)) (Real.sqrt ((d : ℝ) / 2 - t)) ha
  have hC : 0 ≤ K * (40 * ε + ‖r‖) := by positivity
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have he : K * (40 * ε + ‖r‖) * (|s - t| / Real.sqrt d) / Real.sqrt d =
      (K * (40 * ε + ‖r‖) / d) * |s - t| := by
    rw [← mul_div_assoc, div_div, ← pow_two, Real.sq_sqrt hd0]
    ring
  exact h.trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sqrt_shell_sub_le hd hs ht) hC)
      (Real.sqrt_nonneg _)).trans_eq he)

theorem lipschitzOn_radialAngularMean (hd : 0 < d)
    (ε : ℝ≥0) (r : Point d) {a : ℝ × ℝ → ℝ} {K : ℝ≥0}
    (ha : LipschitzWith K a) :
    LipschitzOnWith ⟨K * (40 * ε + ‖r‖) / d, by positivity⟩
      (radialAngularMean ε r a) (Iic ((d : ℝ) / 4)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  change |radialAngularMean ε r a s - radialAngularMean ε r a t| ≤
    (K * (40 * ε + ‖r‖) / d) * |s - t|
  exact radialAngularMean_sub_le hd ε r ha hs ht

theorem deriv_radialAngularMean_le (hd : 0 < d)
    (ε : ℝ≥0) (r : Point d) {a : ℝ × ℝ → ℝ} {K : ℝ≥0}
    (ha : LipschitzWith K a) {s : ℝ} (hs : s < (d : ℝ) / 4) :
    |deriv (radialAngularMean ε r a) s| ≤ K * (40 * ε + ‖r‖) / d := by
  have h := norm_deriv_le_of_lipschitzOn (Iic_mem_nhds hs)
    (lipschitzOn_radialAngularMean hd ε r ha)
  exact h

theorem radialAngularMean_source_sub_le (hd : 0 < d)
    (ε : ℝ≥0) (r : Point d) {a : ℝ × ℝ → ℝ} {K : ℝ≥0}
    (ha : LipschitzWith K a)
    (hr : ∀ i : Fin d, |r i| ≤ ε * ComplexNeumann.decayWeight i.val)
    {s t : ℝ} (hs : s ≤ (d : ℝ) / 4) (ht : t ≤ (d : ℝ) / 4) :
    |radialAngularMean ε r a s - radialAngularMean ε r a t| ≤
      (42 * K * ε / d) * |s - t| := by
  have h := ComplexNeumann.norm_translation_le ε r hr
  exact (radialAngularMean_sub_le hd ε r ha hs ht).trans
    (mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [h] :
        40 * (ε : ℝ) + ‖r‖ ≤ 42 * ε) K.coe_nonneg)
      (Nat.cast_nonneg d : (0 : ℝ) ≤ d)).trans_eq (by ring)) (abs_nonneg _))

end HighDimensionalNeumannPolya
