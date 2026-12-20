module

public import HighDimensionalNeumannPolya.SourceMiddlePathBudgets
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
Highest-layer or angular selection preserves exponential decay.
Polynomial factors are absorbed uniformly, and complete finite
layer cubes have a bound independent of their cutoff.
-/

@[expose] public noncomputable section

open scoped NNReal

namespace HighDimensionalNeumannPolya

def sourceLayerWordRate (ε : ℝ≥0) : ℝ := fullWeightExponent ε / 8

theorem sourceLayerWordRate_pos (ε : ℝ≥0) : 0 < sourceLayerWordRate ε :=
  div_pos (fullWeightExponent_pos ε) (by norm_num)

theorem sqrt_exp_eq (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x / 2) := by
  have he : Real.exp x = Real.exp (x / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  rw [he, Real.sqrt_sq (Real.exp_pos _).le]

theorem selectedLayer_exponent_le (ε : ℝ≥0) (n M j q : ℕ)
    (hselect : (n = M ∧ j ≤ M) ∨ (M ≤ j ∧ j ≤ q)) :
    (-(fullWeightExponent ε) * ((n : ℝ) - 1) - (q : ℝ) / 32) / 2 ≤
      fullWeightExponent ε / 2 -
        (fullWeightExponent ε / 4) * ((M : ℝ) + (j : ℝ)) := by
  have he := (fullWeightExponent_pos ε).le
  have he' := fullWeightExponent_le ε
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hM : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  have hq : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
  rcases hselect with ⟨hnM, hjM⟩ | ⟨hMj, hjq⟩
  · have hnM' : (n : ℝ) = M := by exact_mod_cast hnM
    have hjM' : (j : ℝ) ≤ M := by exact_mod_cast hjM
    rw [hnM']
    nlinarith only [he, hq, mul_nonneg he (sub_nonneg.mpr hjM')]
  · have hMj' : (M : ℝ) ≤ j := by exact_mod_cast hMj
    have hjq' : (j : ℝ) ≤ q := by exact_mod_cast hjq
    have hsmall : 0 ≤ 1 / 64 - fullWeightExponent ε / 2 := by linarith only [he']
    nlinarith only [mul_nonneg he hn, mul_nonneg he (sub_nonneg.mpr hMj'),
      mul_nonneg hsmall hj, hjq']

theorem selectedLayer_sqrt_gain_le (ε K : ℝ≥0) (n M j q : ℕ)
    (hselect : (n = M ∧ j ≤ M) ∨ (M ≤ j ∧ j ≤ q)) :
    Real.sqrt ((K : ℝ) *
      Real.exp (-(fullWeightExponent ε) * ((n : ℝ) - 1) - (q : ℝ) / 32)) ≤
      Real.sqrt (K : ℝ) * Real.exp (fullWeightExponent ε / 2) *
        Real.exp (-(fullWeightExponent ε / 4) * ((M : ℝ) + (j : ℝ))) := by
  rw [Real.sqrt_mul K.coe_nonneg, sqrt_exp_eq]
  apply (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (selectedLayer_exponent_le ε n M j q hselect))
    (Real.sqrt_nonneg _)).trans_eq
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem selectedLayer_polynomial_gain (ε K : ℝ≥0) {f : ℝ → ℝ}
    (hf : CutoffPolynomialBound f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n M j q : ℕ,
      ((n = M ∧ j ≤ M) ∨ (M ≤ j ∧ j ≤ q)) →
        Real.sqrt ((K : ℝ) *
          Real.exp (-(fullWeightExponent ε) * ((n : ℝ) - 1) - (q : ℝ) / 32)) *
            |f (M : ℝ)| ≤ C * Real.exp (-sourceLayerWordRate ε * ((M : ℝ) + (j : ℝ))) := by
  obtain ⟨C, hC, h⟩ := hf.exponential_absorption
    (div_pos (fullWeightExponent_pos ε) (by norm_num : (0 : ℝ) < 4))
  refine ⟨Real.sqrt (K : ℝ) * Real.exp (fullWeightExponent ε / 2) * C,
    by positivity, ?_⟩
  intro n M j q hs
  apply (mul_le_mul_of_nonneg_right (selectedLayer_sqrt_gain_le ε K n M j q hs)
    (abs_nonneg _)).trans
  have he : Real.exp (-(fullWeightExponent ε / 4) * ((M : ℝ) + (j : ℝ))) =
      Real.exp (-(fullWeightExponent ε / 4) * (M : ℝ)) *
        Real.exp (-(fullWeightExponent ε / 4) * (j : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  calc
    Real.sqrt (K : ℝ) * Real.exp (fullWeightExponent ε / 2) *
        (Real.exp (-(fullWeightExponent ε / 4) * (M : ℝ)) *
          Real.exp (-(fullWeightExponent ε / 4) * (j : ℝ))) * |f (M : ℝ)| =
        (Real.sqrt (K : ℝ) * Real.exp (fullWeightExponent ε / 2) *
          Real.exp (-(fullWeightExponent ε / 4) * (j : ℝ))) *
            (|f (M : ℝ)| * Real.exp (-(fullWeightExponent ε / 4) * (M : ℝ))) := by ring
    _ ≤ (Real.sqrt (K : ℝ) * Real.exp (fullWeightExponent ε / 2) *
          Real.exp (-(fullWeightExponent ε / 4) * (j : ℝ))) *
            (C * Real.exp (-(fullWeightExponent ε / 4) * (M : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left (h _ (Nat.cast_nonneg M)) (by positivity)
    _ = (Real.sqrt (K : ℝ) * Real.exp (fullWeightExponent ε / 2) * C) *
          Real.exp (-sourceLayerWordRate ε * (M : ℝ) -
            (fullWeightExponent ε / 4) * (j : ℝ)) := by
      have he₁ : -(fullWeightExponent ε / 4) * (M : ℝ) / 2 =
          -sourceLayerWordRate ε * (M : ℝ) := by
        unfold sourceLayerWordRate
        ring
      rw [he₁]
      have he₂ : -sourceLayerWordRate ε * (M : ℝ) -
          (fullWeightExponent ε / 4) * (j : ℝ) =
          -sourceLayerWordRate ε * (M : ℝ) +
            (-(fullWeightExponent ε / 4) * (j : ℝ)) := by ring
      rw [he₂, Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      unfold sourceLayerWordRate
      nlinarith only [mul_nonneg (fullWeightExponent_pos ε).le (Nat.cast_nonneg j)]))
        (by positivity)

def layerTupleMaximum {k K : ℕ} (ns : Fin k → Fin (K + 1)) : ℕ :=
  Finset.univ.sup (fun i => (ns i).val)

theorem layerTupleMaximum_le {k K : ℕ} (ns : Fin k → Fin (K + 1)) :
    layerTupleMaximum ns ≤ K := by
  apply Finset.sup_le
  intro i _
  have h := (ns i).isLt
  omega

theorem layerTuple_sum_le {k K : ℕ} (ns : Fin k → Fin (K + 1)) :
    (∑ i : Fin k, ((ns i).val : ℝ)) ≤
      ((k : ℝ) + 1) * (layerTupleMaximum ns : ℝ) := by
  have hsum : (∑ i : Fin k, ((ns i).val : ℝ)) ≤
      (k : ℝ) * (layerTupleMaximum ns : ℝ) := by
    calc
      _ ≤ ∑ _i : Fin k, (layerTupleMaximum ns : ℝ) := Finset.sum_le_sum (by
        intro i hi
        exact_mod_cast (Finset.le_sup (f := fun i : Fin k => (ns i).val) hi :
          (ns i).val ≤ Finset.univ.sup (fun i => (ns i).val)))
      _ = _ := by simp
  apply hsum.trans
  have hM : 0 ≤ (layerTupleMaximum ns : ℝ) := Nat.cast_nonneg _
  nlinarith only [hM]

theorem finite_exp_sum_le {a : ℝ} (ha : 0 < a) (K : ℕ) :
    (∑ n : Fin (K + 1), Real.exp (-a * (n.val : ℝ))) ≤
      (1 - Real.exp (-a))⁻¹ := by
  have hq : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs : Summable (fun n : ℕ => Real.exp (-a) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le hq
  have h := hs.sum_le_tsum (Finset.range (K + 1)) (by intro n _; positivity)
  rw [tsum_geometric_of_lt_one (Real.exp_pos _).le hq] at h
  calc
    _ = ∑ n ∈ Finset.range (K + 1), Real.exp (-a * (n : ℝ)) :=
      Fin.sum_univ_eq_sum_range (fun n : ℕ => Real.exp (-a * (n : ℝ))) (K + 1)
    _ ≤ _ := by simpa only [← Real.exp_nat_mul, mul_comm] using h

theorem finite_layer_cube_exp_sum_le {c : ℝ} (hc : 0 < c) (k K j : ℕ) :
    (∑ ns : Fin k → Fin (K + 1),
      Real.exp (-c * ((layerTupleMaximum ns : ℝ) + (j : ℝ)))) ≤
        (1 - Real.exp (-(c / ((k : ℝ) + 1))))⁻¹ ^ k * Real.exp (-c * (j : ℝ)) := by
  have hk : 0 < (k : ℝ) + 1 := by positivity
  have ha : 0 < c / ((k : ℝ) + 1) := div_pos hc hk
  have hpoint : ∀ ns : Fin k → Fin (K + 1),
      Real.exp (-c * (layerTupleMaximum ns : ℝ)) ≤
        ∏ i : Fin k, Real.exp (-(c / ((k : ℝ) + 1)) * ((ns i).val : ℝ)) := by
    intro ns
    rw [← Real.exp_sum, ← Finset.mul_sum]
    apply Real.exp_le_exp.mpr
    have hsum : (∑ i : Fin k, ((ns i).val : ℝ)) / ((k : ℝ) + 1) ≤
        (layerTupleMaximum ns : ℝ) :=
      (div_le_iff₀ hk).mpr (by simpa only [mul_comm] using layerTuple_sum_le ns)
    have hm := mul_le_mul_of_nonneg_left hsum hc.le
    have he : -(c / ((k : ℝ) + 1)) * (∑ i : Fin k, ((ns i).val : ℝ)) =
        -(c * ((∑ i : Fin k, ((ns i).val : ℝ)) / ((k : ℝ) + 1))) := by ring
    rw [he]
    linarith only [hm]
  have hs : (∑ ns : Fin k → Fin (K + 1),
      Real.exp (-c * (layerTupleMaximum ns : ℝ))) ≤
        (1 - Real.exp (-(c / ((k : ℝ) + 1))))⁻¹ ^ k := by
    apply (Finset.sum_le_sum (fun ns _ => hpoint ns)).trans
    rw [← Fintype.prod_sum
      (fun (_i : Fin k) (n : Fin (K + 1)) =>
        Real.exp (-(c / ((k : ℝ) + 1)) * (n.val : ℝ)))]
    have hbound := finite_exp_sum_le ha K
    calc
      (∏ _i : Fin k, ∑ n : Fin (K + 1),
        Real.exp (-(c / ((k : ℝ) + 1)) * (n.val : ℝ))) ≤
          ∏ _i : Fin k, (1 - Real.exp (-(c / ((k : ℝ) + 1))))⁻¹ :=
        Finset.prod_le_prod₀ (by intro i _; positivity) (by intro i _; exact hbound)
      _ = _ := by simp
  simp_rw [mul_add, Real.exp_add]
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le

end HighDimensionalNeumannPolya
