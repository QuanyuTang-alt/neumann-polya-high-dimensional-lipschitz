module

public import HighDimensionalNeumannPolya.ShiftedMomentWeight

/-!
A single integrable majorant works in every dimension, uniformly in
the translation parameters of the trial. It is chosen before the width
of the spectral smoothing.
-/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def gaussianMomentWeight {d : ℕ} (y : Point d) := Real.exp (4 * physicalRegularization 1 y)

theorem gaussianMomentWeight_nonneg {d : ℕ} (y : Point d) : 0 ≤ gaussianMomentWeight y :=
  (Real.exp_pos _).le

theorem integrable_gaussianMomentWeight (d : ℕ) :
    Integrable gaussianMomentWeight (relativeGaussian d) := by
  have he (y : Point d) : gaussianMomentWeight y = Real.exp (physicalRegularization 4 y) := by
    rw [physicalRegularization_one_mul, NNReal.coe_ofNat]; rfl
  rw [funext he]
  exact integrable_relativeGaussian_exp_regularization 4

theorem integral_gaussianMomentWeight_le (d : ℕ) :
    (∫ y, gaussianMomentWeight y ∂relativeGaussian d) ≤ gaussianRegularizationExponentialConstant 4 := by
  have he (y : Point d) : gaussianMomentWeight y = Real.exp (physicalRegularization 4 y) := by
    rw [physicalRegularization_one_mul, NNReal.coe_ofNat]; rfl
  rw [funext he]
  exact integral_relativeGaussian_exp_regularization_le 4

namespace NormalizedDomain

theorem gaussian_moment_accuracy {q T η : ℝ} (hq : 0 < q) (hT : q ≤ T) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (ε : ℝ≥0), (ε : ℝ) ≤ δ →
      ∀ l : ℝ, l ∈ Icc (1/2 : ℝ) 2 → |l - 1| ≤ δ →
      ∀ X : NormalizedDomain, 4 ≤ X.d → ∀ (a : ℝ) (ha : 0 < a),
      ∀ r : Point X.d, (∀ i : Fin X.d, |r i| ≤ ε * decayWeight i.val) → ∀ y : Point X.d,
        |Real.exp (physicalRegularization ε y) *
          X.regularized ha (shiftedMoment q T l (gaussianShift ε r y)) -
          X.regularized ha (cappedMoment q T)| ≤ η * gaussianMomentWeight y * X.B := by
  obtain ⟨K, hK, hb⟩ := regularized_shift_growth hq hT
  obtain ⟨δ, hδ, hc⟩ := regularized_shift_continuity hq hT (half_pos hη)
  let L := 104*K/δ + K
  have hL : 0 ≤ L := by unfold L; positivity
  have hL' : 0 < L+1 := by positivity
  refine ⟨min δ (min 1 (η/2/(L+1))), lt_min hδ (lt_min zero_lt_one (by positivity)), ?_⟩
  intro ε he l hl hle X hd a ha r hr y
  have he1 := he.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsmall : L * ε ≤ η/2 := by
    refine (mul_le_mul (show L ≤ L+1 from le_add_of_nonneg_right zero_le_one)
      (he.trans ((min_le_right _ _).trans (min_le_right _ _))) ε.coe_nonneg hL'.le).trans_eq ?_
    exact mul_div_cancel₀ _ hL'.ne'
  obtain ⟨hG, hg, hgG, hge, hh, hhe⟩ := gaussianShift_bounds he1 r hr y
  have hv := hb 1 0 (by norm_num) le_rfl X hd a ha
  rw [shiftedMoment_at_one hq hT, add_zero, one_pow, mul_one] at hv
  have hw := weighted_shift_error hG hg hgG hge hh hhe ε.coe_nonneg he1 hK X.B_pos.le
    hδ (half_pos hη) (hb l _ hl hh X hd a ha) hv
    (fun hs => hc _ _ hl hh (hle.trans (min_le_left _ _)) hs X hd a ha)
  exact hw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show η/2 + L*ε ≤ η by linarith only [hsmall]) (gaussianMomentWeight_nonneg y)) X.B_pos.le)

end NormalizedDomain
end HighDimensionalNeumannPolya
