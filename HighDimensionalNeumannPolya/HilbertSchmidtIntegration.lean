module

public import HighDimensionalNeumannPolya.HilbertSchmidtNorm
public import HighDimensionalNeumannPolya.OperatorWave
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
Finite orthonormal families give Hilbert--Schmidt bounds for genuine
bounded-operator integrals. The estimate has no factor depending on
the number of vectors in the family.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace HighDimensionalNeumannPolya

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace H] [CompleteSpace K]

omit [CompleteSpace H] in
theorem hilbertSchmidtSq_unitIntervalIntegral_le {f : ℝ → H →L[ℂ] K}
    (hf : Continuous f) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ r : ℝ, hilbertSchmidtSq (f r) ≤ ENNReal.ofReal (C ^ 2)) :
    hilbertSchmidtSq (∫ r in (0 : ℝ)..1, f r) ≤ ENNReal.ofReal (C ^ 2) := by
  apply hilbertSchmidtSq_le_of_finite_sums
  intro n e he
  let v : ℝ → PiLp 2 (fun _ : Fin n => K) :=
    fun r => WithLp.toLp 2 (fun i => f r (e i))
  have hv : Continuous v :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n => K)).comp
      (continuous_pi (fun i => hf.clm_apply continuous_const))
  have hn (r : ℝ) : ‖v r‖ ≤ C := by
    apply (sq_le_sq₀ (norm_nonneg _) hC).mp
    rw [PiLp.norm_sq_eq_of_L2]
    have hl := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((finite_sum_le_hilbertSchmidtSq (f r) e he).trans (hbound r))
    simpa only [v, WithLp.toLp_ofLp, ENNReal.toReal_ofReal
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
      ENNReal.toReal_ofReal (sq_nonneg _)] using hl
  have hi : ‖∫ r in (0 : ℝ)..1, v r‖ ≤ C := by
    simpa only [sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := 1) (fun r _ => hn r)
  have hpi (i : Fin n) :
      (∫ r in (0 : ℝ)..1, v r) i = ∫ r in (0 : ℝ)..1, f r (e i) := by
    simpa only [PiLp.proj_apply, v, WithLp.toLp_ofLp] using
      ((PiLp.proj 2 (fun _ : Fin n => K) i :
        PiLp 2 (fun _ : Fin n => K) →L[ℂ] K).intervalIntegral_comp_comm
          (hv.intervalIntegrable 0 1)).symm
  have heq : (∫ r in (0 : ℝ)..1, v r) =
      WithLp.toLp 2 (fun i : Fin n => (∫ r in (0 : ℝ)..1, f r) (e i)) := by
    ext i
    rw [hpi]
    exact (ContinuousLinearMap.intervalIntegral_apply (hf.intervalIntegrable 0 1) (e i)).symm
  rw [heq] at hi
  have hs := pow_le_pow_left₀ (norm_nonneg _) hi 2
  simpa only [PiLp.norm_sq_eq_of_L2, WithLp.toLp_ofLp] using hs

end HighDimensionalNeumannPolya
