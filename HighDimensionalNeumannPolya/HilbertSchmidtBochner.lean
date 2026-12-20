module

public import HighDimensionalNeumannPolya.HilbertSchmidtIntegration
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
Hilbert--Schmidt control of a genuine bounded-operator Bochner integral
over an arbitrary measure space. Finite orthonormal families are
integrated in their Euclidean product norm, without a rank factor.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace HighDimensionalNeumannPolya

variable {H K X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [MeasurableSpace X] {μ : Measure X}

theorem hilbertSchmidtSq_integral_le {f : X → H →L[ℂ] K} (hf : Integrable f μ)
    {g : X → ℝ} (hg : Integrable g μ) (hgn : ∀ x, 0 ≤ g x)
    (hbound : ∀ x, hilbertSchmidtSq (f x) ≤ ENNReal.ofReal (g x ^ 2)) :
    hilbertSchmidtSq (∫ x, f x ∂μ) ≤ ENNReal.ofReal ((∫ x, g x ∂μ) ^ 2) := by
  apply hilbertSchmidtSq_le_of_finite_sums
  intro n e he
  let V : (H →L[ℂ] K) →L[ℂ] PiLp 2 (fun _ : Fin n => K) :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => K)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i => ContinuousLinearMap.apply ℂ K (e i))
  let v : X → PiLp 2 (fun _ : Fin n => K) := fun x => V (f x)
  have hv : Integrable v μ := V.integrable_comp hf
  have hn (x : X) : ‖v x‖ ≤ g x := by
    apply (sq_le_sq₀ (norm_nonneg _) (hgn x)).mp
    rw [PiLp.norm_sq_eq_of_L2]
    have hl := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((finite_sum_le_hilbertSchmidtSq (f x) e he).trans (hbound x))
    simpa only [v, V, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      PiLp.continuousLinearEquiv_symm_apply, WithLp.toLp_ofLp,
      ContinuousLinearMap.pi_apply, ContinuousLinearMap.apply_apply,
      ENNReal.toReal_ofReal (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
      ENNReal.toReal_ofReal (sq_nonneg _)] using hl
  have hi : ‖∫ x, v x ∂μ‖ ≤ ∫ x, g x ∂μ :=
    (norm_integral_le_integral_norm v).trans
      (integral_mono hv.norm hg (fun x => hn x))
  have heq : (∫ x, v x ∂μ) =
      WithLp.toLp 2 (fun i : Fin n => (∫ x, f x ∂μ) (e i)) := by
    rw [show (∫ x, v x ∂μ) = V (∫ x, f x ∂μ) from V.integral_comp_comm hf]
    rfl
  rw [heq] at hi
  have hs := pow_le_pow_left₀ (norm_nonneg _) hi 2
  simpa only [PiLp.norm_sq_eq_of_L2, WithLp.toLp_ofLp] using hs

theorem hilbertSchmidt_integral_control {f : X → H →L[ℂ] K} (hf : Integrable f μ)
    {g : X → ℝ} (hg : Integrable g μ) (hgn : ∀ x, 0 ≤ g x)
    (hbound : ∀ x, hilbertSchmidtSq (f x) ≤ ENNReal.ofReal (g x ^ 2)) :
    IsHilbertSchmidt (∫ x, f x ∂μ) ∧
      hilbertSchmidtNorm (∫ x, f x ∂μ) ≤ ∫ x, g x ∂μ := by
  have h := hilbertSchmidtSq_integral_le hf hg hgn hbound
  refine ⟨h.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  have hn : 0 ≤ ∫ x, g x ∂μ := integral_nonneg hgn
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (sq_nonneg _)] at ht
  exact (Real.sqrt_le_sqrt ht).trans_eq (Real.sqrt_sq hn)

end HighDimensionalNeumannPolya
