module

public import HighDimensionalNeumannPolya.RetainedScalarProductApproximation
public import Mathlib.Analysis.Calculus.FDeriv.Const

/-!
The original compact scalar envelope multiplies both the coefficient
and its approximation. The full error is globally C1-small, including
outside the retained set, without requiring a polynomial to vanish on
a half-line.
-/

@[expose] public noncomputable section

open Set
open scoped Polynomial ContDiff

namespace HighDimensionalNeumannPolya

def envelopedRetainedScalarProduct (H : (Fin 5 → ℝ) → ℝ) (f g : ℝ → ℝ)
    (v : Fin 5 → ℝ) : ℝ := H v * retainedScalarProduct f g v

theorem envelopedRetainedScalarProduct_sub (H : (Fin 5 → ℝ) → ℝ)
    (f g q r : ℝ → ℝ) :
    (fun v => envelopedRetainedScalarProduct H q r v -
        envelopedRetainedScalarProduct H f g v) =
      fun v => H v * (retainedScalarProduct q r v - retainedScalarProduct f g v) := by
  funext v
  exact (mul_sub _ _ _).symm

theorem exists_envelopedRetainedScalarProduct_C1_approximation
    {H : (Fin 5 → ℝ) → ℝ} (hH : ContDiff ℝ ∞ H) (hcomp : HasCompactSupport H)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q r : ℝ[X], ∀ v : Fin 5 → ℝ,
      |envelopedRetainedScalarProduct H q.eval r.eval v -
          envelopedRetainedScalarProduct H f g v| ≤ ε ∧
        ‖fderiv ℝ (fun w => envelopedRetainedScalarProduct H q.eval r.eval w -
            envelopedRetainedScalarProduct H f g w) v‖ ≤ ε := by
  obtain ⟨K0, hK0⟩ := hH.continuous.bounded_above_of_compact_support hcomp
  obtain ⟨K1, hK1⟩ := (hH.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (hcomp.fderiv (𝕜 := ℝ))
  let K := 1 + |K0| + |K1|
  have hK : 0 < K := by dsimp only [K]; positivity
  have h0K : K0 ≤ K := by
    have h := le_abs_self K0
    dsimp only [K]
    linarith only [h, abs_nonneg K1]
  have h1K : K1 ≤ K := by
    have h := le_abs_self K1
    dsimp only [K]
    linarith only [h, abs_nonneg K0]
  obtain ⟨M0, hM0⟩ := hcomp.exists_bound_of_continuousOn
    retainedXLinear.continuous.continuousOn
  obtain ⟨M1, hM1⟩ := hcomp.exists_bound_of_continuousOn
    retainedDenominatorLinear.continuous.continuousOn
  let M := 1 + |M0| + |M1|
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have h0M : M0 ≤ M := by
    have h := le_abs_self M0
    dsimp only [M]
    linarith only [h, abs_nonneg M1]
  have h1M : M1 ≤ M := by
    have h := le_abs_self M1
    dsimp only [M]
    linarith only [h, abs_nonneg M0]
  let η := ε / (2 * K)
  have hη : 0 < η := div_pos hε (by positivity)
  have hηK : 2 * (η * K) = ε := by
    dsimp only [η]
    field_simp
  obtain ⟨q, r, hqr⟩ := exists_retainedScalarProduct_C1_approximation
    (by linarith only [hM] : -M ≤ M) (by linarith only [hM] : -M ≤ M)
    (fun x _ => hf.differentiable (by norm_num) x)
    (fun x _ => hg.differentiable (by norm_num) x)
    (contDiff_infty_iff_deriv.mp hf).2.continuous.continuousOn
    (contDiff_infty_iff_deriv.mp hg).2.continuous.continuousOn hη
  refine ⟨q, r, ?_⟩
  intro v
  let F := fun w => retainedScalarProduct q.eval r.eval w - retainedScalarProduct f g w
  have hF := (retainedScalarProduct_hasFDerivAt v q.differentiableAt r.differentiableAt).sub
    (retainedScalarProduct_hasFDerivAt v
      (hf.differentiable (by norm_num) _) (hg.differentiable (by norm_num) _))
  change HasFDerivAt F _ v at hF
  have hd := (hH.differentiable (by norm_num) v).hasFDerivAt.mul hF
  change HasFDerivAt (fun w => H w * F w) _ v at hd
  rw [envelopedRetainedScalarProduct_sub]
  have hval_eq : H v * F v =
      envelopedRetainedScalarProduct H q.eval r.eval v -
        envelopedRetainedScalarProduct H f g v := by
    exact mul_sub _ _ _
  rw [← hval_eq]
  by_cases hv : v ∈ tsupport H
  · have hvX : retainedXLinear v ∈ Icc (-M) M := by
      exact abs_le.mp (by simpa only [Real.norm_eq_abs] using (hM0 v hv).trans h0M)
    have hvD : retainedDenominatorLinear v ∈ Icc (-M) M := by
      exact abs_le.mp (by simpa only [Real.norm_eq_abs] using (hM1 v hv).trans h1M)
    obtain ⟨hvF, hvD'⟩ := hqr v hvX hvD
    have hval : |H v * F v| ≤ K * η := by
      rw [abs_mul]
      exact mul_le_mul (by simpa only [Real.norm_eq_abs] using (hK0 v).trans h0K)
        hvF (abs_nonneg _) hK.le
    have hεval : K * η ≤ ε := by
      nlinarith only [hηK, mul_nonneg hη.le hK.le]
    refine ⟨hval.trans hεval, ?_⟩
    rw [hd.fderiv, ← hF.fderiv]
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := mul_le_mul
      (show |H v| ≤ K from by simpa only [Real.norm_eq_abs] using (hK0 v).trans h0K)
      hvD' (norm_nonneg _) hK.le
    have h2 := mul_le_mul hvF ((hK1 v).trans h1K) (norm_nonneg _) hη.le
    nlinarith only [h1, h2, hηK]
  · have hz : H v = 0 := image_eq_zero_of_notMem_tsupport hv
    have hdz : fderiv ℝ H v = 0 := fderiv_of_notMem_tsupport ℝ hv
    refine ⟨by rw [hz, zero_mul, abs_zero]; exact hε.le, ?_⟩
    rw [hd.fderiv, hz, hdz, zero_smul, smul_zero, add_zero, norm_zero]
    exact hε.le

end HighDimensionalNeumannPolya
