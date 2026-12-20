module

public import HighDimensionalNeumannPolya.HilbertSchmidtIntegration
public import HighDimensionalNeumannPolya.LinearTraceFactors

/-! Triangle inequalities used in finite relative operator words. -/

@[expose] public noncomputable section

open TopologicalSpace
open scoped ENNReal

namespace HighDimensionalNeumannPolya

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace H] [CompleteSpace K]

omit [CompleteSpace H] [CompleteSpace K] in
theorem hilbertSchmidtNorm_add_le {A B : H →L[ℂ] K}
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B) :
    hilbertSchmidtNorm (A + B) ≤ hilbertSchmidtNorm A + hilbertSchmidtNorm B := by
  have hs : hilbertSchmidtSq (A + B) ≤
      ENNReal.ofReal ((hilbertSchmidtNorm A + hilbertSchmidtNorm B) ^ 2) := by
    apply hilbertSchmidtSq_le_of_finite_sums
    intro n e he
    let v (T : H →L[ℂ] K) : PiLp 2 (fun _ : Fin n => K) :=
      WithLp.toLp 2 (fun i => T (e i))
    have hv (T : H →L[ℂ] K) (hT : IsHilbertSchmidt T) :
        ‖v T‖ ≤ hilbertSchmidtNorm T := by
      apply (sq_le_sq₀ (norm_nonneg _) (hilbertSchmidtNorm_nonneg T)).mp
      rw [hilbertSchmidtNorm_sq, PiLp.norm_sq_eq_of_L2]
      have h := ENNReal.toReal_mono hT.ne (finite_sum_le_hilbertSchmidtSq T e he)
      simpa only [v, WithLp.toLp_ofLp, ENNReal.toReal_ofReal
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] using h
    have heq : v (A + B) = v A + v B := by
      ext i
      simp only [v, add_apply, PiLp.add_apply]
    have hn := (norm_add_le (v A) (v B)).trans (add_le_add (hv A hA) (hv B hB))
    rw [← heq] at hn
    have h := pow_le_pow_left₀ (norm_nonneg _) hn 2
    simpa only [v, PiLp.norm_sq_eq_of_L2, WithLp.toLp_ofLp] using h
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hs
  rw [ENNReal.toReal_ofReal (sq_nonneg _)] at h
  apply (sq_le_sq₀ (hilbertSchmidtNorm_nonneg _)
    (add_nonneg (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _))).mp
  rwa [hilbertSchmidtNorm_sq]

omit [CompleteSpace H] [CompleteSpace K] in
theorem hilbertSchmidtNorm_neg (A : H →L[ℂ] K) :
    hilbertSchmidtNorm (-A) = hilbertSchmidtNorm A := by
  rw [hilbertSchmidtNorm, hilbertSchmidtNorm, hilbertSchmidtSq_neg]

omit [CompleteSpace H] [CompleteSpace K] in
theorem hilbertSchmidtNorm_sub_le {A B : H →L[ℂ] K}
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B) :
    hilbertSchmidtNorm (A - B) ≤ hilbertSchmidtNorm A + hilbertSchmidtNorm B := by
  simpa only [sub_eq_add_neg, hilbertSchmidtNorm_neg] using
    hilbertSchmidtNorm_add_le hA hB.neg

omit [CompleteSpace H] in
theorem traceNorm_neg {A : H →L[ℂ] K} (hA : IsTraceClass A) :
    traceNorm (-A) = traceNorm A := by
  let T : TraceOperator H K := ⟨A, hA⟩
  exact norm_neg T

omit [CompleteSpace H] in
theorem traceNorm_sub_le {A B : H →L[ℂ] K}
    (hA : IsTraceClass A) (hB : IsTraceClass B) :
    traceNorm (A - B) ≤ traceNorm A + traceNorm B := by
  simpa only [sub_eq_add_neg, traceNorm_neg hB] using traceNorm_add_le hA hB.neg

end HighDimensionalNeumannPolya
