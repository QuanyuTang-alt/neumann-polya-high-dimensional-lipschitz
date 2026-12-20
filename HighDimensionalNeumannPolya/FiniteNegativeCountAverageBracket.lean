module

public import HighDimensionalNeumannPolya.FiniteCommonSignCountMeasurability

/-!
Nonnegative density integration converts the genuine pointwise modulus
bracket into an absolute count perturbation average. Integrability is
explicit here and discharged by the signed analytic matrix theorem.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]

theorem finiteMatrixNegativeCount_density_perturbation_bracket
    {A : ℝ → H →L[ℂ] H} {Y : H →L[ℂ] H} {ρ : ℝ → ℝ} {K : Set ℝ}
    (hK : MeasurableSet K) (hA : ∀ s ∈ K, IsSelfAdjoint (A s))
    (hY : IsSelfAdjoint Y) (hρ : ∀ s ∈ K, 0 ≤ ρ s)
    (hleft : IntegrableOn (fun s => ρ s *
      (finiteMatrixNegativeCount (A s - Y) : ℝ)) K)
    (hbase : IntegrableOn (fun s => ρ s *
      (finiteMatrixNegativeCount (A s) : ℝ)) K)
    (hminus : IntegrableOn (fun s => ρ s *
      (finiteMatrixNegativeCount (A s - operatorModulus Y) : ℝ)) K)
    (hplus : IntegrableOn (fun s => ρ s *
      (finiteMatrixNegativeCount (A s + operatorModulus Y) : ℝ)) K) :
    (∫ s in K, ρ s *
      |(finiteMatrixNegativeCount (A s - Y) : ℝ) - finiteMatrixNegativeCount (A s)|) ≤
      |(∫ s in K, ρ s *
          (finiteMatrixNegativeCount (A s - operatorModulus Y) : ℝ)) -
        ∫ s in K, ρ s *
          (finiteMatrixNegativeCount (A s + operatorModulus Y) : ℝ)| := by
  have habs : IntegrableOn (fun s => ρ s *
      |(finiteMatrixNegativeCount (A s - Y) : ℝ) - finiteMatrixNegativeCount (A s)|) K := by
    apply (hleft.sub hbase).abs.congr
    filter_upwards [self_mem_ae_restrict hK] with s hs
    change |ρ s * (finiteMatrixNegativeCount (A s - Y) : ℝ) -
      ρ s * (finiteMatrixNegativeCount (A s) : ℝ)| = _
    rw [← mul_sub, abs_mul, abs_of_nonneg (hρ s hs)]
  have hgap : IntegrableOn (fun s => ρ s *
      ((finiteMatrixNegativeCount (A s - operatorModulus Y) : ℝ) -
        finiteMatrixNegativeCount (A s + operatorModulus Y))) K := by
    apply (hminus.sub hplus).congr
    filter_upwards with s
    change ρ s * (finiteMatrixNegativeCount (A s - operatorModulus Y) : ℝ) -
      ρ s * (finiteMatrixNegativeCount (A s + operatorModulus Y) : ℝ) = _
    ring
  calc
    _ ≤ ∫ s in K, ρ s *
        ((finiteMatrixNegativeCount (A s - operatorModulus Y) : ℝ) -
          finiteMatrixNegativeCount (A s + operatorModulus Y)) := by
      apply integral_mono_ae habs hgap
      filter_upwards [self_mem_ae_restrict hK] with s hs
      exact mul_le_mul_of_nonneg_left
        (finiteMatrixNegativeCount_perturbation_bracket (hA s hs) hY) (hρ s hs)
    _ = (∫ s in K, ρ s *
          (finiteMatrixNegativeCount (A s - operatorModulus Y) : ℝ)) -
        ∫ s in K, ρ s *
          (finiteMatrixNegativeCount (A s + operatorModulus Y) : ℝ) := by
      simp only [mul_sub]
      exact integral_sub hminus hplus
    _ ≤ _ := le_abs_self _

end HighDimensionalNeumannPolya
