module

public import HighDimensionalNeumannPolya.NuclearCountable
public import HighDimensionalNeumannPolya.CountableHilbertBasis

/-!
Products of two Hilbert--Schmidt operators have genuine nuclear
expansions. The cost is bounded by the product of the Hilbert--Schmidt
norms, and the trace agrees with the earlier factorization-independent
Hilbert--Schmidt product trace.
-/

@[expose] public noncomputable section

open scoped ENNReal InnerProductSpace BigOperators
open TopologicalSpace

namespace HighDimensionalNeumannPolya

variable {H K ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace H] [CompleteSpace K]

theorem finite_sum_norm_product_le_sqrt {α β : Type*} [NormedAddCommGroup α]
    [NormedAddCommGroup β] {u : ι → α} {v : ι → β}
    (hu : Summable (fun i => ‖u i‖ ^ 2)) (hv : Summable (fun i => ‖v i‖ ^ 2))
    (s : Finset ι) :
    (∑ i ∈ s, ‖u i‖ * ‖v i‖) ≤
      Real.sqrt (∑' i, ‖u i‖ ^ 2) * Real.sqrt (∑' i, ‖v i‖ ^ 2) := by
  calc
    _ ≤ Real.sqrt (∑ i ∈ s, ‖u i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖v i‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt s _ _
    _ ≤ _ := by
      gcongr
      · exact hu.sum_le_tsum s (fun _ _ => sq_nonneg _)
      · exact hv.sum_le_tsum s (fun _ _ => sq_nonneg _)

theorem summable_norm_product_of_sq {α β : Type*} [NormedAddCommGroup α]
    [NormedAddCommGroup β] {u : ι → α} {v : ι → β}
    (hu : Summable (fun i => ‖u i‖ ^ 2)) (hv : Summable (fun i => ‖v i‖ ^ 2)) :
    Summable (fun i => ‖u i‖ * ‖v i‖) :=
  summable_of_sum_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (finite_sum_norm_product_le_sqrt hu hv)

def hilbertSchmidtNuclearSeries {A B : H →L[ℂ] K}
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B) (b : HilbertBasis ι ℂ K) :
    NuclearSeries ι H H where
  target i := A.adjoint (b i)
  source i := B.adjoint (b i)
  summable_cost :=
    summable_norm_product_of_sq (hA.adjoint.summable_norm_sq b) (hB.adjoint.summable_norm_sq b)

theorem hilbertSchmidtNuclearSeries_cost_le {A B : H →L[ℂ] K}
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B) (b : HilbertBasis ι ℂ K) :
    (hilbertSchmidtNuclearSeries hA hB b).cost ≤
      Real.sqrt (hilbertSchmidtSq A).toReal * Real.sqrt (hilbertSchmidtSq B).toReal := by
  have h := Real.tsum_le_of_sum_le
    (fun i => mul_nonneg (norm_nonneg (A.adjoint (b i))) (norm_nonneg (B.adjoint (b i))))
    (finite_sum_norm_product_le_sqrt
      (hA.adjoint.summable_norm_sq b) (hB.adjoint.summable_norm_sq b))
  simpa only [NuclearSeries.cost, hilbertSchmidtNuclearSeries, (hA.adjoint.hasSum_norm_sq b).tsum_eq,
    (hB.adjoint.hasSum_norm_sq b).tsum_eq, hilbertSchmidtSq_adjoint] using h

theorem hilbertSchmidtNuclearSeries_operator {A B : H →L[ℂ] K}
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B) (b : HilbertBasis ι ℂ K) :
    (hilbertSchmidtNuclearSeries hA hB b).operator = A.adjoint.comp B := by
  ext x
  rw [NuclearSeries.operator_apply]
  have h := A.adjoint.hasSum (b.hasSum_repr (B x))
  simpa only [ContinuousLinearMap.comp_apply, hilbertSchmidtNuclearSeries,
    ContinuousLinearMap.adjoint_inner_left, b.repr_apply_apply, map_smul] using h.tsum_eq

theorem hilbertSchmidt_adjoint_comp_isTraceClass {A B : H →L[ℂ] K}
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B) [SeparableSpace K] :
    IsTraceClass (A.adjoint.comp B) := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ K
  let := orthonormal_countable b.orthonormal
  rw [← hilbertSchmidtNuclearSeries_operator hA hB b]
  exact (hilbertSchmidtNuclearSeries hA hB b).isTraceClass_operator

theorem hilbertSchmidt_adjoint_comp_nuclearNorm_le {A B : H →L[ℂ] K}
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B) [SeparableSpace K] :
    nuclearNorm (A.adjoint.comp B) ≤
      ENNReal.ofReal (Real.sqrt (hilbertSchmidtSq A).toReal *
        Real.sqrt (hilbertSchmidtSq B).toReal) := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ K
  let := orthonormal_countable b.orthonormal
  rw [← hilbertSchmidtNuclearSeries_operator hA hB b]
  exact (hilbertSchmidtNuclearSeries hA hB b).nuclearNorm_operator_le_cost.trans
    (ENNReal.ofReal_le_ofReal (hilbertSchmidtNuclearSeries_cost_le hA hB b))

theorem operatorTrace_hilbertSchmidt_adjoint_comp {A B : H →L[ℂ] K}
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B) [SeparableSpace K] :
    operatorTrace (A.adjoint.comp B) = hilbertSchmidtProductTrace A B := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  rw [operatorTrace_eq_diagonal_tsum (hilbertSchmidt_adjoint_comp_isTraceClass hA hB) b]
  exact (hilbertSchmidtProductTrace_eq_diagonal_tsum hA hB b).symm

end HighDimensionalNeumannPolya
