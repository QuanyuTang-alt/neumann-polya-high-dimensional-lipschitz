module

public import HighDimensionalNeumannPolya.TraceApproximation
public import HighDimensionalNeumannPolya.PositiveTrace

/-!
Exact trace and nuclear norm of positive Hilbert--Schmidt Gram operators.
This identifies the constructed norm with the positive trace on these
operators, rather than merely supplying an expansion-dependent bound.
-/

@[expose] public noncomputable section

open scoped ENNReal InnerProductSpace BigOperators
open TopologicalSpace

namespace HighDimensionalNeumannPolya

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace H] [CompleteSpace K]

theorem operatorTrace_adjoint_comp_self {A : H →L[ℂ] K}
    (hA : IsHilbertSchmidt A) [SeparableSpace K] :
    operatorTrace (A.adjoint.comp A) = ((hilbertSchmidtSq A).toReal : ℂ) := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  rw [operatorTrace_eq_diagonal_tsum (hilbertSchmidt_adjoint_comp_isTraceClass hA hA) b]
  have hi (i : ι) : ⟪b i, (A.adjoint.comp A) (b i)⟫_ℂ = (‖A (b i)‖ ^ 2 : ℝ) := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
    simp
  simp_rw [hi, ← Complex.ofReal_tsum]
  exact congrArg Complex.ofReal (hA.hasSum_norm_sq b).tsum_eq

theorem nuclearNorm_adjoint_comp_self {A : H →L[ℂ] K}
    (hA : IsHilbertSchmidt A) [SeparableSpace K] :
    nuclearNorm (A.adjoint.comp A) = hilbertSchmidtSq A := by
  apply le_antisymm
  · have h := hilbertSchmidt_adjoint_comp_nuclearNorm_le hA hA
    rw [Real.mul_self_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hA.ne] at h
    exact h
  · have h := ofReal_norm_operatorTrace_le_nuclearNorm (A.adjoint.comp A)
    rw [operatorTrace_adjoint_comp_self hA, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hA.ne] at h
    exact h

theorem nonnegative_isTraceClass_of_positiveTrace_lt_top {A : H →L[ℂ] H}
    (hA : 0 ≤ A) (htrace : positiveTrace A < ∞) [SeparableSpace H] :
    IsTraceClass A := by
  rw [positiveTrace_eq_sqrt_hilbertSchmidtSq A hA] at htrace
  rw [nonnegative_eq_sqrt_adjoint_comp_sqrt A hA]
  exact hilbertSchmidt_adjoint_comp_isTraceClass htrace htrace

theorem nonnegative_nuclearNorm_eq_positiveTrace {A : H →L[ℂ] H}
    (hA : 0 ≤ A) (htrace : positiveTrace A < ∞) [SeparableSpace H] :
    nuclearNorm A = positiveTrace A := by
  have hs : IsHilbertSchmidt (CFC.sqrt A) := by
    unfold IsHilbertSchmidt
    rw [← positiveTrace_eq_sqrt_hilbertSchmidtSq A hA]
    exact htrace
  conv_lhs => rw [nonnegative_eq_sqrt_adjoint_comp_sqrt A hA]
  rw [nuclearNorm_adjoint_comp_self hs]
  exact (positiveTrace_eq_sqrt_hilbertSchmidtSq A hA).symm

theorem nonnegative_operatorTrace_eq_positiveTrace {A : H →L[ℂ] H}
    (hA : 0 ≤ A) (htrace : positiveTrace A < ∞) [SeparableSpace H] :
    operatorTrace A = ((positiveTrace A).toReal : ℂ) := by
  have hs : IsHilbertSchmidt (CFC.sqrt A) := by
    unfold IsHilbertSchmidt
    rw [← positiveTrace_eq_sqrt_hilbertSchmidtSq A hA]
    exact htrace
  conv_lhs => rw [nonnegative_eq_sqrt_adjoint_comp_sqrt A hA]
  rw [operatorTrace_adjoint_comp_self hs, positiveTrace_eq_sqrt_hilbertSchmidtSq A hA]

end HighDimensionalNeumannPolya
