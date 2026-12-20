module

public import HighDimensionalNeumannPolya.WeightedTrace

/-!
The extended trace of positive bounded Hilbert-space operators.
It is intrinsically defined by finite orthonormal diagonal sums.
Square roots, not an assumed trace identity, give the basis formula.
-/

@[expose] public noncomputable section

open scoped ENNReal InnerProductSpace BigOperators NNReal

namespace HighDimensionalNeumannPolya

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def positiveTrace (A : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨆ n : ℕ, ⨆ e : Fin n → H, ⨆ (_he : Orthonormal ℂ e),
    ENNReal.ofReal (∑ i : Fin n, (⟪e i, A (e i)⟫_ℂ).re)

theorem positiveTrace_zero : positiveTrace (0 : H →L[ℂ] H) = 0 := by
  simp [positiveTrace]

theorem positiveTrace_mono_form {A B : H →L[ℂ] H}
    (h : ∀ x, (⟪x, A x⟫_ℂ).re ≤ (⟪x, B x⟫_ℂ).re) :
    positiveTrace A ≤ positiveTrace B := by
  apply iSup_mono
  intro n
  apply iSup_mono
  intro e
  apply iSup_mono
  intro _
  exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ => h (e i))

section Complete

variable [CompleteSpace H] [CompleteSpace K]

theorem adjoint_comp_self_diagonal (A : H →L[ℂ] K) (x : H) :
    (⟪x, (A.adjoint.comp A) x⟫_ℂ).re = ‖A x‖ ^ 2 := by
  change (⟪x, A.adjoint (A x)⟫_ℂ).re = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

theorem positiveTrace_adjoint_comp_self (A : H →L[ℂ] K) :
    positiveTrace (A.adjoint.comp A) = hilbertSchmidtSq A := by
  simp only [positiveTrace, hilbertSchmidtSq, adjoint_comp_self_diagonal]

theorem positiveTrace_comp_adjoint (A : H →L[ℂ] K) :
    positiveTrace (A.comp A.adjoint) = hilbertSchmidtSq A := by
  simpa only [ContinuousLinearMap.adjoint_adjoint, hilbertSchmidtSq_adjoint] using
    positiveTrace_adjoint_comp_self A.adjoint

theorem positiveTrace_adjoint_products (A : H →L[ℂ] K) :
    positiveTrace (A.adjoint.comp A) = positiveTrace (A.comp A.adjoint) := by
  rw [positiveTrace_adjoint_comp_self, positiveTrace_comp_adjoint]

theorem nonnegative_eq_sqrt_adjoint_comp_sqrt (A : H →L[ℂ] H) (hA : 0 ≤ A) :
    A = (CFC.sqrt A).adjoint.comp (CFC.sqrt A) := by
  have hs : IsSelfAdjoint (CFC.sqrt A) := (CFC.sqrt_nonneg A).isSelfAdjoint
  rw [hs.adjoint_eq]
  exact (CFC.sqrt_mul_sqrt_self A hA).symm

theorem positiveTrace_eq_sqrt_hilbertSchmidtSq (A : H →L[ℂ] H) (hA : 0 ≤ A) :
    positiveTrace A = hilbertSchmidtSq (CFC.sqrt A) := by
  conv_lhs => rw [nonnegative_eq_sqrt_adjoint_comp_sqrt A hA]
  exact positiveTrace_adjoint_comp_self _

theorem nonnegative_diagonal_eq_sqrt_norm_sq (A : H →L[ℂ] H) (hA : 0 ≤ A)
    (x : H) : (⟪x, A x⟫_ℂ).re = ‖CFC.sqrt A x‖ ^ 2 := by
  conv_lhs => rw [nonnegative_eq_sqrt_adjoint_comp_sqrt A hA]
  exact adjoint_comp_self_diagonal _ _

theorem positiveTrace_eq_hilbertBasis_tsum {ι : Type*}
    (A : H →L[ℂ] H) (hA : 0 ≤ A) (b : HilbertBasis ι ℂ H) :
    positiveTrace A = ∑' i, ENNReal.ofReal (⟪b i, A (b i)⟫_ℂ).re := by
  rw [positiveTrace_eq_sqrt_hilbertSchmidtSq A hA,
    hilbertSchmidtSq_eq_hilbertBasis_tsum _ b]
  apply tsum_congr
  intro i
  rw [nonnegative_diagonal_eq_sqrt_norm_sq A hA]

theorem positiveTrace_add (A B : H →L[ℂ] H) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    positiveTrace (A + B) = positiveTrace A + positiveTrace B := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  rw [positiveTrace_eq_hilbertBasis_tsum _ (add_nonneg hA hB) b,
    positiveTrace_eq_hilbertBasis_tsum A hA b, positiveTrace_eq_hilbertBasis_tsum B hB b]
  have hi (i : ι) : ENNReal.ofReal (⟪b i, (A + B) (b i)⟫_ℂ).re =
      ENNReal.ofReal (⟪b i, A (b i)⟫_ℂ).re +
        ENNReal.ofReal (⟪b i, B (b i)⟫_ℂ).re := by
    rw [add_apply, inner_add_right, Complex.add_re]
    exact ENNReal.ofReal_add
      ((ContinuousLinearMap.nonneg_iff_isPositive.mp hA).re_inner_nonneg_right _)
      ((ContinuousLinearMap.nonneg_iff_isPositive.mp hB).re_inner_nonneg_right _)
  simp_rw [hi]
  exact tsum_add

theorem positiveTrace_conjugate_le (A : H →L[ℂ] H) (hA : 0 ≤ A)
    (B : K →L[ℂ] H) :
    positiveTrace (B.adjoint.comp (A.comp B)) ≤
      ENNReal.ofReal (‖B‖ ^ 2) * positiveTrace A := by
  have he : B.adjoint.comp (A.comp B) =
      ((CFC.sqrt A).comp B).adjoint.comp ((CFC.sqrt A).comp B) := by
    conv_lhs => rw [nonnegative_eq_sqrt_adjoint_comp_sqrt A hA]
    rw [ContinuousLinearMap.adjoint_comp]
    simp only [ContinuousLinearMap.comp_assoc]
  rw [he, positiveTrace_adjoint_comp_self, positiveTrace_eq_sqrt_hilbertSchmidtSq A hA]
  exact hilbertSchmidtSq_comp_right_le _ _

end Complete

namespace ComplexNeumann

open MeasureTheory Set TopologicalSpace
open NeumannProduct (Point)

variable {d : ℕ}

theorem coefficientGram_positiveTrace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0) :
    positiveTrace (FrozenTrial.gram (coefficientRestriction Ω R)) =
      ENNReal.ofReal (volume.real (Ω : Set (Point d)) *
        volume.real (Metric.closedBall (0 : Point d) R)) := by
  rw [FrozenTrial.gram, positiveTrace_adjoint_comp_self,
    restriction_hilbertSchmidtSq_eq Ω hfinite R]

theorem weightedGram_positiveTrace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0)
    (a : FrequencyWeight d R) :
    positiveTrace (FrozenTrial.gram (weightedRestriction Ω R a)) =
      ENNReal.ofReal (volume.real (Ω : Set (Point d)) * a.squareMass) := by
  rw [FrozenTrial.gram, positiveTrace_adjoint_comp_self,
    weightedRestriction_hilbertSchmidtSq_eq Ω hfinite a]

end ComplexNeumann

end HighDimensionalNeumannPolya
