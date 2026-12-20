module

public import HighDimensionalNeumannPolya.HilbertSchmidtPairing

/-!
The trace of actual products of two Hilbert--Schmidt maps. It is
specified by polarization and proved to be the absolutely convergent
diagonal series in every Hilbert basis. Equal operator products have
equal traces even when their factorizations use different codomains.
-/

@[expose] public noncomputable section

open scoped ENNReal InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya

variable {H K L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  [CompleteSpace H] [CompleteSpace K] [CompleteSpace L]

def hilbertSchmidtProductTrace (A B : H →L[ℂ] K) : ℂ :=
  (((hilbertSchmidtSq (A + B)).toReal - (hilbertSchmidtSq (A - B)).toReal) / 4 : ℝ) +
    ((((hilbertSchmidtSq (A - Complex.I • B)).toReal -
      (hilbertSchmidtSq (A + Complex.I • B)).toReal) / 4 : ℝ) : ℂ) * Complex.I

theorem hilbertSchmidtProductTrace_cyclic (A B : H →L[ℂ] K) :
    hilbertSchmidtProductTrace A B = hilbertSchmidtProductTrace B.adjoint A.adjoint := by
  have hplus : hilbertSchmidtSq (B.adjoint + A.adjoint) = hilbertSchmidtSq (A + B) := by
    rw [← map_add, hilbertSchmidtSq_adjoint, add_comm]
  have hminus : hilbertSchmidtSq (B.adjoint - A.adjoint) = hilbertSchmidtSq (A - B) := by
    rw [← map_sub, hilbertSchmidtSq_adjoint]
    have he : B - A = -(A - B) := by abel
    rw [he, hilbertSchmidtSq_neg]
  have himinus : hilbertSchmidtSq (B.adjoint - Complex.I • A.adjoint) =
      hilbertSchmidtSq (A - Complex.I • B) := by
    have he : Complex.I • (A - Complex.I • B) = B + Complex.I • A := by
      rw [smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_comm]
    have ha : B.adjoint - Complex.I • A.adjoint = (B + Complex.I • A).adjoint := by
      simp [map_add, map_smulₛₗ, sub_eq_add_neg]
    rw [ha, ← he, hilbertSchmidtSq_adjoint, hilbertSchmidtSq_smul]
    simp
  have hiplus : hilbertSchmidtSq (B.adjoint + Complex.I • A.adjoint) =
      hilbertSchmidtSq (A + Complex.I • B) := by
    have he : (-Complex.I) • (A + Complex.I • B) = B - Complex.I • A := by
      simp only [smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul,
        neg_smul, sub_eq_add_neg]
      abel
    have ha : B.adjoint + Complex.I • A.adjoint = (B - Complex.I • A).adjoint := by
      simp [map_smulₛₗ, sub_eq_add_neg]
    rw [ha, ← he, hilbertSchmidtSq_adjoint, hilbertSchmidtSq_smul]
    simp
  simp only [hilbertSchmidtProductTrace, hplus, hminus, himinus, hiplus]

theorem hilbertSchmidtProductTrace_eq_pairing_tsum {ι : Type*}
    {A B : H →L[ℂ] K} (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B)
    (b : HilbertBasis ι ℂ H) :
    hilbertSchmidtProductTrace A B = ∑' i, ⟪A (b i), B (b i)⟫_ℂ := by
  apply Complex.ext
  · simp [hilbertSchmidtProductTrace, hilbertSchmidt_pairing_re hA hB b]
  · simp [hilbertSchmidtProductTrace, hilbertSchmidt_pairing_im hA hB b]

theorem hilbertSchmidtProductTrace_summable_diagonal {ι : Type*}
    {A B : H →L[ℂ] K} (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B)
    (b : HilbertBasis ι ℂ H) :
    Summable (fun i => ‖⟪b i, (A.adjoint.comp B) (b i)⟫_ℂ‖) := by
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right] using
    hA.summable_norm_inner hB b

theorem hilbertSchmidtProductTrace_eq_diagonal_tsum {ι : Type*}
    {A B : H →L[ℂ] K} (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B)
    (b : HilbertBasis ι ℂ H) :
    hilbertSchmidtProductTrace A B =
      ∑' i, ⟪b i, (A.adjoint.comp B) (b i)⟫_ℂ := by
  rw [hilbertSchmidtProductTrace_eq_pairing_tsum hA hB b]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]

theorem hilbertSchmidtProductTrace_factorization_independent
    {A B : H →L[ℂ] K} {C D : H →L[ℂ] L}
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B)
    (hC : IsHilbertSchmidt C) (hD : IsHilbertSchmidt D)
    (he : A.adjoint.comp B = C.adjoint.comp D) :
    hilbertSchmidtProductTrace A B = hilbertSchmidtProductTrace C D := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  rw [hilbertSchmidtProductTrace_eq_diagonal_tsum hA hB b, he,
    hilbertSchmidtProductTrace_eq_diagonal_tsum hC hD b]

theorem hilbertSchmidtProductTrace_add_right {A B C : H →L[ℂ] K}
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B) (hC : IsHilbertSchmidt C) :
    hilbertSchmidtProductTrace A (B + C) =
      hilbertSchmidtProductTrace A B + hilbertSchmidtProductTrace A C := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  rw [hilbertSchmidtProductTrace_eq_pairing_tsum hA (hB.add hC) b,
    hilbertSchmidtProductTrace_eq_pairing_tsum hA hB b,
    hilbertSchmidtProductTrace_eq_pairing_tsum hA hC b]
  simp only [add_apply, inner_add_right]
  exact (hA.summable_inner hB b).tsum_add (hA.summable_inner hC b)

theorem hilbertSchmidtProductTrace_smul_right {A B : H →L[ℂ] K}
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B) (z : ℂ) :
    hilbertSchmidtProductTrace A (z • B) = z * hilbertSchmidtProductTrace A B := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  rw [hilbertSchmidtProductTrace_eq_pairing_tsum hA (hB.smul z) b,
    hilbertSchmidtProductTrace_eq_pairing_tsum hA hB b]
  simp only [smul_apply, inner_smul_right]
  exact tsum_mul_left

theorem hilbertSchmidtProductTrace_norm_le {A B : H →L[ℂ] K}
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B) :
    ‖hilbertSchmidtProductTrace A B‖ ≤
      (hilbertSchmidtSq A).toReal + (hilbertSchmidtSq B).toReal := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  rw [hilbertSchmidtProductTrace_eq_pairing_tsum hA hB b]
  calc
    _ ≤ ∑' i, ‖⟪A (b i), B (b i)⟫_ℂ‖ :=
      norm_tsum_le_tsum_norm (hA.summable_norm_inner hB b)
    _ ≤ ∑' i, (‖A (b i)‖ ^ 2 + ‖B (b i)‖ ^ 2) := by
      apply (hA.summable_norm_inner hB b).tsum_le_tsum _
        ((hA.summable_norm_sq b).add (hB.summable_norm_sq b))
      intro i
      have hc := norm_inner_le_norm (𝕜 := ℂ) (A (b i)) (B (b i))
      nlinarith [sq_nonneg (‖A (b i)‖ - ‖B (b i)‖)]
    _ = _ := by
      rw [(hA.summable_norm_sq b).tsum_add (hB.summable_norm_sq b),
        (hA.hasSum_norm_sq b).tsum_eq, (hB.hasSum_norm_sq b).tsum_eq]

end HighDimensionalNeumannPolya
