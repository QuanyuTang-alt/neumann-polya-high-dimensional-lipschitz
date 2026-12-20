module

public import HighDimensionalNeumannPolya.SourcePolynomialReconstruction

/-!
Finite reconstruction in the actual Hilbert--Schmidt and trace ideals.
The combined sample budgets yield the explicit factor 256 C^5.
-/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem sourceScale_hilbertSchmidt_finset_sum {ι : Type*}
    (s : Finset ι) (A : ι → H →L[ℂ] H) (hA : ∀ i ∈ s, IsHilbertSchmidt (A i)) :
    IsHilbertSchmidt (∑ i ∈ s, A i) ∧
      hilbertSchmidtNorm (∑ i ∈ s, A i) ≤ ∑ i ∈ s, hilbertSchmidtNorm (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨isHilbertSchmidt_zero, by simp [hilbertSchmidtNorm, hilbertSchmidtSq_zero]⟩
  | @insert i s hi ih =>
    have h := hA i (Finset.mem_insert_self _ _)
    have ht := ih (fun j hj => hA j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨h.add ht.1, (hilbertSchmidtNorm_add_le h ht.1).trans (add_le_add le_rfl ht.2)⟩

theorem sourceScale_hilbertSchmidt_sum_bound {ι : Type*} [Fintype ι]
    {C B : ℝ} (hC : 1 ≤ C)
    (A : Fin 4 → ι → H →L[ℂ] H)
    (hA : ∀ i k, IsHilbertSchmidt (A i k))
    (hbudget : ∀ i, ∑ k, hilbertSchmidtNorm (A i k) ≤ B) :
    (∀ k, IsHilbertSchmidt (∑ i : Fin 4, sourceScaleCoefficient (C : ℂ) i • A i k)) ∧
      (∑ k, hilbertSchmidtNorm (∑ i : Fin 4, sourceScaleCoefficient (C : ℂ) i • A i k)) ≤
        256 * C ^ 5 * B := by
  have ht (k : ι) := sourceScale_hilbertSchmidt_finset_sum Finset.univ
    (fun i : Fin 4 => sourceScaleCoefficient (C : ℂ) i • A i k)
    (fun i _ => (hA i k).smul _)
  refine ⟨fun k => (ht k).1, ?_⟩
  apply (Finset.sum_le_sum (fun k _ => (ht k).2)).trans
  simp only [hilbertSchmidtNorm_smul_finite (hA _ _)]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  calc
    _ ≤ ∑ i : Fin 4, (64 * C ^ 5) * B := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul (sourceScaleCoefficient_norm_le hC i) (hbudget i)
        (Finset.sum_nonneg (fun k _ => hilbertSchmidtNorm_nonneg _)) (by positivity)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]; ring

theorem sourceScale_trace_sum_bound {ι : Type*} [Fintype ι]
    {C B : ℝ} (hC : 1 ≤ C)
    (A : Fin 4 → ι → H →L[ℂ] H)
    (hA : ∀ i k, IsTraceClass (A i k))
    (hbudget : ∀ i, ∑ k, ‖operatorTrace (A i k)‖ ≤ B) :
    (∀ k, IsTraceClass (∑ i : Fin 4, sourceScaleCoefficient (C : ℂ) i • A i k)) ∧
      (∑ k, ‖operatorTrace (∑ i : Fin 4, sourceScaleCoefficient (C : ℂ) i • A i k)‖) ≤
        256 * C ^ 5 * B := by
  have ht (k : ι) := operatorTrace_fintype_sum
    (fun i : Fin 4 => sourceScaleCoefficient (C : ℂ) i • A i k)
    (fun i => (hA i k).smul _)
  refine ⟨fun k => (ht k).1, ?_⟩
  simp only [(ht _).2, operatorTrace_smul (hA _ _)]
  apply (Finset.sum_le_sum (fun k _ => norm_sum_le _ _)).trans
  simp only [norm_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  calc
    _ ≤ ∑ i : Fin 4, (64 * C ^ 5) * B := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul (sourceScaleCoefficient_norm_le hC i) (hbudget i)
        (Finset.sum_nonneg (fun k _ => norm_nonneg _)) (by positivity)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]; ring

end HighDimensionalNeumannPolya
