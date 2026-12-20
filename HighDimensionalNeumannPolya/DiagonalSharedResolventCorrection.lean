module

public import HighDimensionalNeumannPolya.FiniteDiagonalConjugation
public import HighDimensionalNeumannPolya.WeightedResolventCorrection
public import HighDimensionalNeumannPolya.WeightedResolventTraceError

/-!
Finite diagonal input columns can be summed before the resolvent is
taken. The classical reference and its resolvent are common to all
terms. These transfer lemmas explicitly track the column estimates;
they are not substitutes for proving those estimates in the source model.
-/

@[expose] public noncomputable section

open TopologicalSpace

namespace HighDimensionalNeumannPolya

section Algebra

variable {ι A : Type*} [Ring A]

theorem finiteSum_intertwining_column (s : Finset ι) (T ν : ι → A) (P F G : A) :
    F * ((∑ n ∈ s, T n) * P - P * (∑ n ∈ s, ν n)) * G =
      ∑ n ∈ s, F * (T n * P - P * ν n) * G := by
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]

theorem finiteSum_complement_column (s : Finset ι) (T : ι → A) (F Q : A) :
    F * (∑ n ∈ s, T n) * Q = ∑ n ∈ s, F * T n * Q := by
  simp only [Finset.sum_mul, Finset.mul_sum]

theorem finiteSum_reverse_intertwining_column
    (s : Finset ι) (T ν : ι → A) (P F G : A) :
    G * (P * (∑ n ∈ s, T n) - (∑ n ∈ s, ν n) * P) * F =
      ∑ n ∈ s, G * (P * T n - ν n * P) * F := by
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]

end Algebra

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem relativeResolvent_finiteSum_weighted_correction
    (s : Finset ι) (T ν : ι → H →L[ℂ] H) (P F : H →L[ℂ] H) (α : ℂ)
    (hT : IsUnit (1 - α • (∑ n ∈ s, T n)))
    (hν : IsUnit (1 - α • (∑ n ∈ s, ν n))) (hF : IsUnit F)
    {K : ℝ} (hK : 0 ≤ K) (hFi : ‖Ring.inverse F‖ ≤ 1)
    (hR : ‖Ring.inverse F * relativeResolvent (α • (∑ n ∈ s, T n)) *
      Ring.inverse F‖ ≤ K)
    (h₁ : ∀ n ∈ s, IsHilbertSchmidt
      (F * (T n * P - P * ν n) * relativeResolvent (α • (∑ n ∈ s, ν n))))
    (h₂ : ∀ n ∈ s, IsHilbertSchmidt (F * T n * (1 - P))) :
    let R := relativeResolvent (α • (∑ n ∈ s, T n))
    let G := relativeResolvent (α • (∑ n ∈ s, ν n))
    let D := Ring.inverse F * (R - 1 - P * (G - 1)) * Ring.inverse F
    IsHilbertSchmidt D ∧ hilbertSchmidtNorm D ≤
      ‖α‖ * K * ((∑ n ∈ s, hilbertSchmidtNorm (F * (T n * P - P * ν n) * G)) +
        ∑ n ∈ s, hilbertSchmidtNorm (F * T n * (1 - P))) := by
  let G := relativeResolvent (α • (∑ n ∈ s, ν n))
  have hA := finiteHilbertSchmidt_sum s (fun n => F * (T n * P - P * ν n) * G) h₁
  have hC := finiteHilbertSchmidt_sum s (fun n => F * T n * (1 - P)) h₂
  rw [← finiteSum_intertwining_column] at hA
  rw [← finiteSum_complement_column] at hC
  have h := relativeResolvent_weighted_correction_hilbertSchmidt
    (∑ n ∈ s, T n) (∑ n ∈ s, ν n) P F α hT hν hF hA.1 hC.1
  refine ⟨h.1, h.2.trans ?_⟩
  calc
    _ ≤ ‖α‖ * K * 1 *
        (hilbertSchmidtNorm (F * ((∑ n ∈ s, T n) * P -
          P * (∑ n ∈ s, ν n)) * G) +
            hilbertSchmidtNorm (F * (∑ n ∈ s, T n) * (1 - P))) := by
      apply mul_le_mul_of_nonneg_right _
        (add_nonneg (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _))
      exact mul_le_mul (mul_le_mul_of_nonneg_left hR (norm_nonneg _)) hFi
        (norm_nonneg _) (mul_nonneg (norm_nonneg _) hK)
    _ ≤ ‖α‖ * K * 1 *
        ((∑ n ∈ s, hilbertSchmidtNorm (F * (T n * P - P * ν n) * G)) +
          ∑ n ∈ s, hilbertSchmidtNorm (F * T n * (1 - P))) := by
      exact mul_le_mul_of_nonneg_left (add_le_add hA.2 hC.2) (by positivity)
    _ = _ := by ring

theorem relativeResolvent_finiteSum_weighted_correction_uniform
    (s : Finset ι) (T ν : ι → H →L[ℂ] H) (P F : H →L[ℂ] H) (α : ℂ)
    (hT : IsUnit (1 - α • (∑ n ∈ s, T n)))
    (hν : IsUnit (1 - α • (∑ n ∈ s, ν n))) (hF : IsUnit F)
    {K B : ℝ} (hK : 0 ≤ K) (hFi : ‖Ring.inverse F‖ ≤ 1)
    (hR : ‖Ring.inverse F * relativeResolvent (α • (∑ n ∈ s, T n)) *
      Ring.inverse F‖ ≤ K)
    (h₁ : ∀ n ∈ s, IsHilbertSchmidt
      (F * (T n * P - P * ν n) * relativeResolvent (α • (∑ n ∈ s, ν n))) ∧
        hilbertSchmidtNorm (F * (T n * P - P * ν n) *
          relativeResolvent (α • (∑ n ∈ s, ν n))) ≤ B)
    (h₂ : ∀ n ∈ s, IsHilbertSchmidt (F * T n * (1 - P)) ∧
      hilbertSchmidtNorm (F * T n * (1 - P)) ≤ B) :
    let R := relativeResolvent (α • (∑ n ∈ s, T n))
    let G := relativeResolvent (α • (∑ n ∈ s, ν n))
    let D := Ring.inverse F * (R - 1 - P * (G - 1)) * Ring.inverse F
    IsHilbertSchmidt D ∧ hilbertSchmidtNorm D ≤ 2 * ‖α‖ * K * s.card * B := by
  have h := relativeResolvent_finiteSum_weighted_correction s T ν P F α hT hν hF hK
    hFi hR (fun n hn => (h₁ n hn).1) (fun n hn => (h₂ n hn).1)
  refine ⟨h.1, h.2.trans ?_⟩
  have hsum₁ := Finset.sum_le_sum (fun n hn => (h₁ n hn).2)
  have hsum₂ := Finset.sum_le_sum (fun n hn => (h₂ n hn).2)
  calc
    _ ≤ ‖α‖ * K * ((∑ _n ∈ s, B) + ∑ _n ∈ s, B) :=
      mul_le_mul_of_nonneg_left (add_le_add hsum₁ hsum₂) (by positivity)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

variable [SeparableSpace H]

theorem relativeResolvent_finiteSum_weighted_trace_error
    (s : Finset ι) (T ν : ι → H →L[ℂ] H) (P F : H →L[ℂ] H) (α : ℂ)
    (hT : ∀ n ∈ s, IsTraceClass (T n))
    (hTunit : IsUnit (1 - α • (∑ n ∈ s, T n)))
    (hνunit : IsUnit (1 - α • (∑ n ∈ s, ν n)))
    (hP : P * P = P) (hPnorm : ‖P‖ ≤ 1) (hF : IsUnit F)
    (hscalar : IsTraceClass
      (P * (relativeResolvent (α • (∑ n ∈ s, ν n)) - 1) * P))
    (h₁ : ∀ n ∈ s, IsHilbertSchmidt
      (F * (T n * P - P * ν n) * relativeResolvent (α • (∑ n ∈ s, ν n))))
    (h₂ : ∀ n ∈ s, IsHilbertSchmidt
      (relativeResolvent (α • (∑ n ∈ s, ν n)) * (P * T n - ν n * P) * F))
    (h₃ : ∀ n ∈ s, IsHilbertSchmidt (F * T n * (1 - P)))
    (h₄ : ∀ n ∈ s, IsHilbertSchmidt ((1 - P) * T n * F))
    (hlin : ∀ n ∈ s, IsTraceClass (relativeResolvent (α • (∑ n ∈ s, ν n)) *
      P * (T n * P - P * ν n) * relativeResolvent (α • (∑ n ∈ s, ν n)) * P))
    (hcomp : ∀ n ∈ s, IsTraceClass ((1 - P) * T n * (1 - P))) :
    let R := relativeResolvent (α • (∑ n ∈ s, T n))
    let G := relativeResolvent (α • (∑ n ∈ s, ν n))
    let Q := 1 - P
    IsTraceClass (R - 1 - P * (G - 1) * P) ∧
      ‖operatorTrace (R - 1 - P * (G - 1) * P)‖ ≤
        ‖α‖ * ((∑ n ∈ s, ‖operatorTrace (G * P * (T n * P - P * ν n) * G * P)‖) +
          ∑ n ∈ s, ‖operatorTrace (Q * T n * Q)‖) +
        ‖α‖ ^ 2 * ‖Ring.inverse F * R * Ring.inverse F‖ *
          ((∑ n ∈ s, hilbertSchmidtNorm (G * (P * T n - ν n * P) * F)) *
            (∑ n ∈ s, hilbertSchmidtNorm (F * (T n * P - P * ν n) * G)) +
          (∑ n ∈ s, hilbertSchmidtNorm (Q * T n * F)) *
            ∑ n ∈ s, hilbertSchmidtNorm (F * T n * Q)) := by
  let G := relativeResolvent (α • (∑ n ∈ s, ν n))
  let Q := 1 - P
  have hA := finiteHilbertSchmidt_sum s (fun n => F * (T n * P - P * ν n) * G) h₁
  have hB := finiteHilbertSchmidt_sum s (fun n => G * (P * T n - ν n * P) * F) h₂
  have hC := finiteHilbertSchmidt_sum s (fun n => F * T n * Q) h₃
  have hD := finiteHilbertSchmidt_sum s (fun n => Q * T n * F) h₄
  rw [← finiteSum_intertwining_column] at hA
  rw [← finiteSum_reverse_intertwining_column] at hB
  rw [← finiteSum_complement_column] at hC hD
  have hL := finiteTrace_sum_bound s (fun n => G * P * (T n * P - P * ν n) * G * P)
    (fun n => ‖operatorTrace (G * P * (T n * P - P * ν n) * G * P)‖) hlin
      (fun _ _ => le_rfl)
  have hE := finiteTrace_sum_bound s (fun n => Q * T n * Q)
    (fun n => ‖operatorTrace (Q * T n * Q)‖) hcomp (fun _ _ => le_rfl)
  have heL : (∑ n ∈ s, G * P * (T n * P - P * ν n) * G * P) =
      G * P * ((∑ n ∈ s, T n) * P - P * (∑ n ∈ s, ν n)) * G * P := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [heL] at hL
  rw [← finiteSum_complement_column] at hE
  have h := relativeResolvent_weighted_trace_error (∑ n ∈ s, T n) (∑ n ∈ s, ν n)
    P F α (IsTraceClass.finset_sum s T hT) hTunit hνunit hP hPnorm hF hscalar
      hA.1 hB.1 hC.1 hD.1 hL.1 hE.1
  refine ⟨h.1, h.2.trans ?_⟩
  exact add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add hL.2 hE.2) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul hB.2 hA.2 (hilbertSchmidtNorm_nonneg _)
          (Finset.sum_nonneg fun _ _ => hilbertSchmidtNorm_nonneg _))
        (mul_le_mul hD.2 hC.2 (hilbertSchmidtNorm_nonneg _)
          (Finset.sum_nonneg fun _ _ => hilbertSchmidtNorm_nonneg _))) (by positivity))

end HighDimensionalNeumannPolya
