module

public import HighDimensionalNeumannPolya.RestrictionTrace

/-!
The extended squared Hilbert--Schmidt norm, defined intrinsically by
finite orthonormal families. The definition allows infinite values.
The construction is independent of a choice of Hilbert basis.
-/

@[expose] public noncomputable section

open scoped ENNReal NNReal InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya

variable {H K L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K]
  [NormedAddCommGroup L] [NormedSpace ℂ L]

def hilbertSchmidtSq (A : H →L[ℂ] K) : ℝ≥0∞ :=
  ⨆ n : ℕ, ⨆ e : Fin n → H, ⨆ (_he : Orthonormal ℂ e),
    ENNReal.ofReal (∑ i : Fin n, ‖A (e i)‖ ^ 2)

theorem finite_sum_le_hilbertSchmidtSq (A : H →L[ℂ] K)
    {n : ℕ} (e : Fin n → H) (he : Orthonormal ℂ e) :
    ENNReal.ofReal (∑ i : Fin n, ‖A (e i)‖ ^ 2) ≤ hilbertSchmidtSq A :=
  le_iSup_of_le n (le_iSup_of_le e (le_iSup_of_le he le_rfl))

theorem hilbertSchmidtSq_le_of_finite_sums (A : H →L[ℂ] K) (C : ℝ)
    (h : ∀ (n : ℕ) (e : Fin n → H), Orthonormal ℂ e →
      ∑ i : Fin n, ‖A (e i)‖ ^ 2 ≤ C) :
    hilbertSchmidtSq A ≤ ENNReal.ofReal C := by
  apply iSup_le
  intro n
  apply iSup_le
  intro e
  apply iSup_le
  intro he
  exact ENNReal.ofReal_le_ofReal (h n e he)

theorem hilbertSchmidtSq_zero :
    hilbertSchmidtSq (0 : H →L[ℂ] K) = 0 := by
  simp [hilbertSchmidtSq]

theorem hilbertSchmidtSq_mono {A B : H →L[ℂ] K}
    (h : ∀ f, ‖A f‖ ≤ ‖B f‖) : hilbertSchmidtSq A ≤ hilbertSchmidtSq B := by
  apply iSup_le
  intro n
  apply iSup_le
  intro e
  apply iSup_le
  intro he
  exact (ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h (e i)) 2)).trans
      (finite_sum_le_hilbertSchmidtSq B e he)

theorem hilbertSchmidtSq_comp_le (B : K →L[ℂ] L) (A : H →L[ℂ] K) :
    hilbertSchmidtSq (B.comp A) ≤ ENNReal.ofReal (‖B‖ ^ 2) * hilbertSchmidtSq A := by
  apply iSup_le
  intro n
  apply iSup_le
  intro e
  apply iSup_le
  intro he
  have h : (∑ i : Fin n, ‖B (A (e i))‖ ^ 2) ≤
      ‖B‖ ^ 2 * ∑ i : Fin n, ‖A (e i)‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact (pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm _) 2).trans_eq (mul_pow _ _ _)
  calc
    _ ≤ ENNReal.ofReal (‖B‖ ^ 2 * ∑ i : Fin n, ‖A (e i)‖ ^ 2) :=
      ENNReal.ofReal_le_ofReal h
    _ = ENNReal.ofReal (‖B‖ ^ 2) *
        ENNReal.ofReal (∑ i : Fin n, ‖A (e i)‖ ^ 2) :=
      ENNReal.ofReal_mul (sq_nonneg _)
    _ ≤ _ := by
      gcongr
      exact finite_sum_le_hilbertSchmidtSq A e he

theorem hilbertSchmidtSq_add_le (A B : H →L[ℂ] K) :
    hilbertSchmidtSq (A + B) ≤
      2 * (hilbertSchmidtSq A + hilbertSchmidtSq B) := by
  apply iSup_le
  intro n
  apply iSup_le
  intro e
  apply iSup_le
  intro he
  have hn (f : H) : ‖A f + B f‖ ^ 2 ≤ 2 * (‖A f‖ ^ 2 + ‖B f‖ ^ 2) := by
    have hs := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (A f) (B f)) 2
    nlinarith [sq_nonneg (‖A f‖ - ‖B f‖)]
  have h : (∑ i : Fin n, ‖(A + B) (e i)‖ ^ 2) ≤
      2 * ((∑ i : Fin n, ‖A (e i)‖ ^ 2) + ∑ i : Fin n, ‖B (e i)‖ ^ 2) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hn (e i)
  calc
    _ ≤ ENNReal.ofReal (2 *
        ((∑ i : Fin n, ‖A (e i)‖ ^ 2) + ∑ i : Fin n, ‖B (e i)‖ ^ 2)) :=
      ENNReal.ofReal_le_ofReal h
    _ = 2 * (ENNReal.ofReal (∑ i : Fin n, ‖A (e i)‖ ^ 2) +
        ENNReal.ofReal (∑ i : Fin n, ‖B (e i)‖ ^ 2)) := by
      rw [ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      norm_num
    _ ≤ _ := by
      gcongr
      · exact finite_sum_le_hilbertSchmidtSq A e he
      · exact finite_sum_le_hilbertSchmidtSq B e he

namespace ComplexNeumann

open MeasureTheory Set TopologicalSpace
open NeumannProduct (Point)

variable {d : ℕ}

theorem restriction_hilbertSchmidtSq_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0) :
    hilbertSchmidtSq (coefficientRestriction Ω R) ≤
      ENNReal.ofReal (volume.real (Ω : Set (Point d)) *
        volume.real (Metric.closedBall (0 : Point d) R)) := by
  apply hilbertSchmidtSq_le_of_finite_sums
  intro n e he
  exact finite_restriction_trace_le Ω hfinite R e he Finset.univ

theorem restriction_hilbertSchmidtSq_lt_top (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0) :
    hilbertSchmidtSq (coefficientRestriction Ω R) < ∞ :=
  (restriction_hilbertSchmidtSq_le Ω hfinite R).trans_lt ENNReal.ofReal_lt_top

end ComplexNeumann

end HighDimensionalNeumannPolya
