module

public import HighDimensionalNeumannPolya.PrimaryRowOperators
public import HighDimensionalNeumannPolya.FiniteTraceSums
public import HighDimensionalNeumannPolya.HilbertSchmidtPolynomial

/-!
The diagonal entry after a finite orthogonal splitting is one operator:
`∑ n, v n * Z * v n`. Scalar multipliers are fixed when the squared
entries sum to one. All subsequent inverses must refer to this sum.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace HighDimensionalNeumannPolya

section Algebra

variable {ι A : Type*} [Ring A]

def finiteDiagonalConjugation (s : Finset ι) (v : ι → A) (Z : A) : A :=
  ∑ n ∈ s, v n * Z * v n

theorem finiteDiagonalConjugation_add (s : Finset ι) (v : ι → A) (Z Y : A) :
    finiteDiagonalConjugation s v (Z + Y) =
      finiteDiagonalConjugation s v Z + finiteDiagonalConjugation s v Y := by
  simp only [finiteDiagonalConjugation, mul_add, add_mul, Finset.sum_add_distrib]

theorem finiteDiagonalConjugation_sub (s : Finset ι) (v : ι → A) (Z Y : A) :
    finiteDiagonalConjugation s v (Z - Y) =
      finiteDiagonalConjugation s v Z - finiteDiagonalConjugation s v Y := by
  simp only [finiteDiagonalConjugation, mul_sub, sub_mul, Finset.sum_sub_distrib]

theorem finiteDiagonalConjugation_scalar (s : Finset ι) (v : ι → A) (m : A)
    (hm : ∀ n ∈ s, Commute (v n) m) (hv : ∑ n ∈ s, v n * v n = 1) :
    finiteDiagonalConjugation s v m = m := by
  unfold finiteDiagonalConjugation
  calc
    _ = ∑ n ∈ s, m * (v n * v n) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [(hm n hn).eq, mul_assoc]
    _ = m * (∑ n ∈ s, v n * v n) := (Finset.mul_sum s _ m).symm
    _ = m := by rw [hv, mul_one]

theorem finiteDiagonalConjugation_sandwich (s : Finset ι) (v : ι → A) (w Z : A)
    (hw : ∀ n ∈ s, Commute (v n) w) :
    w * finiteDiagonalConjugation s v Z * w =
      finiteDiagonalConjugation s v (w * Z * w) := by
  simp only [finiteDiagonalConjugation, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n hn
  calc
    _ = (w * v n) * Z * (v n * w) := by noncomm_ring
    _ = (v n * w) * Z * (w * v n) := by rw [(hw n hn).eq]
    _ = _ := by noncomm_ring

end Algebra

variable {ι H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace H] in
theorem finiteDiagonalConjugation_smul (s : Finset ι)
    (v : ι → H →L[ℂ] H) (Z : H →L[ℂ] H) (c : ℂ) :
    finiteDiagonalConjugation s v (c • Z) = c • finiteDiagonalConjugation s v Z := by
  simp only [finiteDiagonalConjugation, mul_smul_comm, smul_mul_assoc, Finset.smul_sum]

theorem finiteDiagonalConjugation_selfAdjoint (s : Finset ι)
    (v : ι → H →L[ℂ] H) (Z : H →L[ℂ] H)
    (hv : ∀ n ∈ s, IsSelfAdjoint (v n)) (hZ : IsSelfAdjoint Z) :
    IsSelfAdjoint (finiteDiagonalConjugation s v Z) :=
  isSelfAdjoint_sum s fun n hn => hZ.conjugate_self (hv n hn)

theorem finiteDiagonalConjugation_isTraceClass (s : Finset ι)
    (v : ι → H →L[ℂ] H) {Z : H →L[ℂ] H} (hZ : IsTraceClass Z) :
    IsTraceClass (finiteDiagonalConjugation s v Z) :=
  IsTraceClass.finset_sum s _ fun n _ => (hZ.comp_left (v n)).comp_right (v n)

theorem finiteDiagonalConjugation_trace (s : Finset ι)
    (v : ι → H →L[ℂ] H) {Z : H →L[ℂ] H} (hZ : IsTraceClass Z) :
    operatorTrace (finiteDiagonalConjugation s v Z) =
      ∑ n ∈ s, operatorTrace (v n * Z * v n) :=
  (operatorTrace_finset_sum s _ fun n _ => (hZ.comp_left (v n)).comp_right (v n)).2

omit [CompleteSpace H] [CompleteSpace K] in
theorem finiteHilbertSchmidt_sum (s : Finset ι) (A : ι → H →L[ℂ] K)
    (hA : ∀ n ∈ s, IsHilbertSchmidt (A n)) :
    IsHilbertSchmidt (∑ n ∈ s, A n) ∧
      hilbertSchmidtNorm (∑ n ∈ s, A n) ≤ ∑ n ∈ s, hilbertSchmidtNorm (A n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨isHilbertSchmidt_zero, by simp [hilbertSchmidtNorm, hilbertSchmidtSq_zero]⟩
  | @insert n s hn ih =>
    have ha := hA n (Finset.mem_insert_self _ _)
    have hs := ih (fun m hm => hA m (Finset.mem_insert_of_mem hm))
    rw [Finset.sum_insert hn, Finset.sum_insert hn]
    exact ⟨ha.add hs.1,
      (hilbertSchmidtNorm_add_le ha hs.1).trans (add_le_add le_rfl hs.2)⟩

theorem finiteDiagonalConjugation_hilbertSchmidt (s : Finset ι)
    (v : ι → H →L[ℂ] H) {Z : H →L[ℂ] H} (hZ : IsHilbertSchmidt Z) :
    IsHilbertSchmidt (finiteDiagonalConjugation s v Z) ∧
      hilbertSchmidtNorm (finiteDiagonalConjugation s v Z) ≤
        (∑ n ∈ s, ‖v n‖ * ‖v n‖) * hilbertSchmidtNorm Z := by
  have hs := finiteHilbertSchmidt_sum s (fun n => v n * Z * v n)
    (fun n _ => (hZ.comp_left (v n)).comp_right (v n))
  refine ⟨hs.1, hs.2.trans ?_⟩
  calc
    _ ≤ ∑ n ∈ s, (‖v n‖ * ‖v n‖) * hilbertSchmidtNorm Z := by
      apply Finset.sum_le_sum
      intro n _
      exact ((hilbertSchmidtNorm_comp_right_le (hZ.comp_left (v n)) (v n)).trans
        (mul_le_mul_of_nonneg_left (hilbertSchmidtNorm_comp_left_le hZ (v n))
          (norm_nonneg _))).trans_eq (by ring)
    _ = _ := (Finset.sum_mul s _ _).symm

theorem finiteTrace_sum_bound (s : Finset ι) (A : ι → H →L[ℂ] H)
    (B : ι → ℝ) (hA : ∀ n ∈ s, IsTraceClass (A n))
    (hB : ∀ n ∈ s, ‖operatorTrace (A n)‖ ≤ B n) :
    IsTraceClass (∑ n ∈ s, A n) ∧
      ‖operatorTrace (∑ n ∈ s, A n)‖ ≤ ∑ n ∈ s, B n := by
  have hs := operatorTrace_finset_sum s A hA
  refine ⟨hs.1, ?_⟩
  rw [hs.2]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum hB)

theorem primaryRowConjugation_eq_finiteDiagonal {d : ℕ}
    (qs : List (PrimaryAngularStep d)) (i : PrimarySlots qs.length)
    (Z : FreeL2 d →L[ℂ] FreeL2 d) :
    primaryRowConjugation qs i i Z =
      finiteDiagonalConjugation (primaryRowColumns qs.length i)
        (fun n => (primaryEntrySymbol qs i n).operator volume) Z :=
  primaryRowConjugation_eq_columns qs i i Z

end HighDimensionalNeumannPolya
