module

public import HighDimensionalNeumannPolya.FinitePolarInteraction
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
Actual column maps on a finite Hilbert direct sum. The adjoint has the
expected components, and the squared Hilbert--Schmidt cost is the sum
of the column costs, with no factor depending on the number of slots.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def finiteHilbertColumnSum (C : ∀ i, E i →L[ℂ] H) : PiLp 2 E →L[ℂ] H :=
  ∑ i, (C i).comp (PiLp.proj 2 E i)

@[simp] theorem finiteHilbertColumnSum_apply (C : ∀ i, E i →L[ℂ] H)
    (v : PiLp 2 E) :
    finiteHilbertColumnSum C v = ∑ i, C i (v i) := by
  simp [finiteHilbertColumnSum]

theorem finiteHilbertColumnSum_single [DecidableEq ι]
    (C : ∀ i, E i →L[ℂ] H) (i : ι) (v : E i) :
    finiteHilbertColumnSum C (PiLp.single 2 i v) = C i v := by
  rw [finiteHilbertColumnSum_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

def finiteHilbertSlot [DecidableEq ι] (i : ι) : E i →L[ℂ] PiLp 2 E :=
  (PiLp.continuousLinearEquiv 2 ℂ E).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℂ E i)

omit [Fintype ι] in
@[simp] theorem finiteHilbertSlot_apply [DecidableEq ι] (i : ι) (v : E i) :
    finiteHilbertSlot i v = PiLp.single 2 i v := rfl

theorem finiteHilbertSlot_norm [DecidableEq ι] (i : ι) (v : E i) :
    ‖finiteHilbertSlot i v‖ = ‖v‖ := by
  simp [PiLp.norm_single]

def finiteHilbertDiagonal {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)]
    (A : ∀ i, E i →L[ℂ] F i) : PiLp 2 E →L[ℂ] PiLp 2 F :=
  (PiLp.continuousLinearEquiv 2 ℂ F).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => (A i).comp (PiLp.proj 2 E i))

omit [Fintype ι] in
@[simp] theorem finiteHilbertDiagonal_apply {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)]
    (A : ∀ i, E i →L[ℂ] F i) (v : PiLp 2 E) (i : ι) :
    finiteHilbertDiagonal A v i = A i (v i) := rfl

variable [∀ i, CompleteSpace (E i)] [CompleteSpace H]

theorem finiteHilbertColumnSum_adjoint_apply
    (C : ∀ i, E i →L[ℂ] H) (v : H) (i : ι) :
    (finiteHilbertColumnSum C).adjoint v i = (C i).adjoint v := by
  classical
  apply ext_inner_left ℂ
  intro w
  have hs : ⟪PiLp.single 2 i w, (finiteHilbertColumnSum C).adjoint v⟫_ℂ =
      ⟪w, (finiteHilbertColumnSum C).adjoint v i⟫_ℂ := by
    rw [PiLp.inner_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · simp
  rw [← hs, ContinuousLinearMap.adjoint_inner_right,
    finiteHilbertColumnSum_single, ← ContinuousLinearMap.adjoint_inner_right]

theorem finiteHilbertSlot_adjoint [DecidableEq ι] (i : ι) :
    (finiteHilbertSlot (E := E) i).adjoint = PiLp.proj 2 E i := by
  ext v
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right, finiteHilbertSlot_apply,
    PiLp.inner_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

theorem finiteHilbertSlot_inner_left [DecidableEq ι] (i : ι) (v : E i)
    (w : PiLp 2 E) :
    ⟪finiteHilbertSlot i v, w⟫_ℂ = ⟪v, w i⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, finiteHilbertSlot_adjoint]
  rfl

theorem finiteHilbertSlot_adjoint_comp_self [DecidableEq ι] (i : ι) :
    (finiteHilbertSlot (E := E) i).adjoint.comp (finiteHilbertSlot i) = 1 := by
  rw [finiteHilbertSlot_adjoint]
  ext v
  simp

theorem finiteHilbertDiagonal_adjoint {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)]
    [∀ i, CompleteSpace (F i)] (A : ∀ i, E i →L[ℂ] F i) :
    (finiteHilbertDiagonal A).adjoint = finiteHilbertDiagonal (fun i => (A i).adjoint) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
  simp only [finiteHilbertDiagonal_apply, ContinuousLinearMap.adjoint_inner_right]

theorem finiteHilbertColumnSum_diagonal_factor
    (C : ∀ i, E i →L[ℂ] H) (J : ∀ i, E i →L[ℂ] E i) :
    (finiteHilbertColumnSum C).comp
        ((finiteHilbertDiagonal J).comp (finiteHilbertColumnSum C).adjoint) =
      ∑ i, (C i).comp ((J i).comp (C i).adjoint) := by
  ext v
  simp [finiteHilbertColumnSum_adjoint_apply]

variable [∀ i, FiniteDimensional ℂ (E i)]

theorem finiteHilbertColumnSum_hilbertSchmidtSq (C : ∀ i, E i →L[ℂ] H) :
    hilbertSchmidtSq (finiteHilbertColumnSum C) = ∑ i, hilbertSchmidtSq (C i) := by
  classical
  let b (i : ι) := stdOrthonormalBasis ℂ (E i)
  rw [finiteHilbertSchmidtSq_eq_basis_sum _ (Pi.orthonormalBasis b)]
  simp_rw [Pi.orthonormalBasis_apply, finiteHilbertColumnSum_single]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  exact (finiteHilbertSchmidtSq_eq_basis_sum (C i) (b i)).symm

end HighDimensionalNeumannPolya
