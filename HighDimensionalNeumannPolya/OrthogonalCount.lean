module

public import HighDimensionalNeumannPolya.OrthogonalWeakGradient
public import HighDimensionalNeumannPolya.OrthogonalDomainGeometry
public import HighDimensionalNeumannPolya.FormIndexComparison
public import HighDimensionalNeumannPolya.LipschitzSpectrum

/-! Invariance of the positive form index on rotated open sets. -/

@[expose] public noncomputable section

open Set MeasureTheory TopologicalSpace
open scoped InnerProductSpace ComplexConjugate
namespace HighDimensionalNeumannPolya.ComplexNeumann
open NeumannProduct (Point Similarity)
variable {d : ℕ}

theorem coordinate_transpose (A : Point d ≃ₗᵢ[ℝ] Point d) (i j : Fin d) :
    A (coordVector i) j = A.symm (coordVector j) i := by
  have h := A.inner_map_map (coordVector i) (A.symm (coordVector j))
  rw [A.apply_symm_apply] at h
  simpa only [coordVector, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    conj_trivial, one_mul] using h

theorem coordinate_orthogonality (A : Point d ≃ₗᵢ[ℝ] Point d) (j k : Fin d) :
    (∑ i : Fin d, A (coordVector i) j * A (coordVector i) k) =
      if j = k then 1 else 0 := by
  calc
    _ = ⟪A.symm (coordVector k), A.symm (coordVector j)⟫_ℝ := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [coordinate_transpose A i j, coordinate_transpose A i k, RCLike.inner_apply,
          conj_trivial]
    _ = _ := by
      simp [A.symm.inner_map_map, coordVector, EuclideanSpace.inner_single_left,
        PiLp.single_apply, eq_comm]

variable (S : Similarity d) (Ω : Opens (Point d))

def pullRigidH1 (hs : S.scale = 1) :
    Sobolev (S.imageDomain Ω) →ₗ[ℂ] Sobolev Ω where
  toFun u := ⟨WithLp.toLp 2 (similarityL2Linear S Ω (value _ u),
    rotateGradient S Ω u), weakGradient_rotate S Ω hs u⟩
  map_add' u v := by
    apply value_injective Ω
    rw [map_add (value Ω)]
    exact map_add ((similarityL2Linear S Ω).comp (value (S.imageDomain Ω)).toLinearMap) u v
  map_smul' c u := by
    apply value_injective Ω
    rw [map_smul (value Ω)]
    exact map_smul ((similarityL2Linear S Ω).comp (value (S.imageDomain Ω)).toLinearMap) c u

theorem pullRigid_mass (hs : S.scale = 1) (u v : Sobolev (S.imageDomain Ω)) :
    mass (pullRigidH1 S Ω hs u) (pullRigidH1 S Ω hs v) = mass u v := by
  change ⟪similarityL2Linear S Ω (value _ u), similarityL2Linear S Ω (value _ v)⟫_ℂ = _
  rw [inner_similarityL2Linear, hs, one_pow, inv_one, one_smul]
  rfl

theorem pullRigid_energy (hs : S.scale = 1) (u v : Sobolev (S.imageDomain Ω)) :
    energy (pullRigidH1 S Ω hs u) (pullRigidH1 S Ω hs v) = energy u v := by
  change ⟪rotateGradient S Ω u, rotateGradient S Ω v⟫_ℂ = _
  simp only [energy, PiLp.inner_apply, rotateGradient, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_similarityL2Linear, hs,
    one_pow, inv_one, one_smul, Finset.mul_sum, ← mul_assoc, ← Complex.ofReal_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← Complex.ofReal_sum, coordinate_orthogonality]
  simp [apply_ite]

theorem count_image_le (hs : S.scale = 1) {E : ℝ} (hE : 0 < E) :
    count (S.imageDomain Ω) E ≤ count Ω E := by
  rw [count_eq_formIndex _ hE, count_eq_formIndex _ hE]
  apply strictFormIndex_le_of_pullback (positiveForm E) (positiveForm E) (pullRigidH1 S Ω hs)
  · simp [positiveForm, mass, energy]
  · intro u hu
    simpa only [positiveForm, pullRigid_mass, pullRigid_energy] using hu

theorem count_orthogonal_le (A : Point d ≃ₗᵢ[ℝ] Point d) {E : ℝ} (hE : 0 < E) :
    count (orthogonalDomain A Ω) E ≤ count Ω E := by
  let S : Similarity d := ⟨A.symm, 1, zero_lt_one, 0⟩
  have he : S.imageDomain Ω = orthogonalDomain A Ω := by
    ext x
    change (∃ y ∈ (Ω : Set (Point d)), S.homeomorph y = x) ↔ A x ∈ (Ω : Set (Point d))
    simp only [S, Similarity.homeomorph_apply, one_smul, add_zero, A.symm_apply_eq]
    simp
  rw [← he]
  exact count_image_le S Ω rfl hE

theorem count_orthogonal (A : Point d ≃ₗᵢ[ℝ] Point d) {E : ℝ} (hE : 0 < E) :
    count (orthogonalDomain A Ω) E = count Ω E := by
  refine le_antisymm (count_orthogonal_le Ω A hE) ?_
  have h := count_orthogonal_le (orthogonalDomain A Ω) A.symm hE
  have he : orthogonalDomain A.symm (orthogonalDomain A Ω) = Ω := by
    ext x
    change (A (A.symm x) ∈ (Ω : Set (Point d))) ↔ _
    rw [A.apply_symm_apply]
  rwa [he] at h

end HighDimensionalNeumannPolya.ComplexNeumann
