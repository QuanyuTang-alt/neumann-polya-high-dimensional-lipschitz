module

public import HighDimensionalNeumannPolya.FiniteTriangularBasis

/-!
Dimension induction along an eigenline constructs an orthonormal basis
whose diagonal for the square is the square of the characteristic
roots, with their full algebraic multiplicities.
-/

@[expose] public noncomputable section

open Module Polynomial
open scoped InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]

omit [CompleteSpace H] in
theorem finiteScalar_charpoly (z : ℂ) :
    (z • (1 : H →L[ℂ] H)).toLinearMap.charpoly =
      (X - C z) ^ finrank ℂ H := by
  classical
  let b := stdOrthonormalBasis ℂ H
  have hm : LinearMap.toMatrix b.toBasis b.toBasis
      (z • (1 : H →L[ℂ] H)).toLinearMap = Matrix.diagonal (fun _ => z) := by
    simp [Matrix.smul_one_eq_diagonal]
  rw [← LinearMap.charpoly_toMatrix _ b.toBasis, hm, Matrix.charpoly_diagonal]
  simp

theorem finite_exists_square_diagonal_basis (A : H →L[ℂ] H) :
    ∃ (n : ℕ) (b : OrthonormalBasis (Fin n) ℂ H) (z : Fin n → ℂ),
      A.toLinearMap.charpoly = ∏ i, (X - C (z i)) ∧
        ∀ i, ⟪b i, (A ^ 2) (b i)⟫_ℂ = (z i) ^ 2 := by
  classical
  suffices ∀ n, finrank ℂ H = n →
      ∃ (m : ℕ) (b : OrthonormalBasis (Fin m) ℂ H) (z : Fin m → ℂ),
        A.toLinearMap.charpoly = ∏ i, (X - C (z i)) ∧
          ∀ i, ⟪b i, (A ^ 2) (b i)⟫_ℂ = (z i) ^ 2 from this _ rfl
  intro n hn
  induction n using Nat.strong_induction_on generalizing H with
  | ind n ih =>
    rcases n with _ | n
    · have hsub : Subsingleton H := (finrank_zero_iff).mp hn
      let b := (stdOrthonormalBasis ℂ H).reindex (finCongr hn)
      refine ⟨0, b, Fin.elim0, ?_, fun i => Fin.elim0 i⟩
      have hA : A = 0 := by ext v; exact hsub.elim _ _
      simp [hA, LinearMap.charpoly_zero, hn]
    · have : Nontrivial H := finrank_pos_iff.mp (by rw [hn]; exact Nat.zero_lt_succ n)
      obtain ⟨eig, heig⟩ := Module.End.exists_eigenvalue A.toLinearMap
      obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
      let S : Submodule ℂ H := ℂ ∙ v
      have hSdim : finrank ℂ S = 1 := finrank_span_singleton hv.2
      have hscalar : ∀ w ∈ S, A w = eig • w := by
        intro w hw
        obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.mp hw
        have hav : A v = eig • v := hv.apply_eq_smul
        rw [map_smul, hav, smul_smul, smul_smul]
        rw [mul_comm z eig]
      have hS : ∀ w ∈ S, A w ∈ S := fun w hw => by
        rw [hscalar w hw]
        exact S.smul_mem eig hw
      let D := finiteOrthogonalCompression A Sᗮ
      have hdim : finrank ℂ Sᗮ < n + 1 := by
        have hadd := S.finrank_add_finrank_orthogonal
        omega
      obtain ⟨m, c, μ, hcpD, hdiagD⟩ := ih (finrank ℂ Sᗮ) hdim D rfl
      let b₀ := (stdOrthonormalBasis ℂ S).reindex (finCongr hSdim)
      let e := S.orthogonalDecomposition.symm
      let b := (b₀.prod c).map e
      let ν : Fin 1 ⊕ Fin m → ℂ := Sum.elim (fun _ => eig) μ
      have hcomp : finiteOrthogonalCompression A S = eig • 1 := by
        apply ContinuousLinearMap.ext
        intro w
        apply Subtype.ext
        simp [finiteOrthogonalCompression, hscalar w w.property]
      have hcp : A.toLinearMap.charpoly = ∏ i, (X - C (ν i)) := by
        rw [finiteInvariant_charpoly_factor A S hS, hcomp, finiteScalar_charpoly,
          hSdim, pow_one, hcpD, Fintype.prod_sum_type]
        simp [ν]
      have hd : ∀ i, ⟪b i, (A ^ 2) (b i)⟫_ℂ = (ν i) ^ 2 := by
        intro i
        cases i with
        | inl i =>
          have hb : b (.inl i) = (b₀ i : H) := by
            simp [b, e, OrthonormalBasis.prod_apply,
              Submodule.orthogonalDecomposition_symm_apply]
          rw [hb]
          have hv2 : (A ^ 2) (b₀ i : H) = eig ^ 2 • (b₀ i : H) := by
            change A (A (b₀ i)) = _
            rw [hscalar _ (b₀ i).property, map_smul, hscalar _ (b₀ i).property,
              smul_smul, pow_two]
          rw [hv2, inner_smul_right]
          have hbNorm : ‖(b₀ i : H)‖ = 1 := b₀.norm_eq_one i
          simp [ν, hbNorm]
        | inr i =>
          have hb : b (.inr i) = (c i : H) := by
            simp [b, e, OrthonormalBasis.prod_apply,
              Submodule.orthogonalDecomposition_symm_apply]
          rw [hb]
          have hc := congrArg (fun T : Sᗮ →L[ℂ] Sᗮ =>
            ⟪c i, T (c i)⟫_ℂ) (finiteInvariant_compression_square A S hS)
          change ⟪c i, Sᗮ.orthogonalProjectionOnto ((A ^ 2) (c i))⟫_ℂ =
            ⟪c i, (D ^ 2) (c i)⟫_ℂ at hc
          rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] at hc
          exact hc.trans (hdiagD i)
      let f := Fintype.equivFin (Fin 1 ⊕ Fin m)
      refine ⟨Fintype.card (Fin 1 ⊕ Fin m), b.reindex f, ν ∘ f.symm, ?_, ?_⟩
      · exact hcp.trans (f.symm.prod_comp (fun i => X - C (ν i))).symm
      · intro i
        simpa only [OrthonormalBasis.reindex_apply, Function.comp_apply] using hd (f.symm i)

end HighDimensionalNeumannPolya
