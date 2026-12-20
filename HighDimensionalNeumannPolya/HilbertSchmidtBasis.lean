module

public import HighDimensionalNeumannPolya.HilbertSchmidt

/-!
Hilbert-basis formulas and adjoint invariance of the intrinsic extended
squared Hilbert--Schmidt norm. No separability assumption is needed.
-/

@[expose] public noncomputable section

open scoped ENNReal InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya

variable {H K L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

theorem hilbertBasis_hasSum_norm_inner_sq {ι : Type*} (b : HilbertBasis ι ℂ H)
    (x : H) : HasSum (fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h := Complex.hasSum_re (b.hasSum_inner_mul_inner x x)
  have hi (i : ι) : (⟪x, b i⟫_ℂ * ⟪b i, x⟫_ℂ).re =
      ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
    rw [← inner_conj_symm, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hn : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 :=
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  simpa only [hi, hn] using h

theorem hilbertBasis_tsum_ofReal_norm_inner_sq {ι : Type*}
    (b : HilbertBasis ι ℂ H) (x : H) :
    ∑' i, ENNReal.ofReal (‖⟪b i, x⟫_ℂ‖ ^ 2) =
      ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _)
    (hilbertBasis_hasSum_norm_inner_sq b x).summable,
    (hilbertBasis_hasSum_norm_inner_sq b x).tsum_eq]

theorem orthonormal_finset_sum_le_hilbertSchmidtSq {ι : Type*}
    (A : H →L[ℂ] K) (e : ι → H) (he : Orthonormal ℂ e) (s : Finset ι) :
    ENNReal.ofReal (∑ i ∈ s, ‖A (e i)‖ ^ 2) ≤ hilbertSchmidtSq A := by
  classical
  let r := (Fintype.equivFin s).symm
  have hr : Function.Injective (fun i => ((r i : s) : ι)) :=
    Subtype.val_injective.comp r.injective
  have h := finite_sum_le_hilbertSchmidtSq A
    (fun i => e (r i)) (he.comp _ hr)
  have hs : (∑ i : Fin (Fintype.card s), ‖A (e (r i))‖ ^ 2) =
      ∑ i ∈ s, ‖A (e i)‖ ^ 2 := by
    calc
      _ = ∑ i : s, ‖A (e i)‖ ^ 2 :=
        Fintype.sum_equiv r _ _ (fun _ => rfl)
      _ = _ := by
        rw [Finset.univ_eq_attach]
        exact Finset.sum_attach s (fun i => ‖A (e i)‖ ^ 2)
  rwa [hs] at h

theorem hilbertBasis_tsum_le_hilbertSchmidtSq {ι : Type*}
    (A : H →L[ℂ] K) (b : HilbertBasis ι ℂ H) :
    ∑' i, ENNReal.ofReal (‖A (b i)‖ ^ 2) ≤ hilbertSchmidtSq A := by
  rw [tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  exact orthonormal_finset_sum_le_hilbertSchmidtSq A b b.orthonormal s

section Adjoint

variable [CompleteSpace H] [CompleteSpace K]

theorem finite_sum_le_adjoint_hilbertBasis_tsum {ι : Type*}
    (A : H →L[ℂ] K) (b : HilbertBasis ι ℂ K)
    {n : ℕ} (e : Fin n → H) (he : Orthonormal ℂ e) :
    ENNReal.ofReal (∑ i : Fin n, ‖A (e i)‖ ^ 2) ≤
      ∑' j, ENNReal.ofReal (‖A.adjoint (b j)‖ ^ 2) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  have hp (i : Fin n) : ENNReal.ofReal (‖A (e i)‖ ^ 2) =
      ∑' j, ENNReal.ofReal (‖⟪b j, A (e i)⟫_ℂ‖ ^ 2) :=
    (hilbertBasis_tsum_ofReal_norm_inner_sq b (A (e i))).symm
  simp_rw [hp]
  rw [← tsum_fintype (L := SummationFilter.unconditional (Fin n)), tsum_comm]
  apply tsum_le_tsum
  intro j
  change (∑' i : Fin n, ENNReal.ofReal (‖⟪b j, A (e i)⟫_ℂ‖ ^ 2)) ≤
    ENNReal.ofReal (‖A.adjoint (b j)‖ ^ 2)
  rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hi (i : Fin n) : ‖⟪b j, A (e i)⟫_ℂ‖ = ‖⟪e i, A.adjoint (b j)⟫_ℂ‖ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, norm_inner_symm]
  simp_rw [hi]
  exact he.sum_inner_products_le _

theorem hilbertSchmidtSq_le_adjoint_hilbertBasis_tsum {ι : Type*}
    (A : H →L[ℂ] K) (b : HilbertBasis ι ℂ K) :
    hilbertSchmidtSq A ≤ ∑' j, ENNReal.ofReal (‖A.adjoint (b j)‖ ^ 2) := by
  apply iSup_le
  intro n
  apply iSup_le
  intro e
  apply iSup_le
  intro he
  exact finite_sum_le_adjoint_hilbertBasis_tsum A b e he

theorem hilbertSchmidtSq_le_adjoint (A : H →L[ℂ] K) :
    hilbertSchmidtSq A ≤ hilbertSchmidtSq A.adjoint := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ K
  exact (hilbertSchmidtSq_le_adjoint_hilbertBasis_tsum A b).trans
    (hilbertBasis_tsum_le_hilbertSchmidtSq A.adjoint b)

theorem hilbertSchmidtSq_adjoint (A : H →L[ℂ] K) :
    hilbertSchmidtSq A.adjoint = hilbertSchmidtSq A := by
  apply le_antisymm
  · simpa only [ContinuousLinearMap.adjoint_adjoint] using
      hilbertSchmidtSq_le_adjoint A.adjoint
  · exact hilbertSchmidtSq_le_adjoint A

theorem hilbertSchmidtSq_eq_hilbertBasis_tsum {ι : Type*}
    (A : H →L[ℂ] K) (b : HilbertBasis ι ℂ H) :
    hilbertSchmidtSq A = ∑' i, ENNReal.ofReal (‖A (b i)‖ ^ 2) := by
  apply le_antisymm
  · rw [← hilbertSchmidtSq_adjoint A]
    simpa only [ContinuousLinearMap.adjoint_adjoint] using
      hilbertSchmidtSq_le_adjoint_hilbertBasis_tsum A.adjoint b
  · exact hilbertBasis_tsum_le_hilbertSchmidtSq A b

variable [CompleteSpace L]

theorem hilbertSchmidtSq_comp_right_le (A : K →L[ℂ] L) (B : H →L[ℂ] K) :
    hilbertSchmidtSq (A.comp B) ≤ ENNReal.ofReal (‖B‖ ^ 2) * hilbertSchmidtSq A := by
  rw [← hilbertSchmidtSq_adjoint (A.comp B), ContinuousLinearMap.adjoint_comp]
  simpa only [ContinuousLinearMap.adjoint.norm_map, hilbertSchmidtSq_adjoint] using
    hilbertSchmidtSq_comp_le B.adjoint A.adjoint

end Adjoint

end HighDimensionalNeumannPolya
