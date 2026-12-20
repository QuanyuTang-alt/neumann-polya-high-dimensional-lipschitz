module

public import HighDimensionalNeumannPolya.GridSourceRotation
public import HighDimensionalNeumannPolya.GridSourceSpectra

/-! Control all rotated gradient components by the unrotated vector's
Fourier power, without paying a dimension factor. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
namespace GridSource
variable (C : GridSource d)
variable (U : OrthogonalFrame d)

theorem rotate_r_repr (j : Fin d) :
    ∃ v : Point d, ‖v‖ = 1 ∧ (C.rotate U).r j =
      (fun x => ∑ k, (v k:ℂ)*C.r k x) ∘ (frameIsometry U).symm := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ j
  let A := frameIsometry U
  refine ⟨A.symm e, by rw [A.symm.norm_map]; exact (EuclideanSpace.basisFun _ _).norm_eq_one j,?_⟩
  funext x
  let z := spatialCutoffQ1 C.Ω C.f (A.symm x)
  have he : A z j = ⟪A.symm e,z⟫_ℝ := by
    rw [← A.inner_map_map (A.symm e) z,A.apply_symm_apply]
    exact (EuclideanSpace.basisFun_inner _ _ _ _).symm
  change (spatialCutoffQ1 (C.rotate U).Ω (C.rotate U).f x j:ℂ) =
    ∑ k, (A.symm e k:ℂ)*(z k:ℂ)
  rw [rotate_vector,he]
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,Complex.ofReal_sum,
    Complex.ofReal_mul,mul_comm]

theorem rotate_r_fourier (j : Fin d) (x : Point d) :
    ‖𝓕 ((C.rotate U).r j) (frameIsometry U x)‖^2 ≤ ∑ k, ‖𝓕 (C.r k) x‖^2 := by
  obtain ⟨v,hv,he⟩ := C.rotate_r_repr U j
  rw [he,Real.fourier_comp_linearIsometry,(frameIsometry U).symm_apply_apply]
  have hh : 𝓕 (fun y => ∑ k, (v k:ℂ)*C.r k y) x =
      ∑ k, (v k:ℂ)*𝓕 (C.r k) x := by
    change (∫ y, forwardPhase y x * ∑ k, (v k:ℂ)*C.r k y) = _
    simp_rw [Finset.mul_sum,mul_left_comm (forwardPhase _ x) (Complex.ofReal _)]
    rw [integral_finsetSum _ (fun k _ =>
      (integrable_forwardModulation (C.int_r k) x).const_mul (v k:ℂ))]
    simp_rw [integral_const_mul]
    rfl
  rw [hh]
  have h := norm_sum_le Finset.univ (fun k => (v k:ℂ)*𝓕 (C.r k) x)
  simp only [norm_mul,Complex.norm_real] at h
  have ht := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun k => ‖v k‖) (fun k => ‖𝓕 (C.r k) x‖)
  rw [← PiLp.norm_sq_eq_of_L2,hv,one_pow,Real.sqrt_one,one_mul] at ht
  exact (pow_le_pow_left₀ (norm_nonneg _) (h.trans ht) 2).trans_eq (Real.sq_sqrt
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem rotate_p_fourier (x : Point d) :
    ‖𝓕 (C.rotate U).p (frameIsometry U x)‖^2 ≤ C.mainSpectrum x := by
  rw [rotate_p,Real.fourier_comp_linearIsometry,(frameIsometry U).symm_apply_apply]
  exact C.p_le_main x

theorem rotate_q_fourier (x : Point d) :
    ‖𝓕 (C.rotate U).q (frameIsometry U x)‖^2 ≤ C.fullSpectrum x := by
  rw [rotate_q,Real.fourier_comp_linearIsometry,(frameIsometry U).symm_apply_apply]
  exact (le_add_of_nonneg_left (C.main_nonneg x)).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem rotate_r_full (j : Fin d) (x : Point d) :
    ‖𝓕 ((C.rotate U).r j) (frameIsometry U x)‖^2 ≤ C.fullSpectrum x :=
  (C.rotate_r_fourier U j x).trans (le_add_of_nonneg_left (add_nonneg (C.main_nonneg x)
    (sq_nonneg _)))

end GridSource
end HighDimensionalNeumannPolya
