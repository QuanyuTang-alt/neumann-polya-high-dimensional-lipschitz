module

public import HighDimensionalNeumannPolya.LocalFiniteNuclearBlock
public import HighDimensionalNeumannPolya.FinitePrincipalLogBoundary
public import HighDimensionalNeumannPolya.NuclearUpperEigenbasis

/-!
Eigenvectors of the actual transported finite block lift to eigenvectors
of the original family. At the real base, the compressed upper spectral
block has real spectrum strictly above the defining threshold.
-/

@[expose] public noncomputable section

open Module Module.End Set
open scoped InnerProductSpace Classical

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem fixedProjectionCompression_lift_eigenvector (P A : H →L[ℂ] H)
    (hP : P * P = P) (hc : A * P = P * A)
    {v : P.range} {μ : ℂ} (he : fixedProjectionCompression P A v = μ • v) :
    A (v : H) = μ • (v : H) := by
  have hv := idempotent_apply_range P hP v
  have hh := congrArg (fun T : H →L[ℂ] H => T (v : H)) hc
  change A (P (v : H)) = P (A (v : H)) at hh
  rw [hv] at hh
  have he' := congrArg (fun u : P.range => (u : H)) he
  change P (A (v : H)) = μ • (v : H) at he'
  exact hh.trans he'

omit [CompleteSpace H] in
theorem transportedOperator_lift_eigenvector (P Q A : H →L[ℂ] H)
    (hu : IsUnit (projectionTransport P Q)) {v : H} {μ : ℂ}
    (he : transportedOperator P Q A v = μ • v) :
    A (projectionTransport P Q v) = μ • projectionTransport P Q v := by
  let U := projectionTransport P Q
  have hh := congrArg U he
  have hid : U * transportedOperator P Q A = A * U := by
    change U * (Ring.inverse U * A * U) = A * U
    rw [← mul_assoc, ← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul]
  have hc := congrArg (fun T : H →L[ℂ] H => T v) hid
  change U (transportedOperator P Q A v) = A (U v) at hc
  rw [map_smul, hc] at hh
  exact hh

theorem fixedNuclearBlock_lift_eigenvector
    (A : ℂ → TraceOperator H H) (P : ℂ → H →L[ℂ] H)
    (z w : ℂ) [FiniteDimensional ℂ (P z).range]
    (hP : P z * P z = P z) (hQ : P w * P w = P w)
    (hc : (A w).operator * P w = P w * (A w).operator)
    (hu : IsUnit (projectionTransport (P z) (P w)))
    {v : (P z).range} {μ : ℂ} (hv : v ≠ 0)
    (he : (fixedNuclearBlock A P z w).operator v = μ • v) :
    ∃ u : H, u ≠ 0 ∧ (A w).operator u = μ • u := by
  let U := projectionTransport (P z) (P w)
  have hv' : (v : H) ≠ 0 := by
    intro hh
    exact hv (Subtype.ext hh)
  have hn : U (v : H) ≠ 0 := by
    intro hh
    exact hv' ((ContinuousLinearMap.isUnit_iff_bijective.mp hu).injective
      (hh.trans (map_zero U).symm))
  refine ⟨U (v : H), hn, ?_⟩
  apply transportedOperator_lift_eigenvector (P z) (P w) (A w).operator hu
  apply fixedProjectionCompression_lift_eigenvector (P z) _ hP
    (projectionTransport_conjugate_commutes (P z) (P w) (A w).operator hP hQ hc hu)
  exact he

theorem fixedNuclearBlock_eigenvalue_im_neg
    (A : ℂ → TraceOperator H H) (P : ℂ → H →L[ℂ] H)
    (z w : ℂ) [FiniteDimensional ℂ (P z).range]
    (hP : P z * P z = P z) (hQ : P w * P w = P w)
    (hc : (A w).operator * P w = P w * (A w).operator)
    (hu : IsUnit (projectionTransport (P z) (P w)))
    (hi : ∀ (μ : ℂ) (u : H), u ≠ 0 →
      (A w).operator u = μ • u → 0 < μ.re → μ.im < 0)
    (μ : Module.End.Eigenvalues (fixedNuclearBlock A P z w).operator.toLinearMap)
    (hre : 0 < μ.val.re) : μ.val.im < 0 := by
  obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector μ.property
  obtain ⟨u, hn, he⟩ := fixedNuclearBlock_lift_eigenvector A P z w hP hQ hc hu
    hv.2 (Module.End.HasEigenvector.apply_eq_smul hv)
  exact hi μ.val u hn he hre

theorem fixedProjectionCompression_upper_spectrum (A P : H →L[ℂ] H)
    [FiniteDimensional ℂ P.range] (hA : IsSelfAdjoint A) (Λ : ℝ)
    (hP : P * P = P) (hc : A * P = P * A)
    (hbase : P = (positiveSpectralSubspace (A - (Λ : ℂ) • 1)).starProjection) :
    ∀ μ ∈ spectrum ℂ (fixedProjectionCompression P A), Λ < μ.re ∧ μ.im = 0 := by
  intro μ hμ
  have hμ' : Module.End.HasEigenvalue (fixedProjectionCompression P A).toLinearMap μ := by
    apply Module.End.hasEigenvalue_iff_mem_spectrum.mpr
    rwa [ContinuousLinearMap.spectrum_eq] at hμ
  obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ'
  have he := fixedProjectionCompression_lift_eigenvector P A hP hc
    (Module.End.HasEigenvector.apply_eq_smul hv)
  have hn : (v : H) ≠ 0 := by
    intro hz
    exact hv.2 (Subtype.ext hz)
  have hm : μ ∈ spectrum ℂ A := by
    rw [ContinuousLinearMap.spectrum_eq]
    apply Module.End.HasEigenvalue.mem_spectrum
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (show Module.End.HasEigenvector A.toLinearMap μ (v : H) from
        ⟨Module.End.mem_eigenspace_iff.mpr he, hn⟩)
  have hreal : μ = (μ.re : ℂ) := IsSelfAdjoint.mem_spectrum_eq_re hA hm
  have him : μ.im = 0 := by rw [hreal, Complex.ofReal_im]
  have hmem : (v : H) ∈ positiveSpectralSubspace (A - (Λ : ℂ) • 1) := by
    have hR : P.range = positiveSpectralSubspace (A - (Λ : ℂ) • 1) := by
      rw [hbase, Submodule.range_starProjection]
    exact Eq.mp (congrArg (fun S : Submodule ℂ H => (v : H) ∈ S) hR) v.property
  have hp := isPositive_positiveSpectralSubspace (A - (Λ : ℂ) • 1)
    (selfAdjoint_real_shift A hA Λ) ⟨(v : H), hmem⟩
    (by intro hz; exact hn (congrArg Subtype.val hz))
  change 0 < (⟪(v : H), (A - (Λ : ℂ) • 1) (v : H)⟫_ℂ).re at hp
  simp only [sub_apply, smul_apply, one_apply_eq_self, he, inner_sub_right,
    inner_smul_right, Complex.sub_re, Complex.mul_re, him, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hp
  have hi : (⟪(v : H), (v : H)⟫_ℂ).re = ‖(v : H)‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) (v : H)
  rw [hi] at hp
  have hnorm : 0 < ‖(v : H)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hn)
  refine ⟨?_, him⟩
  have hh : 0 < (μ.re - Λ) * ‖(v : H)‖ ^ 2 := by nlinarith only [hp]
  exact sub_pos.mp ((mul_pos_iff_of_pos_right hnorm).mp hh)

end HighDimensionalNeumannPolya
