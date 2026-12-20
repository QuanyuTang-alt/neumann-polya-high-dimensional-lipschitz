module

public import HighDimensionalNeumannPolya.FixedFiniteBlockEigenvalues

/-!
Positive real scaling of genuine bounded operators preserves positive
resolvent units and the sign of eigenvalue imaginary parts. Scaling
a finite upper block by the inverse threshold puts its whole real
base spectrum strictly to the right of one.
-/

@[expose] public noncomputable section

open Module Module.End Set
open scoped Classical

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem positive_resolvents_real_smul (A : H →L[ℂ] H)
    (hA : ∀ r : ℝ, 0 < r → IsUnit (1 - (r⁻¹ : ℂ) • A)) {c : ℝ} (hc : 0 < c) :
    ∀ r : ℝ, 0 < r → IsUnit (1 - (r⁻¹ : ℂ) • ((c : ℂ) • A)) := by
  intro r hr
  have hh : IsUnit (1 - (((r / c : ℝ) : ℂ)⁻¹) • A) := hA (r / c) (div_pos hr hc)
  have he : (((r / c : ℝ) : ℂ)⁻¹) = (r⁻¹ : ℂ) * (c : ℂ) := by
    rw [Complex.ofReal_div, inv_div, div_eq_mul_inv, mul_comm]
  rw [he] at hh
  simpa only [smul_smul] using hh

omit [CompleteSpace H] in
theorem inverseScaled_eigenvector (A : H →L[ℂ] H) {Λ : ℝ} (hΛ : Λ ≠ 0)
    {μ : ℂ} {v : H} (he : ((Λ⁻¹ : ℂ) • A) v = μ • v) :
    A v = ((Λ : ℂ) * μ) • v := by
  have hh := congrArg (fun u : H => (Λ : ℂ) • u) he
  simpa only [smul_apply, smul_smul,
    mul_inv_cancel₀ (show (Λ : ℂ) ≠ 0 by exact_mod_cast hΛ), one_smul] using hh

omit [CompleteSpace H] in
theorem scaled_finite_eigenvalue_im_neg (A : H →L[ℂ] H) {Λ : ℝ} (hΛ : 0 < Λ)
    (hi : ∀ (μ : ℂ) (v : H), v ≠ 0 → A v = μ • v → 0 < μ.re → μ.im < 0)
    (μ : Module.End.Eigenvalues ((Λ⁻¹ : ℂ) • A).toLinearMap)
    (hre : 0 < μ.val.re) : μ.val.im < 0 := by
  obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector μ.property
  have he := inverseScaled_eigenvector A hΛ.ne'
    (Module.End.HasEigenvector.apply_eq_smul hv)
  have hh := hi ((Λ : ℂ) * μ.val) v hv.2 he
    (by simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using mul_pos hΛ hre)
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero] at hh
  nlinarith

theorem scaled_finite_spectrum_upper (A : H →L[ℂ] H) [FiniteDimensional ℂ H]
    {Λ : ℝ} (hΛ : 0 < Λ)
    (hA : ∀ μ ∈ spectrum ℂ A, Λ < μ.re ∧ μ.im = 0) :
    ∀ μ ∈ spectrum ℂ ((Λ⁻¹ : ℂ) • A), 1 < μ.re ∧ μ.im = 0 := by
  intro μ hμ
  have hμ' : Module.End.HasEigenvalue (((Λ⁻¹ : ℂ) • A).toLinearMap) μ := by
    apply Module.End.hasEigenvalue_iff_mem_spectrum.mpr
    rwa [ContinuousLinearMap.spectrum_eq] at hμ
  obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ'
  have he := inverseScaled_eigenvector A hΛ.ne'
    (Module.End.HasEigenvector.apply_eq_smul hv)
  have hm : (Λ : ℂ) * μ ∈ spectrum ℂ A := by
    rw [ContinuousLinearMap.spectrum_eq]
    apply Module.End.HasEigenvalue.mem_spectrum
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (show Module.End.HasEigenvector A.toLinearMap ((Λ : ℂ) * μ) v from
        ⟨Module.End.mem_eigenspace_iff.mpr he, hv.2⟩)
  have hh := hA _ hm
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero] at hh
  constructor
  · nlinarith [hh.1]
  · exact (mul_eq_zero.mp hh.2).resolve_left hΛ.ne'

theorem fixedNuclearBlock_positive_resolvents
    (A : ℂ → TraceOperator H H) (P : ℂ → H →L[ℂ] H)
    (z w : ℂ) [FiniteDimensional ℂ (P z).range]
    (hP : P z * P z = P z) (hQ : P w * P w = P w)
    (hc : (A w).operator * P w = P w * (A w).operator)
    (hu : IsUnit (projectionTransport (P z) (P w)))
    (hA : ∀ r : ℝ, 0 < r → IsUnit (1 - (r⁻¹ : ℂ) • (A w).operator)) :
    ∀ r : ℝ, 0 < r →
      IsUnit (1 - (r⁻¹ : ℂ) • (fixedNuclearBlock A P z w).operator) := by
  intro r hr
  have hs : ∀ s ∈ Icc (0 : ℝ) 1,
      IsUnit (1 - (s : ℂ) • ((r⁻¹ : ℂ) • (A w).operator)) :=
    fun _ hs => by
      simpa only [Complex.ofReal_inv] using
        resolvent_segment_isUnit_of_positive_resolvents _
          (positive_resolvents_real_smul (A w).operator hA (inv_pos.mpr hr)) hs.1
  simpa only [Complex.ofReal_one, one_smul] using
    fixedNuclearBlock_log_segment A P z w hP hQ hc hu r hs 1 ⟨by norm_num, le_rfl⟩

end HighDimensionalNeumannPolya
