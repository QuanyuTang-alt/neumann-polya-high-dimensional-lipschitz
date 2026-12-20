module

public import HighDimensionalNeumannPolya.RealCircleProjection
public import HighDimensionalNeumannPolya.OriginalSignedTraceLog

/-!
Removing the actual upper spectral projection removes every spectral
value at or above a regular positive threshold. The complementary
operator therefore has all units on the scaled logarithm segment.
-/

@[expose] public noncomputable section

open Set

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def upperSpectralComplement (A : TraceOperator H H) (Λ : ℝ) : TraceOperator H H :=
  TraceOperator.compLeft
    (1 - (positiveSpectralSubspace (A.operator - (Λ : ℂ) • 1)).starProjection) A

@[simp] theorem upperSpectralComplement_operator (A : TraceOperator H H) (Λ : ℝ) :
    (upperSpectralComplement A Λ).operator =
      (1 - (positiveSpectralSubspace (A.operator - (Λ : ℂ) • 1)).starProjection) *
        A.operator := rfl

theorem upperProjection_commutes (A : H →L[ℂ] H)
    (hc : IsCompactOperator A) (hA : IsSelfAdjoint A) (Λ : ℝ) :
    A * (positiveSpectralSubspace (A - (Λ : ℂ) • 1)).starProjection =
      (positiveSpectralSubspace (A - (Λ : ℂ) • 1)).starProjection * A := by
  let P := (positiveSpectralSubspace (A - (Λ : ℂ) • 1)).starProjection
  apply compactSelfAdjoint_operator_ext A hc hA
  intro μ v hev
  by_cases hv : v = 0
  · simp only [hv, map_zero]
  have hspec := operatorEigenvector_mem_spectrum A μ v hv hev
  have hre : μ = (μ.re : ℂ) :=
    IsSelfAdjoint.mem_spectrum_eq_re (A := H →L[ℂ] H) hA hspec
  have hev' : A v = (μ.re : ℂ) • v := hre ▸ hev
  change A (P v) = P (A v)
  by_cases hi : Λ < μ.re
  · have hp : P v = v := Submodule.starProjection_eq_self_iff.mpr
      (positiveThresholdSpectralSubspace_eigenvector_mem A hA hi hev')
    rw [hp, hev, map_smul, hp]
  · have hp : P v = 0 :=
      (positiveSpectralSubspace (A - (Λ : ℂ) • 1)).starProjection_apply_eq_zero_iff.mpr
      (positiveThresholdSpectralSubspace_eigenvector_orthogonal A hA (le_of_not_gt hi) hev')
    rw [hp, map_zero, hev, map_smul, hp, smul_zero]

theorem upperSpectralComplement_selfAdjoint (A : TraceOperator H H)
    (hA : IsSelfAdjoint A.operator) (Λ : ℝ) :
    IsSelfAdjoint (upperSpectralComplement A Λ).operator := by
  let P := (positiveSpectralSubspace (A.operator - (Λ : ℂ) • 1)).starProjection
  have hP : IsSelfAdjoint P := isSelfAdjoint_starProjection _
  have hc := upperProjection_commutes A.operator A.traceClass.isCompactOperator hA Λ
  apply ((IsSelfAdjoint.one _).sub hP).commute_iff hA |>.mp
  change (1 - P) * A.operator = A.operator * (1 - P)
  simp only [sub_mul, one_mul, mul_sub, mul_one]
  rw [hc]

theorem upperSpectralComplement_not_mem_spectrum (A : TraceOperator H H)
    (hA : IsSelfAdjoint A.operator) {Λ : ℝ} (hΛ : 0 < Λ)
    (hreg : (Λ : ℂ) ∉ spectrum ℂ A.operator)
    {μ : ℝ} (hμ : Λ ≤ μ) :
    (μ : ℂ) ∉ spectrum ℂ (upperSpectralComplement A Λ).operator := by
  let P := (positiveSpectralSubspace (A.operator - (Λ : ℂ) • 1)).starProjection
  have hμ₀ : (μ : ℂ) ≠ 0 := by exact_mod_cast (hΛ.trans_le hμ).ne'
  intro hspec
  obtain ⟨v, hve, hv⟩ :=
    (((upperSpectralComplement A Λ).traceClass.hasEigenvalue_iff_mem_spectrum hμ₀).mpr
      hspec).exists_hasEigenvector
  have hev : ((1 - P) * A.operator) v = (μ : ℂ) • v :=
    Module.End.mem_eigenspace_iff.mp hve
  have hid : P * P = P :=
    (positiveSpectralSubspace (A.operator - (Λ : ℂ) • 1)).isIdempotentElem_starProjection
  have hPC : P * ((1 - P) * A.operator) = 0 := by
    rw [← mul_assoc, mul_sub, mul_one, hid, sub_self, zero_mul]
  have hp : P v = 0 := by
    have he := congrArg (fun T : H →L[ℂ] H => T v) hPC
    change P (((1 - P) * A.operator) v) = 0 at he
    rw [hev, map_smul] at he
    exact (smul_eq_zero.mp he).resolve_left hμ₀
  have hc := upperProjection_commutes A.operator A.traceClass.isCompactOperator hA Λ
  have hpa : P (A.operator v) = 0 := by
    have he := congrArg (fun T : H →L[ℂ] H => T v) hc
    change A.operator (P v) = P (A.operator v) at he
    rw [hp, map_zero] at he
    exact he.symm
  have hAv : A.operator v = (μ : ℂ) • v := by
    simpa only [mul_apply_eq_comp, sub_apply, one_apply_eq_self, hpa, sub_zero] using hev
  rcases eq_or_lt_of_le hμ with heq | hlt
  · exact hreg (heq ▸ operatorEigenvector_mem_spectrum A.operator (μ : ℂ) v hv hAv)
  · have hmem := positiveThresholdSpectralSubspace_eigenvector_mem A.operator hA hlt hAv
    have hpv : P v = v := Submodule.starProjection_eq_self_iff.mpr hmem
    exact hv (hpv.symm.trans hp)

theorem upperSpectralComplement_log_segment (A : TraceOperator H H)
    (hA : IsSelfAdjoint A.operator) {Λ : ℝ} (hΛ : 0 < Λ)
    (hreg : (Λ : ℂ) ∉ spectrum ℂ A.operator) :
    ∀ s ∈ Icc (0 : ℝ) 1, IsUnit
      (1 - (s : ℂ) • ((Λ⁻¹ : ℂ) • (upperSpectralComplement A Λ).operator)) := by
  intro s hs
  by_cases hs0 : s = 0
  · simp only [hs0, Complex.ofReal_zero, zero_smul, sub_zero, isUnit_one]
  have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
  have hr : Λ ≤ Λ / s := (le_div_iff₀ hspos).mpr
    (mul_le_of_le_one_right hΛ.le hs.2)
  have hr₀ : ((Λ / s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hΛ.trans_le hr).ne'
  have hu := spectrum.notMem_iff.mp
    (upperSpectralComplement_not_mem_spectrum A hA hΛ hreg hr)
  have he : (1 - (s : ℂ) • ((Λ⁻¹ : ℂ) • (upperSpectralComplement A Λ).operator)) =
      ((Λ / s : ℝ) : ℂ)⁻¹ •
        (algebraMap ℂ (H →L[ℂ] H) ((Λ / s : ℝ) : ℂ) -
          (upperSpectralComplement A Λ).operator) := by
    simp only [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul]
    rw [inv_mul_cancel₀ hr₀, one_smul, Complex.ofReal_div, inv_div, div_eq_mul_inv]
  rw [he]
  rw [Algebra.smul_def]
  exact ((isUnit_iff_ne_zero.mpr (inv_ne_zero hr₀)).map
    (algebraMap ℂ (H →L[ℂ] H))).mul hu

end HighDimensionalNeumannPolya
