module

public import HighDimensionalNeumannPolya.FiniteCompressedSignedPair
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Ring.Units

/-!
The actual total ring inverse is Borel measurable, including its zero
value at singular parameters. Thus the real compressed signed traces
are measurable. Their uniform bounds give density integrability.
-/

@[expose] public noncomputable section

open Set MeasureTheory

namespace HighDimensionalNeumannPolya

theorem measurable_banach_ringInverse {R : Type*} [NormedRing R]
    [HasSummableGeomSeries R] [MeasurableSpace R] [BorelSpace R] :
    Measurable (Ring.inverse : R → R) := by
  classical
  let S : Set R := {x | IsUnit x}
  have hc : ContinuousOn (Ring.inverse : R → R) S := by
    rintro x ⟨u, rfl⟩
    exact (NormedRing.inverse_continuousAt u).continuousWithinAt
  have hm := hc.measurable_piecewise
    (continuousOn_const : ContinuousOn (fun _ : R => (0 : R)) Sᶜ)
    Units.isOpen.measurableSet
  have he : S.piecewise Ring.inverse (fun _ => 0) = (Ring.inverse : R → R) := by
    funext x
    by_cases hx : IsUnit x
    · exact piecewise_eq_of_mem S _ _ hx
    · rw [piecewise_eq_of_notMem S _ _ hx, Ring.inverse_non_unit x hx]
  exact he ▸ hm

variable {P H K : Type*} [MeasurableSpace P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem measurable_compressedResolvent
    {A : P → H →L[ℂ] H} (hA : Measurable A) (C : K →L[ℂ] H) :
    Measurable (fun p => compressedResolvent (A p) C) := by
  have hi := measurable_banach_ringInverse.comp hA
  exact (show Continuous (fun B : H →L[ℂ] H => C.adjoint.comp (B.comp C)) by
    fun_prop).measurable.comp hi

theorem measurable_signedDampedResolvent [FiniteDimensional ℂ K]
    {L : P → K →L[ℂ] K} (hL : Measurable L) (a σ : ℝ) :
    Measurable (fun p => signedDampedResolvent (L p) a σ) := by
  have hd : Measurable (fun p => signedDampedDenominator (L p) a σ) :=
    (show Continuous (fun B : K →L[ℂ] K => signedDampedDenominator B a σ) by
      unfold signedDampedDenominator
      fun_prop).measurable.comp hL
  have hi := measurable_banach_ringInverse.comp hd
  exact (hL.mul hi).const_smul (a : ℂ)

theorem measurable_signedCompressedTrace [FiniteDimensional ℂ K]
    {A : P → H →L[ℂ] H} (hA : Measurable A) (C : K →L[ℂ] H) (a σ : ℝ) :
    Measurable (fun p => operatorTrace
      (signedDampedResolvent (compressedResolvent (A p) C) a σ)) :=
  (finiteOperatorTrace (H := K)).measurable.comp
    (measurable_signedDampedResolvent (measurable_compressedResolvent hA C) a σ)

theorem integrable_density_signedCompressedTrace [FiniteDimensional ℂ K]
    (μ : Measure P) {A : P → H →L[ℂ] H}
    (hA : Measurable A) (hreal : ∀ p, IsSelfAdjoint (A p))
    (C : K →L[ℂ] H) {ρ : P → ℂ} (hρ : Integrable ρ μ)
    {a σ : ℝ} (ha : 0 ≤ a) (hσ : |σ| = 1) :
    Integrable (fun p => ρ p * operatorTrace
      (signedDampedResolvent (compressedResolvent (A p) C) a σ)) μ := by
  have hm := measurable_signedCompressedTrace hA C a σ
  apply (hρ.norm.mul_const (2 * (Module.finrank ℂ K : ℝ))).mono'
    (hρ.aestronglyMeasurable.mul hm.stronglyMeasurable.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun p => by
    have hb := (norm_finiteOperatorTrace_le _).trans (mul_le_mul_of_nonneg_left
      (signedDampedResolvent_selfAdjoint_norm_le_two
        (compressedResolvent_selfAdjoint (hreal p) C) ha hσ) (Nat.cast_nonneg _))
    simpa only [Pi.mul_apply, norm_mul, mul_comm (2 : ℝ)] using
      mul_le_mul_of_nonneg_left hb (norm_nonneg (ρ p))

variable {H₂ K₂ : Type*}
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
  [FiniteDimensional ℂ K] [FiniteDimensional ℂ K₂]

theorem measurable_signedCompressedPairTrace
    {A : P → H →L[ℂ] H} {A₂ : P → H₂ →L[ℂ] H₂}
    (hA : Measurable A) (hA₂ : Measurable A₂)
    (C : K →L[ℂ] H) (C₂ : K₂ →L[ℂ] H₂) (U : K₂ →L[ℂ] K) (a σ τ : ℝ) :
    Measurable (fun p => operatorTrace
      ((signedDampedResolvent (compressedResolvent (A p) C) a σ).comp
        (U.comp ((signedDampedResolvent (compressedResolvent (A₂ p) C₂) a τ).comp
          U.adjoint)))) := by
  have h₁ := measurable_signedDampedResolvent (measurable_compressedResolvent hA C) a σ
  have h₂ := measurable_signedDampedResolvent (measurable_compressedResolvent hA₂ C₂) a τ
  exact (show Continuous (fun B : (K →L[ℂ] K) × (K₂ →L[ℂ] K₂) =>
    finiteOperatorTrace (B.1.comp (U.comp (B.2.comp U.adjoint)))) by
      fun_prop).measurable.comp (h₁.prodMk h₂)

theorem integrable_density_signedCompressedPairTrace
    (μ : Measure P) {A : P → H →L[ℂ] H} {A₂ : P → H₂ →L[ℂ] H₂}
    (hA : Measurable A) (hA₂ : Measurable A₂)
    (hreal : ∀ p, IsSelfAdjoint (A p)) (hreal₂ : ∀ p, IsSelfAdjoint (A₂ p))
    (C : K →L[ℂ] H) (C₂ : K₂ →L[ℂ] H₂) (U : K₂ →L[ℂ] K)
    {ρ : P → ℂ} (hρ : Integrable ρ μ)
    {a σ τ : ℝ} (ha : 0 ≤ a) (hσ : |σ| = 1) (hτ : |τ| = 1) :
    Integrable (fun p => ρ p * operatorTrace
      ((signedDampedResolvent (compressedResolvent (A p) C) a σ).comp
        (U.comp ((signedDampedResolvent (compressedResolvent (A₂ p) C₂) a τ).comp
          U.adjoint)))) μ := by
  have hm := measurable_signedCompressedPairTrace hA hA₂ C C₂ U a σ τ
  apply (hρ.norm.mul_const (4 * (Module.finrank ℂ K : ℝ) * ‖U‖ ^ 2)).mono'
    (hρ.aestronglyMeasurable.mul hm.stronglyMeasurable.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun p => by
    have h₁ := signedDampedResolvent_selfAdjoint_norm_le_two
      (compressedResolvent_selfAdjoint (hreal p) C) ha hσ
    have h₂ := signedDampedResolvent_selfAdjoint_norm_le_two
      (compressedResolvent_selfAdjoint (hreal₂ p) C₂) ha hτ
    have hb := norm_finiteOperatorTrace_pair_le
      (signedDampedResolvent (compressedResolvent (A p) C) a σ)
      (signedDampedResolvent (compressedResolvent (A₂ p) C₂) a τ) U
    have hbound : ‖operatorTrace
        ((signedDampedResolvent (compressedResolvent (A p) C) a σ).comp
          (U.comp ((signedDampedResolvent (compressedResolvent (A₂ p) C₂) a τ).comp
            U.adjoint)))‖ ≤ 4 * (Module.finrank ℂ K : ℝ) * ‖U‖ ^ 2 := by
      apply hb.trans
      have hprod := mul_le_mul h₁ h₂ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
      have hn := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg (Module.finrank ℂ K))
      have hh := mul_le_mul_of_nonneg_right hn (sq_nonneg ‖U‖)
      nlinarith only [hh]
    simpa only [Pi.mul_apply, norm_mul] using
      mul_le_mul_of_nonneg_left hbound (norm_nonneg (ρ p))

end HighDimensionalNeumannPolya
