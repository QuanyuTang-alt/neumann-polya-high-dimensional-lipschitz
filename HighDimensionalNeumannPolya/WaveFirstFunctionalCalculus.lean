module

public import HighDimensionalNeumannPolya.WaveLinearTrace

/-!
Functional-calculus identification of the first scalar Taylor integral
and the exact compressed trace expansion for its second Taylor integral.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace

namespace HighDimensionalNeumannPolya

def scalarWaveTaylorFirst (u : ℝ) (z : ℂ) : ℂ :=
  ∫ r in (0 : ℝ)..1, scalarWave (r * u) z * z

def scalarFourierFirst (w : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ u, w u • scalarWaveTaylorFirst u z

theorem scalarWaveTaylorFirst_continuous :
    Continuous (fun p : ℝ × ℂ => scalarWaveTaylorFirst p.1 p.2) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold scalarWave
  fun_prop

theorem scalarWaveTaylorFirst_norm_le {z : ℂ} (hz : z.im = 0) (u : ℝ) :
    ‖scalarWaveTaylorFirst u z‖ ≤ ‖z‖ := by
  simpa only [scalarWaveTaylorFirst, sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (fun r _ => by
        rw [norm_mul, scalarWave_norm_of_im_zero hz, one_mul])

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section Nontrivial

variable [Nontrivial H]

theorem scalarWaveTaylorFirst_cfc {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (u : ℝ) :
    cfc (scalarWaveTaylorFirst u) A = waveTaylorFirst A u := by
  let : IsStarNormal A := hA.isStarNormal
  have hc : Continuous (fun p : ℝ × ℂ => scalarWave (p.1 * u) p.2 * p.2) :=
    (scalarWave_continuous.comp
      ((continuous_fst.mul continuous_const).prodMk continuous_snd)).mul continuous_snd
  have hb : ∀ᵐ r : ℝ ∂(volume.restrict (Ioc (0 : ℝ) 1)),
      ∀ z ∈ spectrum ℂ A, ‖scalarWave (r * u) z * z‖ ≤ ‖A‖ :=
    Filter.Eventually.of_forall fun r z hz => by
      rw [norm_mul, scalarWave_norm_of_im_zero (hA.im_eq_zero_of_mem_spectrum hz), one_mul]
      exact spectrum.norm_le_norm_of_mem hz
  have hi : IntegrableOn (fun _ : ℝ => ‖A‖) (Ioc (0 : ℝ) 1) volume :=
    continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  unfold scalarWaveTaylorFirst waveTaylorFirst
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [cfc_setIntegral measurableSet_Ioc _ _ A hc.continuousOn hb hi.hasFiniteIntegral
    hA.isStarNormal]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun r => by
    dsimp only
    have hw : Continuous (scalarWave (r * u)) :=
      scalarWave_continuous.comp (continuous_const.prodMk continuous_id)
    rw [cfc_mul (scalarWave (r * u)) (fun z : ℂ => z) A hw.continuousOn
      continuous_id.continuousOn, scalarWave_cfc hA, cfc_id' ℂ A hA.isStarNormal]

theorem operatorFourierFirst_eq_cfc_nontrivial {w : ℝ → ℂ} (hw : Integrable w)
    (hwc : Continuous w) {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    operatorFourierFirst w A = cfc (scalarFourierFirst w) A := by
  let : IsStarNormal A := hA.isStarNormal
  have hc : Continuous (fun p : ℝ × ℂ => w p.1 • scalarWaveTaylorFirst p.1 p.2) :=
    (hwc.comp continuous_fst).smul scalarWaveTaylorFirst_continuous
  have hb : ∀ᵐ u : ℝ, ∀ z ∈ spectrum ℂ A,
      ‖w u • scalarWaveTaylorFirst u z‖ ≤ ‖w u‖ * ‖A‖ :=
    Filter.Eventually.of_forall fun u z hz => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left
        ((scalarWaveTaylorFirst_norm_le (hA.im_eq_zero_of_mem_spectrum hz) u).trans
          (spectrum.norm_le_norm_of_mem hz)) (norm_nonneg _)
  unfold operatorFourierFirst scalarFourierFirst
  rw [cfc_integral _ _ A hc.continuousOn hb (hw.norm.mul_const _).hasFiniteIntegral
    hA.isStarNormal]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    dsimp only
    rw [cfc_smul (w u) (scalarWaveTaylorFirst u) A
      (scalarWaveTaylorFirst_continuous.comp
        (continuous_const.prodMk continuous_id)).continuousOn,
      scalarWaveTaylorFirst_cfc hA]

end Nontrivial

theorem operatorFourierFirst_eq_cfc {w : ℝ → ℂ} (hw : Integrable w) (hwc : Continuous w)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    operatorFourierFirst w A = cfc (scalarFourierFirst w) A := by
  by_cases hH : Subsingleton H
  · let := hH
    exact Subsingleton.elim _ _
  · let : Nontrivial H := not_subsingleton_iff_nontrivial.mp hH
    exact operatorFourierFirst_eq_cfc_nontrivial hw hwc hA

variable [SeparableSpace H]

theorem operatorTrace_compressedCfcFourierLinear {w : ℝ → ℂ} (hw : Integrable w)
    (hwc : Continuous w) {A E J : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hJ : IsSelfAdjoint J) (hJJ : J * J = J) (hAJ : IsHilbertSchmidt (A * J))
    (hE : IsHilbertSchmidt E) (hC : IsHilbertSchmidt (A * J - J * A)) :
    operatorTrace (J * operatorFourierLinear w A E * J) =
      operatorTrace (J * cfc (scalarFourierFirst w) A * E * J) +
        operatorTrace (weightedWaveCorrection w A E J hC hE).operator := by
  rw [← operatorFourierFirst_eq_cfc hw hwc hA]
  exact operatorTrace_compressedFourierLinear hw hA hJ hJJ hAJ hE hC

theorem cfcFourierTest_compressed_isTraceClass {w : ℝ → ℂ} (hw : Integrable w)
    (hwc : Continuous w) {A E J : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hSAE : IsSelfAdjoint E) (hJ : IsSelfAdjoint J)
    (hAJ : IsHilbertSchmidt (A * J)) (hE : IsHilbertSchmidt E) :
    IsTraceClass (J * (cfc (scalarFourierTest w) (A + E) -
      cfc (scalarFourierTest w) A) * J) := by
  have hd : cfc (scalarFourierTest w) (A + E) - cfc (scalarFourierTest w) A =
      operatorFourierLinear w A E + (weightedWaveRemainder w A E hE).operator := by
    rw [← operatorFourierTest_eq_cfc hw hwc (hA.add hSAE),
      ← operatorFourierTest_eq_cfc hw hwc hA]
    have hh := operatorFourierTest_remainder hw hA hSAE hE
    exact (sub_eq_iff_eq_add.mp hh).trans (add_comm _ _)
  rw [hd, mul_add, add_mul]
  exact (compressedFourierLinear_isTraceClass hw hA hJ hAJ hE).add
    (((weightedWaveRemainder w A E hE).traceClass.comp_left J).comp_right J)

theorem operatorTrace_cfcFourierTest_compressed {w : ℝ → ℂ} (hw : Integrable w)
    (hwc : Continuous w) {A E J : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hSAE : IsSelfAdjoint E) (hJ : IsSelfAdjoint J) (hJJ : J * J = J)
    (hAJ : IsHilbertSchmidt (A * J)) (hE : IsHilbertSchmidt E)
    (hC : IsHilbertSchmidt (A * J - J * A)) :
    operatorTrace (J * (cfc (scalarFourierTest w) (A + E) -
      cfc (scalarFourierTest w) A) * J) =
      operatorTrace (J * cfc (scalarFourierFirst w) A * E * J) +
        operatorTrace (weightedWaveCorrection w A E J hC hE).operator +
          operatorTrace (J * (weightedWaveRemainder w A E hE).operator * J) := by
  have hd : cfc (scalarFourierTest w) (A + E) - cfc (scalarFourierTest w) A =
      operatorFourierLinear w A E + (weightedWaveRemainder w A E hE).operator := by
    rw [← operatorFourierTest_eq_cfc hw hwc (hA.add hSAE),
      ← operatorFourierTest_eq_cfc hw hwc hA]
    have hh := operatorFourierTest_remainder hw hA hSAE hE
    exact (sub_eq_iff_eq_add.mp hh).trans (add_comm _ _)
  have hR : IsTraceClass (J * (weightedWaveRemainder w A E hE).operator * J) :=
    ((weightedWaveRemainder w A E hE).traceClass.comp_left J).comp_right J
  rw [hd, mul_add, add_mul, operatorTrace_add
    (compressedFourierLinear_isTraceClass hw hA hJ hAJ hE)
    hR,
    operatorTrace_compressedCfcFourierLinear hw hwc hA hJ hJJ hAJ hE hC]

end HighDimensionalNeumannPolya
