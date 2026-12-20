module

public import HighDimensionalNeumannPolya.CompressedResolventReal
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
Analyticity and differentiability of the actual compressed and damped
ring inverses, and their boundary limits at regular real parameters.
The compression map is a bounded complex linear map.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace HighDimensionalNeumannPolya

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace H] [CompleteSpace K]

def compressionMap (C : K →L[ℂ] H) :
    (H →L[ℂ] H) →L[ℂ] K →L[ℂ] K :=
  (ContinuousLinearMap.compL ℂ K H K C.adjoint).comp
    ((ContinuousLinearMap.compL ℂ K H H).flip C)

@[simp] theorem compressionMap_apply (C : K →L[ℂ] H) (R : H →L[ℂ] H) :
    compressionMap C R = C.adjoint.comp (R.comp C) := rfl

theorem analyticAt_compressedResolvent {A : ℂ → H →L[ℂ] H} {z : ℂ}
    (hA : AnalyticAt ℂ A z) (hu : IsUnit (A z)) (C : K →L[ℂ] H) :
    AnalyticAt ℂ (fun w => compressedResolvent (A w) C) z := by
  have hi : AnalyticAt ℂ (fun w => Ring.inverse (A w)) z :=
    (analyticAt_inverse (𝕜 := ℂ) hu.unit).comp (f := A) hA
  exact ((compressionMap C).analyticAt _).comp (f := fun w => Ring.inverse (A w)) hi

theorem differentiableAt_compressedResolvent {A : ℂ → H →L[ℂ] H} {z : ℂ}
    (hA : DifferentiableAt ℂ A z) (hu : IsUnit (A z)) (C : K →L[ℂ] H) :
    DifferentiableAt ℂ (fun w => compressedResolvent (A w) C) z := by
  have hi := (analyticAt_inverse (𝕜 := ℂ) hu.unit).differentiableAt.comp z hA
  exact (compressionMap C).differentiableAt.comp z hi

theorem analyticAt_signedDampedResolvent {L : ℂ → K →L[ℂ] K} {z : ℂ}
    (hL : AnalyticAt ℂ L z) (a σ : ℝ)
    (hD : IsUnit (signedDampedDenominator (L z) a σ)) :
    AnalyticAt ℂ (fun w => signedDampedResolvent (L w) a σ) z := by
  have hd : AnalyticAt ℂ (fun w => signedDampedDenominator (L w) a σ) z :=
    analyticAt_const.add (hL.const_smul (c := Complex.I * (σ * a : ℝ)))
  have hi : AnalyticAt ℂ (fun w => Ring.inverse (signedDampedDenominator (L w) a σ)) z :=
    (analyticAt_inverse (𝕜 := ℂ) hD.unit).comp
      (f := fun w => signedDampedDenominator (L w) a σ) hd
  exact (hL.mul hi).const_smul (c := (a : ℂ))

theorem differentiableAt_signedDampedResolvent {L : ℂ → K →L[ℂ] K} {z : ℂ}
    (hL : DifferentiableAt ℂ L z) (a σ : ℝ)
    (hD : IsUnit (signedDampedDenominator (L z) a σ)) :
    DifferentiableAt ℂ (fun w => signedDampedResolvent (L w) a σ) z := by
  have hd : DifferentiableAt ℂ (fun w => signedDampedDenominator (L w) a σ) z :=
    (differentiableAt_const (c := (1 : K →L[ℂ] K))).add
      (hL.const_smul (Complex.I * (σ * a : ℝ)))
  have hi := (analyticAt_inverse (𝕜 := ℂ) hD.unit).differentiableAt.comp z hd
  exact (hL.mul hi).const_smul (a : ℂ)

theorem analyticAt_compressed_signedDampedResolvent
    {A : ℂ → H →L[ℂ] H} {s : ℝ}
    (hA : AnalyticAt ℂ A (s : ℂ)) (hu : IsUnit (A (s : ℂ)))
    (hr : IsSelfAdjoint (A (s : ℂ))) (C : K →L[ℂ] H)
    {a : ℝ} (ha : 0 ≤ a) (σ : ℝ) :
    AnalyticAt ℂ (fun w => signedDampedResolvent (compressedResolvent (A w) C) a σ)
      (s : ℂ) :=
  analyticAt_signedDampedResolvent (analyticAt_compressedResolvent hA hu C) a σ
    (signedDampedDenominator_selfAdjoint_isUnit_inverse_norm_le
      (compressedResolvent_selfAdjoint hr C) ha).1

theorem compressed_signedDampedResolvent_real_boundary
    {A : ℂ → H →L[ℂ] H} {s : ℝ}
    (hA : AnalyticAt ℂ A (s : ℂ)) (hu : IsUnit (A (s : ℂ)))
    (hr : IsSelfAdjoint (A (s : ℂ))) (C : K →L[ℂ] H)
    {a : ℝ} (ha : 0 ≤ a) (σ : ℝ) :
    Tendsto (fun u : ℝ =>
      signedDampedResolvent (compressedResolvent (A ((s : ℂ) + Complex.I * u)) C) a σ)
      (𝓝[>] 0)
      (𝓝 (signedDampedResolvent (compressedResolvent (A (s : ℂ)) C) a σ)) := by
  have hline : Tendsto (fun u : ℝ => (s : ℂ) + Complex.I * u)
      (𝓝[>] 0) (𝓝 (s : ℂ)) := by
    simpa only [Complex.ofReal_zero, mul_zero, add_zero] using
      (tendsto_const_nhds.add
        (tendsto_const_nhds.mul (Complex.continuous_ofReal.tendsto 0))).mono_left
          nhdsWithin_le_nhds
  exact (analyticAt_compressed_signedDampedResolvent hA hu hr C ha σ).continuousAt.tendsto.comp
    hline

end HighDimensionalNeumannPolya
