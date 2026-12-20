module

public import HighDimensionalNeumannPolya.PrincipalTraceLog
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
The resolvent-integral logarithm is complex differentiable in nuclear
norm wherever the whole integration segment consists of units.
Compactness supplies one neighborhood for the entire segment.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace Topology

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem hasFDerivAt_inverse_of_isUnit (A : H →L[ℂ] H) (hA : IsUnit A) :
    HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℂ (H →L[ℂ] H)
        (Ring.inverse A) (Ring.inverse A)) A := by
  rcases hA with ⟨u, rfl⟩
  simpa only [Ring.inverse_unit] using hasFDerivAt_ringInverse (𝕜 := ℂ) u

namespace TraceOperator

def logSegmentResolventDerivative (A : TraceOperator H H) (s : ℝ) :
    TraceOperator H H →L[ℂ] (H →L[ℂ] H) :=
  (ContinuousLinearMap.mulLeftRight ℂ (H →L[ℂ] H)
    (relativeResolvent ((s : ℂ) • A.operator))
    (relativeResolvent ((s : ℂ) • A.operator))).comp
      ((s : ℂ) • inclusion)

def logOneSubIntegrandDerivative (A : TraceOperator H H) (s : ℝ) :
    TraceOperator H H →L[ℂ] TraceOperator H H :=
  (compLeft_boundedBilinear.toContinuousLinearMap.deriv₂
    (relativeResolvent ((s : ℂ) • A.operator), A)).comp
      ((logSegmentResolventDerivative A s).prod (ContinuousLinearMap.id ℂ _))

theorem hasFDerivAt_logSegmentResolvent (A : TraceOperator H H) (s : ℝ)
    (hA : IsUnit (1 - (s : ℂ) • A.operator)) :
    HasFDerivAt (fun B : TraceOperator H H =>
      relativeResolvent ((s : ℂ) • B.operator)) (logSegmentResolventDerivative A s) A := by
  have hinc : HasFDerivAt (fun B : TraceOperator H H => B.operator)
      (inclusion (H := H) (K := H)) A :=
    (inclusion (H := H) (K := H)).hasFDerivAt
  have hf : HasFDerivAt (fun B : TraceOperator H H => 1 - (s : ℂ) • B.operator)
      (-((s : ℂ) • inclusion)) A := by
    convert
      (hasFDerivAt_const (1 : H →L[ℂ] H) A).sub
        (hinc.const_smul (s : ℂ)) using 1
    simp only [zero_sub]
  have hi := (hasFDerivAt_inverse_of_isUnit _ hA).comp A hf
  simp only [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, neg_neg] at hi
  convert hi using 1 <;> rfl

theorem hasFDerivAt_logOneSubIntegrand (A : TraceOperator H H) (s : ℝ)
    (hA : IsUnit (1 - (s : ℂ) • A.operator)) :
    HasFDerivAt (fun B : TraceOperator H H => logOneSubIntegrand B s)
      (logOneSubIntegrandDerivative A s) A := by
  exact (compLeft_boundedBilinear.hasFDerivAt _).comp A
    ((hasFDerivAt_logSegmentResolvent A s hA).prodMk (hasFDerivAt_id A))

theorem logOneSub_segment_neighborhood (A : TraceOperator H H)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) • A.operator)) :
    ∃ u : Set (TraceOperator H H), IsOpen u ∧ A ∈ u ∧
      ∀ B ∈ u, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) • B.operator) := by
  let n : Set (TraceOperator H H × ℝ) :=
    {p | IsUnit (1 - (p.2 : ℂ) • p.1.operator)}
  have hc : Continuous (fun p : TraceOperator H H × ℝ =>
      1 - (p.2 : ℂ) • p.1.operator) :=
    continuous_const.sub
      ((Complex.continuous_ofReal.comp continuous_snd).smul
        (inclusion.continuous.comp continuous_fst))
  have hn : IsOpen n := Units.isOpen.preimage hc
  have hp : ({A} : Set (TraceOperator H H)) ×ˢ Icc (0 : ℝ) 1 ⊆ n := by
    rintro ⟨B, s⟩ ⟨hB, hs⟩
    change B ∈ ({A} : Set (TraceOperator H H)) at hB
    rw [mem_singleton_iff] at hB
    subst B
    exact hA s hs
  obtain ⟨u, v, hu, _, hAu, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hn hp
  refine ⟨u, hu, hAu (mem_singleton A), ?_⟩
  intro B hB s hs
  exact huv (show (B, s) ∈ u ×ˢ v from ⟨hB, hv hs⟩)

theorem continuousOn_logOneSubIntegrand_joint {u : Set (TraceOperator H H)}
    (hu : ∀ B ∈ u, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) • B.operator)) :
    ContinuousOn (fun p : TraceOperator H H × ℝ => logOneSubIntegrand p.1 p.2)
      (u ×ˢ Icc (0 : ℝ) 1) := by
  have hc : Continuous (fun p : TraceOperator H H × ℝ =>
      1 - (p.2 : ℂ) • p.1.operator) :=
    continuous_const.sub
      ((Complex.continuous_ofReal.comp continuous_snd).smul
        (inclusion.continuous.comp continuous_fst))
  have hR : ContinuousOn (fun p : TraceOperator H H × ℝ =>
      relativeResolvent ((p.2 : ℂ) • p.1.operator)) (u ×ˢ Icc (0 : ℝ) 1) := by
    intro p hp
    exact ContinuousAt.comp_continuousWithinAt
      (f := fun p : TraceOperator H H × ℝ => 1 - (p.2 : ℂ) • p.1.operator)
      (g := Ring.inverse)
      (hasFDerivAt_inverse_of_isUnit _ (hu p.1 hp.1 p.2 hp.2)).continuousAt
      hc.continuousAt.continuousWithinAt
  exact compLeft_boundedBilinear.continuous.comp_continuousOn
    (hR.prodMk continuous_fst.continuousOn)

theorem continuousOn_logOneSubIntegrandDerivative_joint {u : Set (TraceOperator H H)}
    (hu : ∀ B ∈ u, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) • B.operator)) :
    ContinuousOn (fun p : TraceOperator H H × ℝ =>
      logOneSubIntegrandDerivative p.1 p.2) (u ×ˢ Icc (0 : ℝ) 1) := by
  have hc : Continuous (fun p : TraceOperator H H × ℝ =>
      1 - (p.2 : ℂ) • p.1.operator) :=
    continuous_const.sub
      ((Complex.continuous_ofReal.comp continuous_snd).smul
        (inclusion.continuous.comp continuous_fst))
  have hR : ContinuousOn (fun p : TraceOperator H H × ℝ =>
      relativeResolvent ((p.2 : ℂ) • p.1.operator)) (u ×ˢ Icc (0 : ℝ) 1) := by
    intro p hp
    exact ContinuousAt.comp_continuousWithinAt
      (f := fun p : TraceOperator H H × ℝ => 1 - (p.2 : ℂ) • p.1.operator)
      (g := Ring.inverse)
      (hasFDerivAt_inverse_of_isUnit _ (hu p.1 hp.1 p.2 hp.2)).continuousAt
      hc.continuousAt.continuousWithinAt
  have hD : ContinuousOn (fun p : TraceOperator H H × ℝ =>
      logSegmentResolventDerivative p.1 p.2) (u ×ˢ Icc (0 : ℝ) 1) := by
    unfold logSegmentResolventDerivative
    fun_prop
  have hP : ContinuousOn (fun p : TraceOperator H H × ℝ =>
      (logSegmentResolventDerivative p.1 p.2).prod (ContinuousLinearMap.id ℂ _))
      (u ×ˢ Icc (0 : ℝ) 1) :=
    (ContinuousLinearMap.prodₗᵢ ℂ).continuous.comp_continuousOn
      (hD.prodMk continuous_const.continuousOn)
  have hderiv :=
    ((compLeft_boundedBilinear (H := H) (K := H) (L := H)).toContinuousLinearMap.deriv₂).continuous
  exact (hderiv.comp_continuousOn (hR.prodMk continuous_fst.continuousOn)).clm_comp hP

theorem hasFDerivAt_logOneSub (A : TraceOperator H H)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) • A.operator)) :
    HasFDerivAt logOneSub
      (-∫ s : ℝ in 0..1, logOneSubIntegrandDerivative A s) A := by
  obtain ⟨u, huopen, hAu, hu⟩ := logOneSub_segment_neighborhood A hA
  have hI := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (𝕜 := ℂ) (μ := volume) (a := 0) (b := 1) (f := fun B s => logOneSubIntegrand B s)
    (huopen.mem_nhds hAu) ?_ ?_ ?_
  · have heq : (∫ s : ℝ in 0..1, logOneSubIntegrandDerivative A s) =
        ∫ s : ℝ in 0..1, fderiv ℂ (fun B => logOneSubIntegrand B s) A := by
      apply intervalIntegral.integral_congr
      intro s hs
      exact (hasFDerivAt_logOneSubIntegrand A s
        (hA s ((uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)) ▸ hs))).fderiv.symm
    rw [← heq] at hI
    exact hI.neg
  · rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact continuousOn_logOneSubIntegrand_joint hu
  · intro s hs B hB
    exact (hasFDerivAt_logOneSubIntegrand B s (hu B hB s
      ((uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)) ▸ hs))).differentiableAt.differentiableWithinAt
  · rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    apply (continuousOn_logOneSubIntegrandDerivative_joint hu).congr
    intro p hp
    exact (hasFDerivAt_logOneSubIntegrand p.1 p.2 (hu p.1 hp.1 p.2 hp.2)).fderiv

theorem differentiableAt_logOneSub (A : TraceOperator H H)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) • A.operator)) :
    DifferentiableAt ℂ logOneSub A :=
  (hasFDerivAt_logOneSub A hA).differentiableAt

end TraceOperator

end HighDimensionalNeumannPolya
