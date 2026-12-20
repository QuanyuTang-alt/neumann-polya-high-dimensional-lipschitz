module

public import HighDimensionalNeumannPolya.FinitePrincipalTraceLog
public import HighDimensionalNeumannPolya.ScalarLogBoundary
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
Uniform approach of the principal logarithm to its upper-side value
on a finite spectral block. Upper hemicontinuity of the actual spectrum
avoids any selection or labeling of perturbed eigenvalues.
-/

@[expose] public noncomputable section

open Module Module.End Set Filter
open scoped Topology Classical

namespace HighDimensionalNeumannPolya

def upperPrincipalLogImag (z : ℂ) : ℝ :=
  Real.pi + Real.arcsin (z.im / ‖1 - z‖)

theorem continuousAt_upperPrincipalLogImag {z : ℂ} (hz : z ≠ 1) :
    ContinuousAt upperPrincipalLogImag z := by
  have hn : ‖1 - z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz.symm)
  have hq : ContinuousAt (fun w : ℂ => w.im / ‖1 - w‖) z :=
    Complex.continuous_im.continuousAt.div
      (continuous_const.sub continuous_id).norm.continuousAt hn
  exact continuousAt_const.add (Real.continuous_arcsin.continuousAt.comp hq)

theorem upperPrincipalLogImag_ofReal (x : ℝ) :
    upperPrincipalLogImag (x : ℂ) = Real.pi := by
  simp only [upperPrincipalLogImag, Complex.ofReal_im, zero_div, Real.arcsin_zero, add_zero]

theorem log_im_eq_upperPrincipalLogImag {z : ℂ} (hre : 1 < z.re) (him : z.im ≤ 0) :
    (Complex.log (1 - z)).im = upperPrincipalLogImag z := by
  rw [Complex.log_im, Complex.arg_of_re_neg_of_im_nonneg
    (by simpa only [Complex.sub_re, Complex.one_re] using sub_neg.mpr hre)
    (by simpa only [Complex.sub_im, Complex.one_im, zero_sub] using neg_nonneg.mpr him)]
  simp only [Complex.neg_im, Complex.sub_im, Complex.one_im, neg_neg, zero_sub,
    upperPrincipalLogImag, add_comm]

def principalLogPiNeighborhood (ε : ℝ) : Set ℂ :=
  {z | 1 < z.re ∧ |upperPrincipalLogImag z - Real.pi| < ε}

theorem isOpen_principalLogPiNeighborhood (ε : ℝ) :
    IsOpen (principalLogPiNeighborhood ε) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hne : z ≠ 1 := by
    intro he
    have hh := hz.1
    simp only [he, Complex.one_re, lt_self_iff_false] at hh
  have hg : ContinuousAt (fun w => |upperPrincipalLogImag w - Real.pi|) z :=
    ((continuousAt_upperPrincipalLogImag hne).sub continuousAt_const).abs
  filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hz.1),
    hg.eventually (gt_mem_nhds hz.2)] with w hw hg
  exact ⟨hw, hg⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem eventually_spectrum_principalLogPiNeighborhood {ι : Type*} {l : Filter ι}
    {A : ι → H →L[ℂ] H} {A₀ : H →L[ℂ] H}
    (hA : Tendsto A l (𝓝 A₀))
    (h₀ : ∀ z ∈ spectrum ℂ A₀, 1 < z.re ∧ z.im = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, spectrum ℂ (A i) ⊆ principalLogPiNeighborhood ε := by
  have hbase : spectrum ℂ A₀ ⊆ principalLogPiNeighborhood ε := by
    intro z hz
    refine ⟨(h₀ z hz).1, ?_⟩
    have he : z = (z.re : ℂ) := by
      apply Complex.ext <;> simp only [Complex.ofReal_re, Complex.ofReal_im, (h₀ z hz).2]
    rw [he, upperPrincipalLogImag_ofReal, sub_self, abs_zero]
    exact hε
  have hh := UpperHemicontinuous.forall_isOpen
    (upperHemicontinuous_spectrum ℂ (H →L[ℂ] H))
    A₀ (principalLogPiNeighborhood ε) (isOpen_principalLogPiNeighborhood ε) hbase
  exact hA.eventually hh

variable [FiniteDimensional ℂ H]

theorem finite_trace_logOneSub_im (A : TraceOperator H H)
    (hA : ∀ Λ : ℝ, 0 < Λ → IsUnit (1 - (Λ⁻¹ : ℂ) • A.operator)) :
    (operatorTrace (TraceOperator.logOneSub A).operator).im =
      ∑ μ : Module.End.Eigenvalues A.operator.toLinearMap,
        (finrank ℂ (Module.End.maxGenEigenspace A.operator.toLinearMap μ.val) : ℝ) *
          (Complex.log (1 - μ.val)).im := by
  rw [TraceOperator.finite_trace_logOneSub_of_positive_resolvents A hA]
  simp only [Complex.im_sum, Complex.mul_im, Complex.natCast_re,
    Complex.natCast_im, zero_mul, add_zero]

theorem finite_trace_logOneSub_im_error_le (A : TraceOperator H H)
    (hA : ∀ Λ : ℝ, 0 < Λ → IsUnit (1 - (Λ⁻¹ : ℂ) • A.operator)) {ε : ℝ}
    (he : ∀ μ : Module.End.Eigenvalues A.operator.toLinearMap,
      |(Complex.log (1 - μ.val)).im - Real.pi| ≤ ε) :
    |(operatorTrace (TraceOperator.logOneSub A).operator).im -
      (finrank ℂ H : ℝ) * Real.pi| ≤ (finrank ℂ H : ℝ) * ε := by
  have hs : ∑ μ : Module.End.Eigenvalues A.operator.toLinearMap,
      (finrank ℂ (Module.End.maxGenEigenspace A.operator.toLinearMap μ.val) : ℝ) =
        (finrank ℂ H : ℝ) := by
    exact_mod_cast sum_primary_finrank A.operator.toLinearMap
  rw [finite_trace_logOneSub_im A hA, ← hs, Finset.sum_mul, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ μ : Module.End.Eigenvalues A.operator.toLinearMap,
        |(finrank ℂ (Module.End.maxGenEigenspace A.operator.toLinearMap μ.val) : ℝ) *
          (Complex.log (1 - μ.val)).im -
          (finrank ℂ (Module.End.maxGenEigenspace A.operator.toLinearMap μ.val) : ℝ) *
            Real.pi| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ μ : Module.End.Eigenvalues A.operator.toLinearMap,
        (finrank ℂ (Module.End.maxGenEigenspace A.operator.toLinearMap μ.val) : ℝ) * ε := by
      apply Finset.sum_le_sum
      intro μ _
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (he μ) (Nat.cast_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]

theorem tendsto_finite_trace_logOneSub_im {ι : Type*} {l : Filter ι}
    {A : ι → TraceOperator H H} {A₀ : H →L[ℂ] H}
    (hA : Tendsto (fun i => (A i).operator) l (𝓝 A₀))
    (h₀ : ∀ z ∈ spectrum ℂ A₀, 1 < z.re ∧ z.im = 0)
    (hu : ∀ᶠ i in l, ∀ Λ : ℝ, 0 < Λ → IsUnit (1 - (Λ⁻¹ : ℂ) • (A i).operator))
    (hi : ∀ᶠ i in l, ∀ μ : Module.End.Eigenvalues (A i).operator.toLinearMap, μ.val.im ≤ 0) :
    Tendsto (fun i => (operatorTrace (TraceOperator.logOneSub (A i)).operator).im) l
      (𝓝 ((finrank ℂ H : ℝ) * Real.pi)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε / ((finrank ℂ H : ℝ) + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  filter_upwards [eventually_spectrum_principalLogPiNeighborhood hA h₀ hη, hu, hi]
    with i hspec hu hi
  have herr := finite_trace_logOneSub_im_error_le (A i) hu (ε := η) (fun μ => ?_)
  · rw [Real.dist_eq]
    apply herr.trans_lt
    dsimp only [η]
    have hd : 0 < (finrank ℂ H : ℝ) + 1 := by positivity
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hd).mpr
    nlinarith
  · have hm : μ.val ∈ spectrum ℂ (A i).operator := by
      rw [ContinuousLinearMap.spectrum_eq]
      exact Module.End.HasEigenvalue.mem_spectrum μ.property
    have hp := hspec hm
    rw [log_im_eq_upperPrincipalLogImag hp.1 (hi μ)]
    exact hp.2.le

end HighDimensionalNeumannPolya
