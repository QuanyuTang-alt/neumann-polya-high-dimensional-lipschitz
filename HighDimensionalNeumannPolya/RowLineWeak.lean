module

public import HighDimensionalNeumannPolya.RowLine
public import HighDimensionalNeumannPolya.OneSignCompression

/-! Weak compression estimate for one scalar conditional law. -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace HighDimensionalNeumannPolya

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {A : ℝ → H →L[ℂ] H} {δ b κ h σ : ℝ}

theorem RowLine.weak (s : RowLine A δ b κ h σ) :
    WeakCompression (densityLaw (frozenDensity δ b)) A
      (singleStripConstant * lineDensityCost δ b κ h) := by
  refine ⟨s.measurable,s.self,?_⟩
  intro K _ _ _ _ C a ha
  have hp := s.positive
  let f : ℝ → ℂ := fun x => (frozenDensity δ b x : ℂ)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp (frozenDensity_smooth _ _)
  have hc : HasCompactSupport f := (frozenDensity_compact hp b).comp_left Complex.ofReal_zero
  have hfs : tsupport f = tsupport (frozenDensity δ b) := by
    unfold tsupport
    congr 1
    ext x
    simp [Function.mem_support,f]
  have hh := singleStripEstimate H K s.L C a σ κ h ha.le s.sign s.slope s.height
    s.height_le f hf hc (b-δ) (b+δ) (by linarith)
    (by rw [hfs]; exact (frozenDensity_endpoint hp b).1)
    (by rw [hfs]; exact (frozenDensity_endpoint hp b).2)
    (fun _ _ => s.analytic _) (fun x _ => by rw [s.real_axis]; exact s.self x)
    (fun _ _ _ _ => (s.analytic _).differentiableAt) s.lower
  simp only [finiteCompressedSignedTrace,s.real_axis] at hh
  refine (stripTrace_integral_signed s.measurable s.self C ha.le s.sign
    (frozenDensity_integrable hp b) (frozenDensity_smooth _ _).continuous.measurable
    (frozenDensity_nonneg hp b) ((subset_tsupport _).trans
      ((frozenDensity_inner hp b).trans Ioo_subset_Icc_self))).trans (hh.trans_eq ?_)
  dsimp only [f,lineDensityCost]
  ring

end HighDimensionalNeumannPolya
