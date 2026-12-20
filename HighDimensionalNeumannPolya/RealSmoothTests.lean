module

public import HighDimensionalNeumannPolya.SmoothTestBound
public import Mathlib.Analysis.Complex.RealDeriv

/-! Exact complexification of real smooth tests and their derivatives. -/

@[expose] public noncomputable section

open scoped ContDiff NNReal

namespace HighDimensionalNeumannPolya

def complexifiedRealTest (f : ℝ → ℝ) : ℝ → ℂ := fun x => (f x : ℂ)

theorem contDiff_complexifiedRealTest {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (complexifiedRealTest f) :=
  Complex.ofRealCLM.contDiff.comp hf

theorem deriv_complexifiedRealTest {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    deriv (complexifiedRealTest f) = complexifiedRealTest (deriv f) := by
  funext x
  exact (hf x).hasDerivAt.ofReal_comp.deriv

theorem hasCompactSupport_deriv_complexifiedRealTest {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hc : HasCompactSupport (deriv f)) :
    HasCompactSupport (deriv (complexifiedRealTest f)) := by
  rw [deriv_complexifiedRealTest hf]
  exact hc.comp_left (g := Complex.ofReal) rfl

theorem complexifiedRealTest_zero_jets {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf₀ : f 0 = 0) (hf₁ : deriv f 0 = 0) (hf₂ : deriv (deriv f) 0 = 0) :
    complexifiedRealTest f 0 = 0 ∧ deriv (complexifiedRealTest f) 0 = 0 ∧
      deriv (deriv (complexifiedRealTest f)) 0 = 0 := by
  have hdf := (contDiff_infty_iff_deriv.mp hf).1
  have hddf := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf).2).1
  simp only [deriv_complexifiedRealTest hdf, deriv_complexifiedRealTest hddf,
    complexifiedRealTest, hf₀, hf₁, hf₂, Complex.ofReal_zero, and_self]

end HighDimensionalNeumannPolya
