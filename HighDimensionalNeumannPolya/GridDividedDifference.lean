module

public import HighDimensionalNeumannPolya.ScalarFourierInversion

/-! Integral of the derivative along a segment, including equal endpoints. -/

@[expose] public noncomputable section
open MeasureTheory Set
namespace HighDimensionalNeumannPolya

theorem grid_divided_difference {ψ : ℝ → ℝ} {g : SchwartzMap ℝ ℂ}
    (hg : ∀ t, HasDerivAt (fun s => (ψ s : ℂ)) (g t) t) (x y : ℝ) (z : ℂ) :
    (∫ θ in Ioc (0:ℝ) 1, g (θ*x+(1-θ)*y) * (((x-y:ℝ):ℂ) * z)) =
      ((ψ x-ψ y:ℝ):ℂ) * z := by
  have hd (θ : ℝ) (_ : θ ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun r => (ψ (r*x+(1-r)*y) : ℂ))
      (g (θ*x+(1-θ)*y) * ((x-y:ℝ):ℂ)) θ := by
    have ha : HasDerivAt (fun r => r*x+(1-r)*y) (x-y) θ := by
      simpa [Pi.add_def, sub_eq_add_neg] using
        (((hasDerivAt_id' θ).mul_const x).add (((hasDerivAt_id' θ).const_sub 1).mul_const y))
    rw [mul_comm,← Complex.real_smul]
    exact (hg _).scomp θ ha
  have hc : Continuous (fun r => g (r*x+(1-r)*y) * ((x-y:ℝ):ℂ)) :=
    (g.continuous.comp (by fun_prop : Continuous (fun r => r*x+(1-r)*y))).mul continuous_const
  simp_rw [← mul_assoc]
  rw [integral_mul_const,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  simp

end HighDimensionalNeumannPolya
