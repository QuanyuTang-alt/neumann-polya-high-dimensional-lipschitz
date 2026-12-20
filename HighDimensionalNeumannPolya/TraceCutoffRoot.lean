module

public import HighDimensionalNeumannPolya.TraceRoot
public import HighDimensionalNeumannPolya.FrozenCutoff

/-! Factor the cutoff root through a strictly positive extension.
The extension agrees with the original argument wherever the upper
transition can be nonzero. -/

@[expose] public noncomputable section
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
variable {d : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {b : OrthonormalBasis ι ℂ H} {y : ι → Point d} {k : Fin d}
  {A B : H →L[ℂ] H} {g s r m s' r' m' : ℝ}

def rootExtension (a x : ℝ) := a/4 + Real.smoothTransition (4/a*x-1) * (x-a/4)

theorem rootExtension_lower {a : ℝ} (ha : 0 < a) (x : ℝ) : a/4 ≤ rootExtension a x := by
  unfold rootExtension
  by_cases h : a/4 ≤ x
  · exact le_add_of_nonneg_right (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr h))
  have he : 4/a*x-1 ≤ 0 := by
    rw [div_mul_eq_mul_div,sub_nonpos,div_le_iff₀ ha]
    linarith
  rw [Real.smoothTransition.zero_of_nonpos he,zero_mul,add_zero]

theorem cutoffRoot_factor {a : ℝ} (ha : 0 < a) (x : ℝ) :
    FrozenTrial.cutoffRoot a x =
      Real.sqrt (rootExtension a x) * Real.smoothTransition (2/a*x-1) := by
  by_cases h : x ≤ a/2
  · rw [FrozenTrial.cutoffRoot_zero ha h,Real.smoothTransition.zero_of_nonpos
      (show 2/a*x-1 ≤ 0 by rw [div_mul_eq_mul_div,sub_nonpos,div_le_iff₀ ha]; linarith),mul_zero]
  have he : 1 ≤ 4/a*x-1 := by rw [div_mul_eq_mul_div,le_sub_iff_add_le,le_div_iff₀ ha]; linarith
  rw [FrozenTrial.cutoffRoot,rootExtension,Real.smoothTransition.one_of_one_le he,
    one_mul,add_sub_cancel,div_mul_eq_mul_div]

theorem TraceSymbol.cutoffRoot {D S a : ℝ} {n : ℕ} {x : ι → ℝ}
    (h : TraceSymbol D n S A (basisDiag b x)) (hd : transitionFourierCost ≤ D)
    (ha : 0 < a) (ha' : a ≤ 1) (hD : 4/a ≤ D) :
    TraceSymbol D (3*n+20) S A (basisDiag b (fun i => FrozenTrial.cutoffRoot a (x i))) := by
  have h₁ : |(1:ℝ)| ≤ D := by rw [abs_one]; exact h.op.one_le
  have h₂ : |2/a| ≤ D := by
    rw [abs_of_pos (by positivity)]
    exact (div_le_div_of_nonneg_right (by norm_num) ha.le).trans hD
  have h₃ : |a/4| ≤ D := by rw [abs_of_pos (by positivity)]; linarith only [ha',h.op.one_le]
  have h₄ : |4/a| ≤ D := by rwa [abs_of_pos (by positivity)]
  have hs : (Real.sqrt (a/4))⁻¹ ≤ D := by
    have hh : a/4 ≤ Real.sqrt (a/4) := by
      exact Real.le_sqrt_of_sq_le (by nlinarith)
    rw [← one_div]
    exact (one_div_le_one_div_of_le (by positivity) hh).trans
      (show 1 / (a/4) ≤ D by rw [div_div_eq_mul_div,one_mul]; exact hD)
  have hv : TraceSymbol D (2*n+9) S A (basisDiag b (fun i => rootExtension a (x i))) := by
    unfold rootExtension
    rw [← basisDiag_add]
    exact ((TraceSymbol.const b h.scale_nonneg (PowerCap.of_le h.op.base (abs_nonneg _) h₃)).add
      ((h.step hd h₄ h₁).times (h.minus_const h₃))).raise (by omega)
  simp_rw [cutoffRoot_factor ha]
  exact ((hv.sqrt (by positivity) hs (fun i => rootExtension_lower ha _)).times
    (h.step hd h₂ h₁)).raise (by omega)

end HighDimensionalNeumannPolya
