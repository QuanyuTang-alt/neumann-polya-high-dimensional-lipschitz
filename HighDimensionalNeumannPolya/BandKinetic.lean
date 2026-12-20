module

public import HighDimensionalNeumannPolya.OriginalCutoffCompression
public import HighDimensionalNeumannPolya.WholeSpaceFourierTrial

/-! The unshifted form of a band-limited wave, keeping the cross
term from the spatial gradient exactly. -/

@[expose] public noncomputable section
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya.FrozenTrial
variable {d : ℕ} {H K : Type*} [NormedAddCommGroup H] [NormedAddCommGroup K]
  [InnerProductSpace ℂ H] [InnerProductSpace ℂ K] [CompleteSpace H] [CompleteSpace K]

def bandEnergy (P : H →L[ℂ] H) (X : Fin d → H →L[ℂ] H) (p : ℝ) :=
  (p:ℂ) • P - ∑ i, X i * P * X i

theorem bandEnergy_self {P : H →L[ℂ] H} (h : IsSelfAdjoint P)
    {X : Fin d → H →L[ℂ] H} (hx : ∀ i, IsSelfAdjoint (X i)) (p : ℝ) :
    IsSelfAdjoint (bandEnergy P X p) :=
  ((show IsSelfAdjoint (p:ℂ) by simp [isSelfAdjoint_iff]).smul h).sub
    (isSelfAdjoint_sum _ (fun i _ => h.conjugate_self (hx i)))

omit [CompleteSpace H] in
theorem bandEnergy_mul (P : H →L[ℂ] H) (X : Fin d → H →L[ℂ] H) (p : ℝ)
    (W : H →L[ℂ] H) (hc : ∀ i, Commute W (X i)) :
    W * bandEnergy P X p * W = bandEnergy (W*P*W) X p := by
  simp only [bandEnergy, mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,Finset.mul_sum,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = W * X i * P * (X i * W) := by simp only [mul_assoc]
    _ = X i * W * P * (W * X i) := by rw [(hc i).eq]
    _ = _ := by simp only [mul_assoc]

theorem bandEnergy_re (T : H →L[ℂ] K) (Q : Fin d → H →L[ℂ] K)
    (X : Fin d → H →L[ℂ] H)
    (hX : ∀ i, IsSelfAdjoint (X i)) (hC : ∀ i, IsSelfAdjoint (T.adjoint.comp (Q i)))
    (p : ℝ) (u : H) :
    (⟪u,(bandEnergy (gram T) X p + cutoffGradientCorrection T Q X) u⟫_ℂ).re =
      p * ‖T u‖^2 - ∑ i, ‖T (X i u) - Complex.I • Q i u‖^2 := by
  have hi (i : Fin d) :
      (⟪u, (X i * gram T * X i) u⟫_ℂ).re = ‖T (X i u)‖ ^ 2 := by
    change (⟪u, X i (gram T (X i u))⟫_ℂ).re = _
    exact (congrArg Complex.re ((hX i).isSymmetric u (gram T (X i u))).symm).trans
      (gram_re T (X i u))
  have hj (i : Fin d) : ‖T (X i u) - Complex.I • Q i u‖^2 =
      ‖T (X i u)‖^2 + ‖Q i u‖^2 - -2 * (⟪T (X i u),Q i u⟫_ℂ).im := by
    simpa only [Complex.ofReal_zero,zero_smul,add_zero,
      imaginary_commutator_re _ _ _ (hX i) (hC i)] using
      cutoff_shifted_gradient_norm T (Q i) (X i) (hX i) (hC i) 0 u
  simp only [bandEnergy,add_apply,inner_add_right,Complex.add_re,
    cutoffGradientCorrection_re T Q X hX hC,sub_apply,inner_sub_right,Complex.sub_re,
    smul_apply,inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    gram_re,sum_apply,inner_sum,Complex.re_sum,hi,hj,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem bandEnergy_pull (F : H →L[ℂ] K) (Q : Fin d → H →L[ℂ] K)
    (X : Fin d → H →L[ℂ] H) (p : ℝ) (W : H →L[ℂ] H)
    (hW : IsSelfAdjoint W) (hc : ∀ i, Commute W (X i)) :
    W * (bandEnergy (gram F) X p + cutoffGradientCorrection F Q X) * W =
      bandEnergy (gram (F.comp W)) X p + cutoffGradientCorrection (F.comp W)
        (fun i => (Q i).comp W) X := by
  rw [mul_add,add_mul,bandEnergy_mul _ _ _ _ hc,gram_composition F W hW,
    cutoffGradientCorrection_composition F Q X W hW hc]

end HighDimensionalNeumannPolya.FrozenTrial
