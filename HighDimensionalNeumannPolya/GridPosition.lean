module

public import HighDimensionalNeumannPolya.GridPlaneVector

/-! The trace estimate for the sampled Fourier kernel of an L¹ position
coefficient. The endpoint weights include the square roots of the
volumes of their respective momentum cells. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform
open scoped InnerProductSpace ComplexConjugate
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
variable {d : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (b : OrthonormalBasis ι ℂ H) (ξ : ι → Point d) (F G : ι → ℝ)

def gridPosition (a : Point d → ℂ) :=
  gridKernel b (fun i j => (F i:ℂ) * 𝓕 a (ξ i-ξ j) * (G j:ℂ))

omit [CompleteSpace H] in
theorem gridPosition_entry (a : Point d → ℂ) (i j : ι) :
    gridEntry b (gridPosition b ξ F G a) i j = (F i:ℂ) * 𝓕 a (ξ i-ξ j) * (G j:ℂ) :=
  gridKernel_entry b _ i j

theorem gridPosition_integral {a : Point d → ℂ} (ha : Integrable a) :
    gridPosition b ξ F G a = ∫ x, gridPlaneKernel b ξ F G a x := by
  apply gridEntry_ext b
  intro i j
  rw [gridPosition_entry,gridEntry_integral b (gridPlaneKernel_integrable b ξ F G ha)]
  simp_rw [gridPlaneKernel_entry]
  rw [integral_mul_const,integral_const_mul]
  rfl

theorem gridPosition_trace {a : Point d → ℂ} (ha : Integrable a) :
    traceNorm (gridPosition b ξ F G a) ≤
      (∫ x, ‖a x‖) * gridMassNorm F * gridMassNorm G := by
  have hm : AEStronglyMeasurable (fun x => a x • gridPlaneVector b ξ F x) volume :=
    ha.aestronglyMeasurable.smul (gridPlaneVector_continuous b ξ F).aestronglyMeasurable
  have hn := (gridPlaneVector_continuous b ξ G).aestronglyMeasurable (μ:=volume)
  rw [gridPosition_integral b ξ F G ha]
  refine (TraceOperator.traceNorm_integral_rankOne_le hm hn ?_).trans_eq ?_
  · simp only [norm_smul,gridPlaneVector_norm]
    exact (ha.norm.mul_const _).mul_const _
  · simp only [norm_smul,gridPlaneVector_norm,integral_mul_const]

omit [CompleteSpace H] in
theorem gridPosition_sub {a c : Point d → ℂ} (ha : Integrable a) (hc : Integrable c) :
    gridPosition b ξ F G (a-c) = gridPosition b ξ F G a - gridPosition b ξ F G c := by
  apply gridEntry_ext b
  intro i j
  simp only [gridEntry_sub,gridPosition_entry]
  have he : 𝓕 (a-c) (ξ i-ξ j) = 𝓕 a (ξ i-ξ j) - 𝓕 c (ξ i-ξ j) := by
    change (∫ x, forwardPhase x (ξ i-ξ j) * (a x - c x)) = _
    simp_rw [mul_sub]
    rw [integral_sub (integrable_forwardModulation ha _) (integrable_forwardModulation hc _)]
    rfl
  rw [he,mul_sub,sub_mul]

theorem gridPosition_left (a : Point d → ℂ) (m : ι → ℝ) :
    basisDiag b m * gridPosition b ξ F G a = gridPosition b ξ (m * F) G a := by
  apply gridEntry_ext b
  intro i j
  rw [gridEntry_left,gridPosition_entry,gridPosition_entry,Pi.mul_apply,Complex.ofReal_mul]
  ring

omit [CompleteSpace H] in
theorem gridPosition_right (a : Point d → ℂ) (m : ι → ℝ) :
    gridPosition b ξ F G a * basisDiag b m = gridPosition b ξ F (m * G) a := by
  apply gridEntry_ext b
  intro i j
  rw [gridEntry_right,gridPosition_entry,gridPosition_entry,Pi.mul_apply,Complex.ofReal_mul]
  ring

end HighDimensionalNeumannPolya
