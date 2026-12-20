module

public import HighDimensionalNeumannPolya.BandIntegral

/-! Transfer from displacement-wise scalar estimates to the directional
Fourier moment. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}

def powerKernel (b : Point d → ℂ) (ξ η : Point d) := ‖𝓕 b (ξ-η)‖^2

theorem powerKernel_continuous {b : Point d → ℂ} (hb : Integrable b) :
    Continuous (Function.uncurry (powerKernel b)) :=
  (((continuous_fourierIntegral hb).comp (continuous_fst.sub continuous_snd)).norm.pow 2)

theorem powerKernel_symm (b : BoundedSymbol (Point d))
    (hr : ∀ x, (starRingEnd ℂ) (b.symbol x) = b.symbol x) (ξ η : Point d) :
    powerKernel b.symbol ξ η = powerKernel b.symbol η ξ := by
  rw [powerKernel,powerKernel,← Complex.norm_conj,conj_fourier_realSymbol b hr]

theorem axisMass_int (b : BoundedSymbol (Point d)) (hb : Integrable b.symbol)
    {a : ℝ} (ha : 0 < a) (n : ℕ) (i : Fin d) :
    Integrable (fun v => axisMoment a n i v * ‖𝓕 b.symbol v‖^2) := by
  have hi := (integrableDensity_fourier_sq_mass b hb).1
  refine (radialMoment_integrable ha n hi).mono' ?_ ?_
  · exact ((axisMoment_continuous _ _ _).mul
      ((continuous_fourierIntegral hb).norm.pow 2)).aestronglyMeasurable
  filter_upwards with v
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (axisMoment_nonneg _ _ _ _) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (axisMoment_le a n i 1 v) (sq_nonneg _)

theorem bandIntegral_axis {ε : ℝ≥0} {t K : ℝ} (n : ℕ) (i : Fin d)
    (b : BoundedSymbol (Point d)) (hb : Integrable b.symbol)
    (hr : ∀ x, (starRingEnd ℂ) (b.symbol x) = b.symbol x)
    {f : Point d → Point d → ℝ} (hf : Continuous (Function.uncurry f))
    (hh : ∀ v, (∫ ξ in frozenSupportIntersection ε t v, f ξ (ξ+v)) ≤
      K * axisMoment (bandRate ε) n i v) :
    bandIntegral ε t (fun ξ η => f ξ η * powerKernel b.symbol ξ η) ≤
      K * axisMass (bandRate ε) n i b.symbol := by
  have hc : Continuous (Function.uncurry (fun ξ η => f ξ η * powerKernel b.symbol ξ η)) :=
    hf.mul (powerKernel_continuous hb)
  obtain ⟨hi,he⟩ := bandIntegral_displacement ε t hc
  rw [he,axisMass,← integral_const_mul]
  refine integral_mono hi ((axisMass_int b hb (bandRate_pos ε) n i).const_mul _) ?_
  intro v
  have he' (ξ : Point d) : powerKernel b.symbol ξ (ξ+v) = ‖𝓕 b.symbol v‖^2 := by
    rw [powerKernel_symm b hr,powerKernel,add_sub_cancel_left]
  simp_rw [he']
  rw [integral_mul_const,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hh v) (sq_nonneg _)

def coordinateCost (k : Fin d) (n : ℕ) (ξ η : Point d) :=
  |physicalMomentum ξ k - physicalMomentum η k| ^ (2*n)

theorem continuous_coordinateCost (k : Fin d) (n : ℕ) :
    Continuous (Function.uncurry (coordinateCost k n)) := by
  unfold Function.uncurry coordinateCost physicalMomentum
  fun_prop

theorem coordinateCost_shift (k : Fin d) (n : ℕ) (v ξ : Point d) :
    coordinateCost k n ξ (ξ+v) = |physicalMomentum v k| ^ (2*n) := by
  rw [coordinateCost,physicalMomentum_add,PiLp.add_apply,show ∀ x y : ℝ, x - (x+y) = -y by intros; ring,abs_neg]

end HighDimensionalNeumannPolya
