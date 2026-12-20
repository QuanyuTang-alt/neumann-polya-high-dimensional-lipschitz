module

public import HighDimensionalNeumannPolya.SourceDensityPositionTrace

/-!
The two-kernel density pairing retains the indicator's actual heat
loss. Cauchy--Schwarz splits the displacement-weighted indicator
factor from the spatial-density factor. Both squared integrals are
proved finite before invoking the real integral inequality.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace Filter FourierTransform
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem nonnegative_product_integrable_and_le_sqrt {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {a b : X → ℝ}
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ)
    (hai : Integrable (fun x => a x ^ 2) μ) (hbi : Integrable (fun x => b x ^ 2) μ)
    (ha₀ : ∀ x, 0 ≤ a x) (hb₀ : ∀ x, 0 ≤ b x) :
    Integrable (fun x => a x * b x) μ ∧
      (∫ x, a x * b x ∂μ) ≤
        Real.sqrt (∫ x, a x ^ 2 ∂μ) * Real.sqrt (∫ x, b x ^ 2 ∂μ) := by
  have ha₂ := (memLp_two_iff_integrable_sq ha).mpr hai
  have hb₂ := (memLp_two_iff_integrable_sq hb).mpr hbi
  have ha₂' : MemLp a (ENNReal.ofReal (2 : ℝ)) μ := by norm_num; exact ha₂
  have hb₂' : MemLp b (ENNReal.ofReal (2 : ℝ)) μ := by norm_num; exact hb₂
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall ha₀) (Eventually.of_forall hb₀) ha₂' hb₂'
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  exact ⟨ha₂.integrable_mul hb₂, h⟩

def sourceDensityPositionPairing (Ω : Opens (Point d)) (q : BoundedSymbol (Point d))
    (f g : Point d → ℂ) (ξ η : Point d) : ℂ :=
  ⟪positionKernel Ω ξ η,
    f (physicalMomentum ξ) *
      ((momentumLength (η - ξ) : ℂ) ^ 2 * 𝓕 q.symbol (ξ - η)) *
        g (physicalMomentum η)⟫_ℂ

theorem sourceDensityPositionPairing_integrable_and_bound (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (q : BoundedSymbol (Point d)) (hq : Integrable q.symbol)
    (hreal : ∀ x, (starRingEnd ℂ) (q.symbol x) = q.symbol x)
    {f g : Point d → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hi : ∀ v : Point d, Integrable (sourceAbsoluteOverlap f g v))
    {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hm : ∀ v : Point d, (∫ ξ, sourceAbsoluteOverlap f g v ξ) /
      weyl d 1 ((d : ℝ) / 2) ≤ C * Real.exp (-a * momentumLength v ^ 2)) :
    Integrable (fun z : Point d × Point d =>
      ‖sourceDensityPositionPairing Ω q f g z.1 z.2‖) (volume.prod volume) ∧
      (∫ z : Point d × Point d, ‖sourceDensityPositionPairing Ω q f g z.1 z.2‖
        ∂volume.prod volume) ≤
        Real.sqrt (C * displacementGaussianHeatConstant a 2 * relativeHeatMass Ω hfinite) *
          Real.sqrt (C * displacementGaussianConstant a 0 * weyl d 1 ((d : ℝ) / 2) *
            ∫ x, ‖q.symbol x‖ ^ 2) := by
  let u : Point d × Point d → ℝ := fun z =>
    Real.sqrt (‖f (physicalMomentum z.1)‖ * ‖g (physicalMomentum z.2)‖) *
      momentumLength (z.2 - z.1) ^ 2 * ‖positionKernel Ω z.1 z.2‖
  let v : Point d × Point d → ℝ := fun z =>
    Real.sqrt (‖f (physicalMomentum z.1)‖ * ‖g (physicalMomentum z.2)‖) *
      ‖𝓕 q.symbol (z.1 - z.2)‖
  have hp : Continuous (physicalMomentum (d := d)) := by unfold physicalMomentum; fun_prop
  have hP : Continuous (fun z : Point d × Point d => positionKernel Ω z.1 z.2) :=
    (continuous_fourierIntegral (integrable_positionIndicator Ω hfinite)).comp
      (continuous_fst.sub continuous_snd)
  have hF : Continuous (𝓕 q.symbol) := continuous_fourierIntegral hq
  have hlength : Continuous (momentumLength (d := d)) := continuous_momentumLength
  have hu : Continuous u := by dsimp only [u]; fun_prop
  have hv : Continuous v := by dsimp only [v]; fun_prop
  have hUM : Measurable (fun z => ENNReal.ofReal (u z ^ 2)) := by
    simpa only [Function.comp_def, Pi.pow_apply] using
      ENNReal.measurable_ofReal.comp (hu.pow 2).measurable
  have hVM : Measurable (fun z => ENNReal.ofReal (v z ^ 2)) := by
    simpa only [Function.comp_def, Pi.pow_apply] using
      ENNReal.measurable_ofReal.comp (hv.pow 2).measurable
  have hu₀ (z : Point d × Point d) : 0 ≤ u z := by dsimp only [u]; positivity
  have hv₀ (z : Point d × Point d) : 0 ≤ v z := by dsimp only [v]; positivity
  have hu_sq (z : Point d × Point d) :
      u z ^ 2 = ‖f (physicalMomentum z.1)‖ * ‖g (physicalMomentum z.2)‖ *
        momentumLength (z.2 - z.1) ^ (2 * 2) * ‖positionKernel Ω z.1 z.2‖ ^ 2 := by
    dsimp only [u]
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    ring
  have hv_sq (z : Point d × Point d) :
      v z ^ 2 = ‖f (physicalMomentum z.1)‖ * ‖g (physicalMomentum z.2)‖ *
        ‖𝓕 q.symbol (z.1 - z.2)‖ ^ 2 := by
    dsimp only [v]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hU := sourceAbsolutePositionKernelMoment_heat_le Ω hfinite hpos hd
    hf hg hi ha hC hm (by norm_num : 1 ≤ 2)
  have hUi : (∫⁻ z : Point d × Point d, ENNReal.ofReal (u z ^ 2)
      ∂volume.prod volume) = sourceAbsolutePositionKernelMoment Ω f g 2 := by
    rw [sourceAbsolutePositionKernelMoment_eq]
    rw [lintegral_prod (fun z : Point d × Point d => ENNReal.ofReal (u z ^ 2))
      hUM.aemeasurable]
    simp only [hu_sq]
  have hi' : ∀ w : Point d,
      Integrable (sourceEndpointOverlap (absoluteRootSource f) (absoluteRootSource g) w) := by
    intro w
    convert hi w using 1
    funext ξ
    exact sourceEndpointOverlap_absoluteRoots f g w ξ
  have hm' : ∀ w : Point d,
      (∫ ξ, sourceEndpointOverlap (absoluteRootSource f) (absoluteRootSource g) w ξ) /
        weyl d 1 ((d : ℝ) / 2) ≤ C * Real.exp (-a * momentumLength w ^ 2) := by
    simpa only [sourceEndpointOverlap_absoluteRoots] using hm
  have hV := sourceEndpointDensityKernelSq_le_spatial_mass q hq hreal hd
    (continuous_absoluteRootSource hf) (continuous_absoluteRootSource hg) hi' ha hC hm' 0
  have hVi : (∫⁻ z : Point d × Point d, ENNReal.ofReal (v z ^ 2)
      ∂volume.prod volume) =
        sourceEndpointDensityKernelSq q (absoluteRootSource f) (absoluteRootSource g) 0 := by
    rw [lintegral_prod (fun z : Point d × Point d => ENNReal.ofReal (v z ^ 2))
      hVM.aemeasurable]
    simp only [sourceEndpointDensityKernelSq, hv_sq, absoluteRootSource_norm_sq,
      Nat.mul_zero, pow_zero, mul_one]
  have hu₂ : Integrable (fun z => u z ^ 2) (volume.prod volume) := by
    apply (lintegral_ofReal_ne_top_iff_integrable (hu.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z => sq_nonneg (u z))).mp
    change (∫⁻ z : Point d × Point d, ENNReal.ofReal (u z ^ 2) ∂volume.prod volume) ≠ ∞
    rw [hUi]
    exact (hU.trans_lt ENNReal.ofReal_lt_top).ne
  have hv₂ : Integrable (fun z => v z ^ 2) (volume.prod volume) := by
    apply (lintegral_ofReal_ne_top_iff_integrable (hv.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z => sq_nonneg (v z))).mp
    change (∫⁻ z : Point d × Point d, ENNReal.ofReal (v z ^ 2) ∂volume.prod volume) ≠ ∞
    rw [hVi]
    exact (hV.trans_lt ENNReal.ofReal_lt_top).ne
  have hu_bound : (∫ z, u z ^ 2 ∂volume.prod volume) ≤
      C * displacementGaussianHeatConstant a 2 * relativeHeatMass Ω hfinite := by
    rw [← hUi, ← ofReal_integral_eq_lintegral_ofReal hu₂
      (Eventually.of_forall fun z => sq_nonneg (u z))] at hU
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (mul_nonneg hC (displacementGaussianHeatConstant_pos a 2).le)
        (relativeHeatMass_nonneg Ω hfinite hpos hd))).mp hU
  have hv_bound : (∫ z, v z ^ 2 ∂volume.prod volume) ≤
      C * displacementGaussianConstant a 0 * weyl d 1 ((d : ℝ) / 2) *
        ∫ x, ‖q.symbol x‖ ^ 2 := by
    rw [← hVi, ← ofReal_integral_eq_lintegral_ofReal hv₂
      (Eventually.of_forall fun z => sq_nonneg (v z))] at hV
    have hW : 0 ≤ weyl d 1 ((d : ℝ) / 2) :=
      (weyl_pos d (by norm_num) (by positivity : (0 : ℝ) < d / 2)).le
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
      (mul_nonneg (mul_nonneg hC (displacementGaussianConstant_pos a 0).le) hW)
        (integral_nonneg fun x => sq_nonneg ‖q.symbol x‖))).mp hV
  have hpoint (z : Point d × Point d) :
      ‖sourceDensityPositionPairing Ω q f g z.1 z.2‖ = u z * v z := by
    simp only [sourceDensityPositionPairing, RCLike.inner_apply, norm_mul, Complex.norm_conj,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    dsimp only [u, v]
    calc
      _ = (Real.sqrt (‖f (physicalMomentum z.1)‖ * ‖g (physicalMomentum z.2)‖) ^ 2) *
          momentumLength (z.2 - z.1) ^ 2 * ‖positionKernel Ω z.1 z.2‖ *
            ‖𝓕 q.symbol (z.1 - z.2)‖ := by
        rw [Real.sq_sqrt (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        ring
      _ = _ := by ring
  have h := nonnegative_product_integrable_and_le_sqrt (volume.prod volume)
    hu.aestronglyMeasurable hv.aestronglyMeasurable hu₂ hv₂ hu₀ hv₀
  simp_rw [hpoint]
  exact ⟨h.1, h.2.trans (mul_le_mul (Real.sqrt_le_sqrt hu_bound)
    (Real.sqrt_le_sqrt hv_bound) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))⟩

end HighDimensionalNeumannPolya
