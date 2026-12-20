module

public import HighDimensionalNeumannPolya.SpatialDensitySquareKernel
public import HighDimensionalNeumannPolya.SourceEndpointHeat

/-!
Gaussian endpoint overlap estimates for a genuine integrable bounded
spatial density. Plancherel supplies its spatial L² mass. In particular,
the cutoff error need not be a characteristic function, and no heat
content or Hilbert--Schmidt comparison is assumed for that error.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace Filter FourierTransform
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem integrableDensity_fourier_sq_mass
    (q : BoundedSymbol (Point d)) (hq : Integrable q.symbol) :
    Integrable (fun v => ‖𝓕 q.symbol v‖ ^ 2) ∧
      (∫ v, ‖𝓕 q.symbol v‖ ^ 2) = ∫ x, ‖q.symbol x‖ ^ 2 := by
  have hq₂ := integrableBoundedSymbol_memLp q hq
  let u : FreeL2 d := hq₂.toLp q.symbol
  have hu : (u : Point d → ℂ) =ᵐ[volume] q.symbol := hq₂.coeFn_toLp
  have hF : (𝓕 u : FreeL2 d) =ᵐ[volume] 𝓕 q.symbol := by
    refine (fourierL2_ae_eq_integral u (hq.congr hu.symm)).trans ?_
    exact Eventually.of_forall fun v => Real.fourier_congr_ae hu v
  have hFi : Integrable (fun v => ‖𝓕 q.symbol v‖ ^ 2) :=
    (integrable_norm_sq (𝓕 u)).congr (hF.fun_comp fun z => ‖z‖ ^ 2)
  refine ⟨hFi, ?_⟩
  calc
    _ = ∫ v, ‖(𝓕 u : FreeL2 d) v‖ ^ 2 :=
      integral_congr_ae (hF.fun_comp fun z => ‖z‖ ^ 2).symm
    _ = ‖𝓕 u‖ ^ 2 := freeL2_norm_sq_integral _
    _ = ‖u‖ ^ 2 := by rw [Lp.norm_fourier_eq]
    _ = ∫ x, ‖u x‖ ^ 2 := (freeL2_norm_sq_integral _).symm
    _ = _ := integral_congr_ae (hu.fun_comp fun z => ‖z‖ ^ 2)

def sourceEndpointDensityKernelSq (q : BoundedSymbol (Point d))
    (f g : Point d → ℂ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ ξ : Point d, ∫⁻ η : Point d, ENNReal.ofReal
    (‖f (physicalMomentum ξ)‖ ^ 2 * ‖g (physicalMomentum η)‖ ^ 2 *
      momentumLength (η - ξ) ^ (2 * n) * ‖𝓕 q.symbol (ξ - η)‖ ^ 2)

theorem sourceEndpointDensityKernelSq_eq_displacement
    (q : BoundedSymbol (Point d)) (hq : Integrable q.symbol)
    (hreal : ∀ x, (starRingEnd ℂ) (q.symbol x) = q.symbol x)
    {f g : Point d → ℂ} (hf : Continuous f) (hg : Continuous g) (n : ℕ) :
    sourceEndpointDensityKernelSq q f g n =
      ∫⁻ v : Point d, ∫⁻ ξ : Point d, ENNReal.ofReal
        (sourceEndpointOverlap f g v ξ * momentumLength v ^ (2 * n) *
          ‖𝓕 q.symbol v‖ ^ 2) := by
  unfold sourceEndpointDensityKernelSq
  have hshift (ξ : Point d) :
      (∫⁻ η : Point d, ENNReal.ofReal
        (‖f (physicalMomentum ξ)‖ ^ 2 * ‖g (physicalMomentum η)‖ ^ 2 *
          momentumLength (η - ξ) ^ (2 * n) * ‖𝓕 q.symbol (ξ - η)‖ ^ 2)) =
        ∫⁻ v : Point d, ENNReal.ofReal
          (sourceEndpointOverlap f g v ξ * momentumLength v ^ (2 * n) *
            ‖𝓕 q.symbol v‖ ^ 2) := by
    rw [← lintegral_add_left_eq_self (μ := volume) (fun η : Point d => ENNReal.ofReal
      (‖f (physicalMomentum ξ)‖ ^ 2 * ‖g (physicalMomentum η)‖ ^ 2 *
        momentumLength (η - ξ) ^ (2 * n) * ‖𝓕 q.symbol (ξ - η)‖ ^ 2)) ξ]
    apply lintegral_congr
    intro v
    have he : ‖𝓕 q.symbol (ξ - (ξ + v))‖ = ‖𝓕 q.symbol v‖ := by
      rw [← Complex.norm_conj, conj_fourier_realSymbol q hreal,
        add_sub_cancel_left]
    simp only [add_sub_cancel_left, sourceEndpointOverlap, he]
  simp_rw [hshift]
  apply lintegral_lintegral_swap
  have hF := continuous_fourierIntegral hq
  exact (ENNReal.measurable_ofReal.comp
    ((((measurable_sourceEndpointOverlap_joint hf hg).comp measurable_swap).mul
      ((continuous_momentumLength.pow (2 * n)).measurable.comp measurable_snd)).mul
        ((hF.measurable.comp measurable_snd).norm.pow_const 2))).aemeasurable

theorem sourceEndpointDensityKernelSq_le_spatial_mass
    (q : BoundedSymbol (Point d)) (hq : Integrable q.symbol)
    (hreal : ∀ x, (starRingEnd ℂ) (q.symbol x) = q.symbol x)
    (hd : 4 ≤ d) {f g : Point d → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hi : ∀ v : Point d, Integrable (sourceEndpointOverlap f g v))
    {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hm : ∀ v : Point d, (∫ ξ, sourceEndpointOverlap f g v ξ) /
      weyl d 1 ((d : ℝ) / 2) ≤ C * Real.exp (-a * momentumLength v ^ 2)) (n : ℕ) :
    sourceEndpointDensityKernelSq q f g n ≤
      ENNReal.ofReal (C * displacementGaussianConstant a n *
        weyl d 1 ((d : ℝ) / 2) * ∫ x, ‖q.symbol x‖ ^ 2) := by
  have hW : 0 < weyl d 1 ((d : ℝ) / 2) :=
    weyl_pos d (by norm_num) (by positivity : (0 : ℝ) < d / 2)
  have hK := (displacementGaussianConstant_pos a n).le
  rw [sourceEndpointDensityKernelSq_eq_displacement q hq hreal hf hg n]
  have hinner (v : Point d) :
      (∫⁻ ξ : Point d, ENNReal.ofReal
        (sourceEndpointOverlap f g v ξ * momentumLength v ^ (2 * n) *
          ‖𝓕 q.symbol v‖ ^ 2)) ≤
        ENNReal.ofReal (C * displacementGaussianConstant a n *
          weyl d 1 ((d : ℝ) / 2) * ‖𝓕 q.symbol v‖ ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (((hi v).mul_const _).mul_const _)
      (Eventually.of_forall fun ξ => mul_nonneg
        (mul_nonneg (sourceEndpointOverlap_nonneg f g v ξ)
          (pow_nonneg (momentumLength_nonneg v) _)) (sq_nonneg _)),
      integral_mul_const, integral_mul_const]
    apply ENNReal.ofReal_le_ofReal
    have hm' := (div_le_iff₀ hW).mp (hm v)
    have hbound : (∫ ξ, sourceEndpointOverlap f g v ξ) *
        momentumLength v ^ (2 * n) ≤
          C * displacementGaussianConstant a n * weyl d 1 ((d : ℝ) / 2) := by
      calc
        _ ≤ (C * Real.exp (-a * momentumLength v ^ 2) *
            weyl d 1 ((d : ℝ) / 2)) * momentumLength v ^ (2 * n) :=
          mul_le_mul_of_nonneg_right hm' (pow_nonneg (momentumLength_nonneg v) _)
        _ = (C * weyl d 1 ((d : ℝ) / 2)) *
            (momentumLength v ^ (2 * n) * Real.exp (-a * momentumLength v ^ 2)) := by ring
        _ ≤ (C * weyl d 1 ((d : ℝ) / 2)) * displacementGaussianConstant a n :=
          mul_le_mul_of_nonneg_left (momentum_pow_scaledGaussian_le_constant ha n v)
            (mul_nonneg hC hW.le)
        _ = _ := by ring
    exact mul_le_mul_of_nonneg_right hbound (sq_nonneg _)
  refine (lintegral_mono hinner).trans_eq ?_
  obtain ⟨hFi, hmass⟩ := integrableDensity_fourier_sq_mass q hq
  rw [← ofReal_integral_eq_lintegral_ofReal (hFi.const_mul _)
    (Eventually.of_forall fun v => mul_nonneg
      (mul_nonneg (mul_nonneg hC hK) hW.le) (sq_nonneg _)),
    integral_const_mul, hmass]

theorem spatialDensitySquareSandwich_hilbertSchmidtSq_le
    (q : BoundedSymbol (Point d)) (hq : Integrable q.symbol)
    (hreal : ∀ x, (starRingEnd ℂ) (q.symbol x) = q.symbol x)
    (hd : 4 ≤ d) (ε : ℝ≥0) (t : ℝ) (l u : BoundedSymbol (Point d))
    (hl : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ < 0 → l.symbol ξ = 0)
    (hu : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ < 0 → u.symbol ξ = 0)
    {f g : Point d → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hlf : ∀ ξ, l.symbol ξ = f (physicalMomentum ξ))
    (hug : ∀ ξ, u.symbol ξ = g (physicalMomentum ξ))
    (hi : ∀ v : Point d, Integrable (sourceEndpointOverlap f g v))
    {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hm : ∀ v : Point d, (∫ ξ, sourceEndpointOverlap f g v ξ) /
      weyl d 1 ((d : ℝ) / 2) ≤ C * Real.exp (-a * momentumLength v ^ 2)) :
    IsHilbertSchmidt (spatialDensitySquareSandwich q ε t l u) ∧
      hilbertSchmidtSq (spatialDensitySquareSandwich q ε t l u) ≤
        ENNReal.ofReal (C * displacementGaussianConstant a 2 *
          weyl d 1 ((d : ℝ) / 2) * ∫ x, ‖q.symbol x‖ ^ 2) := by
  have he : hilbertSchmidtSq (spatialDensitySquareSandwich q ε t l u) =
      sourceEndpointDensityKernelSq q f g 2 := by
    rw [(spatialDensitySquareSandwich_kernel_and_hilbertSchmidtSq q hq hreal
      ε t l u hl hu).2]
    apply lintegral_congr
    intro ξ
    apply lintegral_congr
    intro η
    simp only [spatialDensitySquareKernel, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, hlf, hug]
    congr 1
    ring
  have hb := sourceEndpointDensityKernelSq_le_spatial_mass q hq hreal hd hf hg hi ha hC hm 2
  rw [← he] at hb
  exact ⟨hb.trans_lt ENNReal.ofReal_lt_top, hb⟩

end HighDimensionalNeumannPolya
