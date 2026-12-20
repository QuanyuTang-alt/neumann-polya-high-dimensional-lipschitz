module

public import HighDimensionalNeumannPolya.SourceAbsoluteOverlap
public import HighDimensionalNeumannPolya.SourcePositionOperators

/-!
Absolute two-kernel pairing with one position projection. Square roots
of endpoint norms reuse the exact displacement and heat normalization.
Only continuity is required for these auxiliary roots; no derivative
of a norm or square root is used.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def absoluteRootSource (f : Point d → ℂ) (y : Point d) : ℂ :=
  (Real.sqrt ‖f y‖ : ℂ)

theorem continuous_absoluteRootSource {f : Point d → ℂ} (hf : Continuous f) :
    Continuous (absoluteRootSource f) :=
  Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hf.norm)

theorem absoluteRootSource_norm_sq (f : Point d → ℂ) (y : Point d) :
    ‖absoluteRootSource f y‖ ^ 2 = ‖f y‖ := by
  rw [absoluteRootSource, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (norm_nonneg _)]

theorem sourceEndpointOverlap_absoluteRoots (f g : Point d → ℂ) (v ξ : Point d) :
    sourceEndpointOverlap (absoluteRootSource f) (absoluteRootSource g) v ξ =
      sourceAbsoluteOverlap f g v ξ := by
  simp only [sourceEndpointOverlap, absoluteRootSource_norm_sq, sourceAbsoluteOverlap]

def sourceAbsolutePositionKernelMoment (Ω : Opens (Point d))
    (f g : Point d → ℂ) (r : ℕ) : ℝ≥0∞ :=
  sourceEndpointPositionKernelSq Ω (absoluteRootSource f) (absoluteRootSource g) r

theorem sourceAbsolutePositionKernelMoment_eq (Ω : Opens (Point d))
    (f g : Point d → ℂ) (r : ℕ) :
    sourceAbsolutePositionKernelMoment Ω f g r =
      ∫⁻ ξ : Point d, ∫⁻ η : Point d, ENNReal.ofReal
        (‖f (physicalMomentum ξ)‖ * ‖g (physicalMomentum η)‖ *
          momentumLength (η - ξ) ^ (2 * r) * ‖positionKernel Ω ξ η‖ ^ 2) := by
  simp only [sourceAbsolutePositionKernelMoment, sourceEndpointPositionKernelSq,
    absoluteRootSource_norm_sq]

theorem sourceAbsolutePositionKernelMoment_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) {f g : Point d → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hi : ∀ v : Point d, Integrable (sourceAbsoluteOverlap f g v))
    {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hm : ∀ v : Point d, (∫ ξ, sourceAbsoluteOverlap f g v ξ) /
      weyl d 1 ((d : ℝ) / 2) ≤ C * Real.exp (-a * momentumLength v ^ 2))
    {r : ℕ} (hr : 1 ≤ r) :
    sourceAbsolutePositionKernelMoment Ω f g r ≤
      ENNReal.ofReal (C * displacementGaussianHeatConstant a r * relativeHeatMass Ω hfinite) := by
  have hi' : ∀ v : Point d,
      Integrable (sourceEndpointOverlap (absoluteRootSource f) (absoluteRootSource g) v) := by
    intro v
    have he : sourceEndpointOverlap (absoluteRootSource f) (absoluteRootSource g) v =
        sourceAbsoluteOverlap f g v := funext (sourceEndpointOverlap_absoluteRoots f g v)
    rw [he]
    exact hi v
  have hm' : ∀ v : Point d, (∫ ξ,
      sourceEndpointOverlap (absoluteRootSource f) (absoluteRootSource g) v ξ) /
      weyl d 1 ((d : ℝ) / 2) ≤ C * Real.exp (-a * momentumLength v ^ 2) := by
    simpa only [sourceEndpointOverlap_absoluteRoots] using hm
  exact (sourceEndpointPositionKernelSq_heat_le Ω hfinite hpos hd
    (continuous_absoluteRootSource hf) (continuous_absoluteRootSource hg) hi' ha hC hm' hr).trans_eq
      (by congr 1; unfold relativeHeatMass; ring)

theorem complexSourcePosition_pairing_norm_le (Ω : Opens (Point d)) {τ : ℝ≥0}
    (hτ : 0 < τ) (f g : Point d → ℂ) (k : PositionKernelKind) (ξ η : Point d) :
    ‖⟪positionKernel Ω ξ η, complexSourcePositionKernel Ω τ f g k ξ η⟫_ℂ‖ ≤
      k.amplitude τ * (‖f (physicalMomentum ξ)‖ * ‖g (physicalMomentum η)‖ *
        momentumLength (η - ξ) ^ (2 * k.degree) * ‖positionKernel Ω ξ η‖ ^ 2) := by
  have he : momentumLength (ξ - η) = momentumLength (η - ξ) := by
    rw [show ξ - η = -(η - ξ) by abel, momentumLength_neg]
  calc
    _ ≤ ‖positionKernel Ω ξ η‖ * ‖complexSourcePositionKernel Ω τ f g k ξ η‖ :=
      norm_inner_le_norm _ _
    _ = ‖f (physicalMomentum ξ)‖ * ‖g (physicalMomentum η)‖ *
        k.coefficient τ (ξ - η) * ‖positionKernel Ω ξ η‖ ^ 2 := by
      simp only [complexSourcePositionKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (k.coefficient_nonneg hτ _)]
      ring
    _ ≤ ‖f (physicalMomentum ξ)‖ * ‖g (physicalMomentum η)‖ *
        (k.amplitude τ * momentumLength (η - ξ) ^ (2 * k.degree)) *
          ‖positionKernel Ω ξ η‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by simpa only [he] using k.coefficient_le hτ (ξ - η))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (sq_nonneg _)
    _ = _ := by ring

theorem complexSourcePosition_pairing_lintegral_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    {f g : Point d → ℂ} (hf : Continuous f) (hg : Continuous g) (k : PositionKernelKind) :
    (∫⁻ z : Point d × Point d, ENNReal.ofReal
      ‖⟪positionKernel Ω z.1 z.2, complexSourcePositionKernel Ω τ f g k z.1 z.2⟫_ℂ‖
        ∂volume.prod volume) ≤
      ENNReal.ofReal (k.amplitude τ) * sourceAbsolutePositionKernelMoment Ω f g k.degree := by
  have hm : Measurable (fun z : Point d × Point d => ENNReal.ofReal
      ‖⟪positionKernel Ω z.1 z.2, complexSourcePositionKernel Ω τ f g k z.1 z.2⟫_ℂ‖) :=
    ENNReal.measurable_ofReal.comp (((measurable_positionKernel_joint Ω hfinite).inner
      (measurable_complexSourcePositionKernel Ω hfinite τ hf hg k)).norm)
  rw [lintegral_prod _ hm.aemeasurable, sourceAbsolutePositionKernelMoment_eq]
  have h := lintegral_mono (μ := volume) fun ξ => lintegral_mono (μ := volume) fun η =>
    (ENNReal.ofReal_le_ofReal
      (complexSourcePosition_pairing_norm_le Ω hτ f g k ξ η)).trans_eq
        (ENNReal.ofReal_mul (k.amplitude_nonneg τ))
  exact h.trans_eq (by simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top])

theorem uniform_complex_source_layer_position_pairing (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N M : ℕ) (k : PositionKernelKind) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ C D : ℝ, 0 ≤ C → 0 ≤ D → ∀ f g : Point d → ℂ,
            ComplexPhysicalSourceSupported ε t f → ComplexPhysicalSourceSupported ε t g →
              ContDiff ℝ 1 f → ContDiff ℝ 1 g →
                ComplexSourcePolynomialControl ε t N C f →
                  ComplexSourcePolynomialControl ε t M D g →
                    ∀ s u : Finset (Fin d),
                      ComplexPhysicalBandSupported s f → ComplexPhysicalBandSupported u g →
                        ∀ n m : ℕ, ∀ τ : ℝ≥0, 0 < τ →
                          (∫⁻ z : Point d × Point d, ENNReal.ofReal
                            ‖⟪positionKernel Ω z.1 z.2, complexSourcePositionKernel Ω τ
                              (physicalComplexSourceLayerPiece ε t n f)
                              (physicalComplexSourceLayerPiece ε t m g) k z.1 z.2⟫_ℂ‖
                                ∂volume.prod volume) ≤
                            ENNReal.ofReal (k.amplitude τ * C * D * ((n : ℝ) + 3) ^ N *
                              ((m : ℝ) + 3) ^ M * K *
                                Real.exp (-fullWeightExponent ε * (max n m : ℕ) / 8 -
                                  (max s.card u.card : ℕ) / 128) * relativeHeatMass Ω hfinite) := by
  obtain ⟨K, hK, D₀, hD₀, h₀⟩ := uniform_complex_source_layer_absolute_overlap ε hT N M
  let a : ℝ := fullWeightExponent ε / 128
  have ha : 0 < a := div_pos (fullWeightExponent_pos ε) (by norm_num)
  refine ⟨K * displacementGaussianHeatConstant a k.degree,
    mul_nonneg hK (displacementGaussianHeatConstant_pos _ _).le, D₀, hD₀, ?_⟩
  intro d hd Ω hfinite hpos t ht htT C D hC hD f g hsf hsg hf hg hc hd' s u hs hu n m τ hτ
  let b := physicalComplexSourceLayerPiece ε t n f
  let c := physicalComplexSourceLayerPiece ε t m g
  let A : ℝ := C * D * ((n : ℝ) + 3) ^ N * ((m : ℝ) + 3) ^ M * K *
    Real.exp (-fullWeightExponent ε * (max n m : ℕ) / 8 - (max s.card u.card : ℕ) / 128)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hb : Continuous b := (contDiff_physicalComplexSourceLayerPiece t n hf).continuous
  have hc' : Continuous c := (contDiff_physicalComplexSourceLayerPiece t m hg).continuous
  have h := h₀ d hd t ht htT C D hC hD f g hsf hsg hf hg hc hd' s u hs hu n m
  have hi : ∀ v : Point d, Integrable (sourceAbsoluteOverlap b c v) := fun v => (h v).1
  have hm : ∀ v : Point d, (∫ ξ, sourceAbsoluteOverlap b c v ξ) /
      weyl d 1 ((d : ℝ) / 2) ≤ A * Real.exp (-a * momentumLength v ^ 2) := by
    intro v
    exact (h v).2.trans_eq (by
      dsimp only [A, a]
      have he : Real.exp (-fullWeightExponent ε * momentumLength v ^ 2 / 128 -
          fullWeightExponent ε * (max n m : ℕ) / 8 - (max s.card u.card : ℕ) / 128) =
        Real.exp (-fullWeightExponent ε * (max n m : ℕ) / 8 -
          (max s.card u.card : ℕ) / 128) *
            Real.exp (-(fullWeightExponent ε / 128) * momentumLength v ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [he]
      ring)
  have hbound := sourceAbsolutePositionKernelMoment_heat_le Ω hfinite hpos (hD₀.trans hd)
    hb hc' hi ha hA hm k.degree_pos
  have hpair := (complexSourcePosition_pairing_lintegral_le Ω hfinite hτ hb hc' k).trans
    (mul_le_mul' (le_refl (ENNReal.ofReal (k.amplitude τ))) hbound)
  rw [← ENNReal.ofReal_mul (k.amplitude_nonneg τ)] at hpair
  exact hpair.trans_eq (by congr 1; dsimp only [A]; ring)

end HighDimensionalNeumannPolya
