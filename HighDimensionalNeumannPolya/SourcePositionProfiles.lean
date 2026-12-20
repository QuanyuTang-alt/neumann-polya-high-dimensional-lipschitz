module

public import HighDimensionalNeumannPolya.SourceLayerKernelHeat
public import HighDimensionalNeumannPolya.SupportedPositionProfiles

/-!
Literal complex-source kernels for L, L_tau, and L - L_tau. The error
kernel retains its tau/2 amplitude, hence its square retains tau²/4.
The layer and angular gains are proved uniformly for all three profiles.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def complexSourcePositionKernel (Ω : Opens (Point d)) (τ : ℝ≥0)
    (f g : Point d → ℂ) (k : PositionKernelKind) (ξ η : Point d) : ℂ :=
  f (physicalMomentum ξ) *
    ((k.coefficient τ (ξ - η) : ℂ) * positionKernel Ω ξ η) * g (physicalMomentum η)

theorem complexSourcePositionKernel_norm_sq (Ω : Opens (Point d)) {τ : ℝ≥0}
    (hτ : 0 < τ) (f g : Point d → ℂ) (k : PositionKernelKind) (ξ η : Point d) :
    ‖complexSourcePositionKernel Ω τ f g k ξ η‖ ^ 2 =
      ‖f (physicalMomentum ξ)‖ ^ 2 * ‖g (physicalMomentum η)‖ ^ 2 *
        k.coefficient τ (ξ - η) ^ 2 * ‖positionKernel Ω ξ η‖ ^ 2 := by
  simp only [complexSourcePositionKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (k.coefficient_nonneg hτ _)]
  ring

theorem complexSourcePositionKernel_norm_sq_le (Ω : Opens (Point d)) {τ : ℝ≥0}
    (hτ : 0 < τ) (f g : Point d → ℂ) (k : PositionKernelKind) (ξ η : Point d) :
    ‖complexSourcePositionKernel Ω τ f g k ξ η‖ ^ 2 ≤ k.amplitude τ ^ 2 *
      (‖f (physicalMomentum ξ)‖ ^ 2 * ‖g (physicalMomentum η)‖ ^ 2 *
        momentumLength (η - ξ) ^ (2 * (2 * k.degree)) * ‖positionKernel Ω ξ η‖ ^ 2) := by
  rw [complexSourcePositionKernel_norm_sq Ω hτ f g k ξ η]
  have hq := pow_le_pow_left₀ (k.coefficient_nonneg hτ (ξ - η)) (k.coefficient_le hτ (ξ - η)) 2
  rw [mul_pow, ← pow_mul] at hq
  have hneg : momentumLength (ξ - η) = momentumLength (η - ξ) := by
    rw [show ξ - η = -(η - ξ) by abel, momentumLength_neg]
  rw [hneg, show 2 * k.degree * 2 = 2 * (2 * k.degree) by omega] at hq
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hq (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      (sq_nonneg _)).trans_eq (by ring)

def complexSourcePositionKernelSq (Ω : Opens (Point d)) (τ : ℝ≥0)
    (f g : Point d → ℂ) (k : PositionKernelKind) : ℝ≥0∞ :=
  ∫⁻ ξ : Point d, ∫⁻ η : Point d,
    ENNReal.ofReal (‖complexSourcePositionKernel Ω τ f g k ξ η‖ ^ 2)

theorem complexSourcePositionKernelSq_le (Ω : Opens (Point d)) {τ : ℝ≥0}
    (hτ : 0 < τ) (f g : Point d → ℂ) (k : PositionKernelKind) :
    complexSourcePositionKernelSq Ω τ f g k ≤
      ENNReal.ofReal (k.amplitude τ ^ 2) * sourceEndpointPositionKernelSq Ω f g (2 * k.degree) := by
  have h := lintegral_mono (μ := volume) fun ξ => lintegral_mono (μ := volume) fun η =>
    (ENNReal.ofReal_le_ofReal
      (complexSourcePositionKernel_norm_sq_le Ω hτ f g k ξ η)).trans_eq
        (ENNReal.ofReal_mul (sq_nonneg (k.amplitude τ)))
  refine h.trans_eq ?_
  unfold sourceEndpointPositionKernelSq
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem uniform_complex_source_layer_position_profiles (ε : ℝ≥0) {T : ℝ}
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
                          complexSourcePositionKernelSq Ω τ
                            (physicalComplexSourceLayerPiece ε t n f)
                            (physicalComplexSourceLayerPiece ε t m g) k ≤
                              ENNReal.ofReal (k.amplitude τ ^ 2 * C ^ 2 * D ^ 2 *
                                ((n : ℝ) + 3) ^ (2 * N) * ((m : ℝ) + 3) ^ (2 * M) * K *
                                  Real.exp (-fullWeightExponent ε * (max n m : ℕ) / 4 -
                                    (max s.card u.card : ℕ) / 64) * relativeHeatMass Ω hfinite) := by
  have hr : 1 ≤ 2 * k.degree := by have h := k.degree_pos; omega
  obtain ⟨K, hK, D₀, hD₀, h₀⟩ := uniform_complex_source_layer_position_kernel ε hT N M hr
  refine ⟨K, hK, D₀, hD₀, ?_⟩
  intro d hd Ω hfinite hpos t ht htT C D hC hD f g hsf hsg hf hg hfc hgc s u hbs hbu n m τ hτ
  have hk := h₀ d hd Ω hfinite hpos t ht htT C D hC hD f g hsf hsg hf hg hfc hgc s u hbs hbu n m
  have h := (complexSourcePositionKernelSq_le Ω hτ
    (physicalComplexSourceLayerPiece ε t n f) (physicalComplexSourceLayerPiece ε t m g) k).trans
      (mul_le_mul' (le_refl (ENNReal.ofReal (k.amplitude τ ^ 2))) hk)
  rw [← ENNReal.ofReal_mul (sq_nonneg (k.amplitude τ))] at h
  exact h.trans_eq (by congr 1; ring)

end HighDimensionalNeumannPolya
