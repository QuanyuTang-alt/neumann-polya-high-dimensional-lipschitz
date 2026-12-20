module

public import HighDimensionalNeumannPolya.SharpVarianceTrace
public import HighDimensionalNeumannPolya.TraceDiagonalExpansion

/-! Exact free integrals as traces of C times a bounded multiplier. -/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem operatorTrace_sharpC_multiplier (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (m : BoundedSymbol (Point d)) :
    operatorTrace (sharpC Ω * m.operator volume) =
      (domainVolume (Ω : Set (Point d)) : ℂ) *
        ∫ ξ, (positiveShell d 0 ξ : ℂ) * m.symbol ξ := by
  let K := sharpRootSymbol d
  let n := boundedSymbolMul m K
  have hn : Integrable (fun ξ => ‖n.symbol ξ‖ ^ 2) := by
    apply boundedSymbol_norm_sq_integrable_of_support _ (shellSupportRadius d 0)
    intro ξ hξ
    have hle : shellX d 0 ξ ≤ 0 := le_of_not_gt fun hp => hξ (shellX_pos_mem_closedBall _ _ _ hp)
    simp only [n, boundedSymbolMul, K, sharpRootSymbol, shellProfileSymbol,
      Real.sqrt_eq_zero_of_nonpos hle, Complex.ofReal_zero, mul_zero]
  have hK : Integrable (fun ξ => ‖K.symbol ξ‖ ^ 2) :=
    shellProfileSymbol_norm_sq_integrable _ _ _
  have ht := (positionMultiplier_pairing_trace Ω hfinite K n hK hn).2
  have he : (K.operator volume * positionProjection Ω).adjoint =
      positionProjection Ω * sharpK d := by
    change (sharpK d * positionProjection Ω).adjoint = _
    rw [sharp_adjoint_mul, (sharpK_selfAdjoint d).adjoint_eq,
      (positionProjection_selfAdjoint Ω).adjoint_eq]
  have hn' : n.operator volume = m.operator volume * sharpK d :=
    boundedSymbolMul_operator volume m K
  rw [he, hn', mul_assoc (m.operator volume) (sharpK d), ← mul_assoc] at ht
  rw [operatorTrace_sharpC_mul Ω hfinite, ht]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ξ => by
    simp only [n, boundedSymbolMul, K, sharpRootSymbol, shellProfileSymbol, Complex.conj_ofReal]
    rw [mul_left_comm, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt', mul_comm]
    rfl

theorem BoundedSymbol.realDiagonal_integral (m : BoundedSymbol (Point d)) (u : FreeL2 d) :
    Integrable (fun ξ => (m.symbol ξ).re * ‖u ξ‖ ^ 2) ∧
      realDiagonal (m.operator volume) u = ∫ ξ, (m.symbol ξ).re * ‖u ξ‖ ^ 2 := by
  have hi := L2.integrable_inner (𝕜 := ℂ) u (m.operator volume u)
  have he : (fun ξ => (⟪u ξ, m.operator volume u ξ⟫_ℂ).re) =ᵐ[volume]
      fun ξ => (m.symbol ξ).re * ‖u ξ‖ ^ 2 := by
    filter_upwards [m.operator_coeFn volume u] with ξ hξ
    rw [hξ]
    change RCLike.re (⟪u ξ, m.symbol ξ • u ξ⟫_ℂ) = RCLike.re (m.symbol ξ) * ‖u ξ‖ ^ 2
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp only [RCLike.mul_re, RCLike.re_ofReal_pow, RCLike.im_ofReal_pow, mul_zero, sub_zero]
  refine ⟨hi.re.congr he, ?_⟩
  rw [realDiagonal, L2.inner_def]
  exact (integral_re hi).symm.trans (integral_congr_ae he)

theorem sharpX_realDiagonal_integral (u : FreeL2 d) :
    Integrable (fun ξ => positiveShell d 0 ξ * ‖u ξ‖ ^ 2) ∧
      realDiagonal (sharpX d) u = ∫ ξ, positiveShell d 0 ξ * ‖u ξ‖ ^ 2 :=
  (shellPositiveSymbol 0).realDiagonal_integral u

theorem sharpX_norm_sq_integral (u : FreeL2 d) :
    Integrable (fun ξ => positiveShell d 0 ξ ^ 2 * ‖u ξ‖ ^ 2) ∧
      ‖sharpX d u‖ ^ 2 = ∫ ξ, positiveShell d 0 ξ ^ 2 * ‖u ξ‖ ^ 2 := by
  have he : (fun ξ => ‖sharpX d u ξ‖ ^ 2) =ᵐ[volume]
      fun ξ => positiveShell d 0 ξ ^ 2 * ‖u ξ‖ ^ 2 := by
    filter_upwards [(shellPositiveSymbol 0).operator_coeFn volume u] with ξ hξ
    rw [sharpX, hξ, norm_mul, mul_pow]
    simp only [shellPositiveSymbol, Complex.norm_real, Real.norm_eq_abs, sq_abs, positiveShell]
  exact ⟨(integrable_norm_sq (sharpX d u)).congr he,
    (freeL2_norm_sq_integral _).symm.trans (integral_congr_ae he)⟩

end HighDimensionalNeumannPolya
