module

public import HighDimensionalNeumannPolya.PositionKernelMass
public import HighDimensionalNeumannPolya.KernelProductTrace

/-!
The genuine trace of two position-localized multipliers equals the
domain volume times their scalar pairing integral.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def localizedMultiplierRow (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (m : BoundedSymbol (Point d)) (ξ : Point d) :
    FreeL2 d :=
  (starRingEnd ℂ) (m.symbol ξ) • positionRow Ω hfinite ξ

theorem localizedMultiplier_rows (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (m : BoundedSymbol (Point d))
    (f : FreeL2 d) :
    (m.operator volume * positionProjection Ω) f =ᵐ[volume]
      fun ξ => ⟪localizedMultiplierRow Ω hfinite m ξ, f⟫_ℂ := by
  filter_upwards [m.operator_coeFn volume (positionProjection Ω f),
    positionProjection_rows Ω hfinite f] with ξ hm hp
  change m.operator volume (positionProjection Ω f) ξ = _
  rw [hm, hp]
  simp only [localizedMultiplierRow, inner_smul_left, starRingEnd_self_apply]

theorem localizedMultiplierRow_kernel (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (m : BoundedSymbol (Point d)) (ξ : Point d) :
    localizedMultiplierRow Ω hfinite m ξ =ᵐ[volume]
      fun η => (starRingEnd ℂ) (m.symbol ξ * positionKernel Ω ξ η) := by
  filter_upwards [Lp.coeFn_smul ((starRingEnd ℂ) (m.symbol ξ)) (positionRow Ω hfinite ξ),
    positionRow_conj_kernel Ω hfinite ξ] with η hs hp
  change ((starRingEnd ℂ) (m.symbol ξ) • positionRow Ω hfinite ξ) η = _
  rw [hs, Pi.smul_apply, smul_eq_mul, hp, map_mul]

theorem scalar_multiplier_kernel_inner (a b z : ℂ) :
    ⟪a * z, b * z⟫_ℂ = ((starRingEnd ℂ) a * b) * (‖z‖ ^ 2 : ℝ) := by
  rw [RCLike.inner_apply, map_mul]
  calc
    _ = ((starRingEnd ℂ) a * b) * ((starRingEnd ℂ) z * z) := by ring
    _ = _ := by rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

theorem positionMultiplier_pairing_trace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (m n : BoundedSymbol (Point d))
    (hm : Integrable (fun ξ => ‖m.symbol ξ‖ ^ 2))
    (hn : Integrable (fun ξ => ‖n.symbol ξ‖ ^ 2)) :
    IsTraceClass ((m.operator volume * positionProjection Ω).adjoint *
      (n.operator volume * positionProjection Ω)) ∧
    operatorTrace ((m.operator volume * positionProjection Ω).adjoint *
      (n.operator volume * positionProjection Ω)) =
      (domainVolume (Ω : Set (Point d)) : ℂ) *
        ∫ ξ, (starRingEnd ℂ) (m.symbol ξ) * n.symbol ξ := by
  have hA := positionLocalizedMultiplier_isHilbertSchmidt Ω hfinite m hm
  have hB := positionLocalizedMultiplier_isHilbertSchmidt Ω hfinite n hn
  have hK : Measurable (fun z : Point d × Point d => m.symbol z.1 * positionKernel Ω z.1 z.2) :=
    (m.measurable.comp measurable_fst).mul (measurable_positionKernel_joint Ω hfinite)
  have hL : Measurable (fun z : Point d × Point d => n.symbol z.1 * positionKernel Ω z.1 z.2) :=
    (n.measurable.comp measurable_fst).mul (measurable_positionKernel_joint Ω hfinite)
  have htrace := operatorTrace_adjoint_mul_eq_integral_kernel hA hB
    (localizedMultiplierRow Ω hfinite m) (localizedMultiplierRow Ω hfinite n)
    (fun ξ η => m.symbol ξ * positionKernel Ω ξ η)
    (fun ξ η => n.symbol ξ * positionKernel Ω ξ η)
    (localizedMultiplier_rows Ω hfinite m) (localizedMultiplier_rows Ω hfinite n)
    (localizedMultiplierRow_kernel Ω hfinite m) (localizedMultiplierRow_kernel Ω hfinite n) hK hL
  refine ⟨htrace.1, htrace.2.trans ?_⟩
  have hinner (ξ : Point d) :
      (∫ η, ⟪m.symbol ξ * positionKernel Ω ξ η, n.symbol ξ * positionKernel Ω ξ η⟫_ℂ) =
        ((starRingEnd ℂ) (m.symbol ξ) * n.symbol ξ) * (domainVolume (Ω : Set (Point d)) : ℂ) := by
    simp_rw [scalar_multiplier_kernel_inner]
    rw [integral_const_mul, integral_complex_ofReal, positionKernel_norm_sq_integral Ω hfinite ξ]
  simp_rw [hinner]
  rw [integral_mul_const, mul_comm]

end HighDimensionalNeumannPolya
