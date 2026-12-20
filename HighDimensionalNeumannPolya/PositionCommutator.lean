module

public import HighDimensionalNeumannPolya.PositionKernelRows

/-!
Whole-space commutators with the genuine Fourier position projection.
Their kernel-square integral equals the intrinsic Hilbert--Schmidt
square, including the possible value infinity.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point)

variable {d : ℕ}

def positionCommutator (Ω : Opens (Point d)) (m : BoundedSymbol (Point d)) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  (m.operator volume).comp (positionProjection Ω) -
    (positionProjection Ω).comp (m.operator volume)

def positionCommutatorRow (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (m : BoundedSymbol (Point d))
    (ξ : Point d) : FreeL2 d :=
  (starRingEnd ℂ) (m.symbol ξ) • positionRow Ω hfinite ξ -
    (m.operator volume).adjoint (positionRow Ω hfinite ξ)

def positionCommutatorKernel (Ω : Opens (Point d)) (m : BoundedSymbol (Point d))
    (ξ η : Point d) : ℂ :=
  (m.symbol ξ - m.symbol η) * positionKernel Ω ξ η

theorem positionCommutator_rows (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (m : BoundedSymbol (Point d))
    (f : FreeL2 d) :
    positionCommutator Ω m f =ᵐ[volume]
      fun ξ => ⟪positionCommutatorRow Ω hfinite m ξ, f⟫_ℂ := by
  change (m.operator volume (positionProjection Ω f) -
    positionProjection Ω (m.operator volume f)) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_sub (m.operator volume (positionProjection Ω f))
      (positionProjection Ω (m.operator volume f)),
    m.operator_coeFn volume (positionProjection Ω f),
    positionProjection_rows Ω hfinite f,
    positionProjection_rows Ω hfinite (m.operator volume f)] with ξ hs hm hp hmp
  rw [hs]
  change m.operator volume (positionProjection Ω f) ξ -
    positionProjection Ω (m.operator volume f) ξ = _
  rw [hm, hp, hmp, positionCommutatorRow, inner_sub_left, inner_smul_left,
    starRingEnd_self_apply, ContinuousLinearMap.adjoint_inner_left]

theorem positionCommutatorRow_coeFn (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (m : BoundedSymbol (Point d))
    (ξ : Point d) :
    positionCommutatorRow Ω hfinite m ξ =ᵐ[volume]
      fun η => (starRingEnd ℂ) (positionCommutatorKernel Ω m ξ η) := by
  rw [positionCommutatorRow, m.adjoint_operator]
  filter_upwards [Lp.coeFn_sub
      ((starRingEnd ℂ) (m.symbol ξ) • positionRow Ω hfinite ξ)
      (m.conjugate.operator volume (positionRow Ω hfinite ξ)),
    Lp.coeFn_smul ((starRingEnd ℂ) (m.symbol ξ)) (positionRow Ω hfinite ξ),
    m.conjugate.operator_coeFn volume (positionRow Ω hfinite ξ),
    positionRow_conj_kernel Ω hfinite ξ] with η hs hc hm hp
  rw [hs]
  change ((starRingEnd ℂ) (m.symbol ξ) • positionRow Ω hfinite ξ) η -
    m.conjugate.operator volume (positionRow Ω hfinite ξ) η = _
  rw [hc, hm]
  change (starRingEnd ℂ) (m.symbol ξ) * positionRow Ω hfinite ξ η -
    (starRingEnd ℂ) (m.symbol η) * positionRow Ω hfinite ξ η =
      (starRingEnd ℂ) (positionCommutatorKernel Ω m ξ η)
  rw [hp]
  change (starRingEnd ℂ) (m.symbol ξ) * (starRingEnd ℂ) (positionKernel Ω ξ η) -
    (starRingEnd ℂ) (m.symbol η) * (starRingEnd ℂ) (positionKernel Ω ξ η) =
    (starRingEnd ℂ) ((m.symbol ξ - m.symbol η) * positionKernel Ω ξ η)
  rw [map_mul, map_sub, sub_mul]

theorem positionCommutatorKernel_memLp (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (m : BoundedSymbol (Point d))
    (ξ : Point d) :
    MemLp (fun η => (starRingEnd ℂ) (positionCommutatorKernel Ω m ξ η)) 2 volume :=
  MemLp.ae_eq (positionCommutatorRow_coeFn Ω hfinite m ξ)
    (Lp.memLp (positionCommutatorRow Ω hfinite m ξ))

theorem positionCommutatorRow_eq_integralKernelRow (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (m : BoundedSymbol (Point d))
    (ξ : Point d) :
    positionCommutatorRow Ω hfinite m ξ =
      integralKernelRow (positionCommutatorKernel Ω m ξ)
        (positionCommutatorKernel_memLp Ω hfinite m ξ) := by
  apply Lp.ext
  exact (positionCommutatorRow_coeFn Ω hfinite m ξ).trans
    (integralKernelRow_coeFn _ _).symm

theorem positionCommutator_kernel (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (m : BoundedSymbol (Point d))
    (f : FreeL2 d) :
    positionCommutator Ω m f =ᵐ[volume]
      fun ξ => ∫ η, positionCommutatorKernel Ω m ξ η * f η := by
  simpa only [positionCommutatorRow_eq_integralKernelRow, inner_integralKernelRow]
    using positionCommutator_rows Ω hfinite m f

theorem positionCommutator_hilbertSchmidtSq_eq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (m : BoundedSymbol (Point d)) :
    hilbertSchmidtSq (positionCommutator Ω m) =
      ∫⁻ ξ : Point d, ∫⁻ η : Point d,
        ENNReal.ofReal (‖(m.symbol ξ - m.symbol η) * positionKernel Ω ξ η‖ ^ 2) :=
  hilbertSchmidtSq_eq_lintegral_kernel (positionCommutator Ω m)
    (positionCommutatorKernel Ω m)
    (positionCommutatorKernel_memLp Ω hfinite m)
    (positionCommutator_kernel Ω hfinite m)

end HighDimensionalNeumannPolya.ComplexNeumann
