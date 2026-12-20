module

public import HighDimensionalNeumannPolya.OriginalCutoffNumerator
public import HighDimensionalNeumannPolya.SymbolKernelRows

/-!
The squared-displacement kernel for any actual integrable bounded
spatial density, including the signed cutoff error. Its row and
Hilbert--Schmidt identity hold on all frequency L². Trace cancellation
uses the double commutator and needs no zero-diagonal trace assumption.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace Filter FourierTransform
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def spatialDensitySquareSandwich (q : BoundedSymbol (Point d)) (ε : ℝ≥0) (t : ℝ)
    (l u : BoundedSymbol (Point d)) : FreeL2 d →L[ℂ] FreeL2 d :=
  l.operator volume * momentumDoubleCommutator (supportedMomentumShellTime (d := d) ε t)
    (fourierConjugateSymbol q) * u.operator volume

def spatialDensitySquareRow (q : BoundedSymbol (Point d)) (hq : Integrable q.symbol)
    (ε : ℝ≥0) (t : ℝ) (l u : BoundedSymbol (Point d)) : Point d → FreeL2 d :=
  multiplierSandwichRow l u
    (momentumDoubleCommutatorRow (supportedMomentumShellTime (d := d) ε t)
      (symbolRow q (integrableBoundedSymbol_memLp q hq)))

def spatialDensitySquareKernel (q l u : BoundedSymbol (Point d)) (ξ η : Point d) : ℂ :=
  l.symbol ξ * ((momentumLength (η - ξ) ^ 2 : ℂ) * 𝓕 q.symbol (ξ - η)) * u.symbol η

theorem spatialDensitySquareSandwich_rows
    (q : BoundedSymbol (Point d)) (hq : Integrable q.symbol)
    (hreal : ∀ x, (starRingEnd ℂ) (q.symbol x) = q.symbol x)
    (ε : ℝ≥0) (t : ℝ) (l u : BoundedSymbol (Point d)) (v : FreeL2 d) :
    spatialDensitySquareSandwich q ε t l u v =ᵐ[volume]
      fun ξ => ⟪spatialDensitySquareRow q hq ε t l u ξ, v⟫_ℂ := by
  simpa only [spatialDensitySquareSandwich, spatialDensitySquareRow, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_assoc] using
      multiplierSandwich_rows l u _ _
        (momentumDoubleCommutator_rows _ _ _
          (fourierConjugateSymbol_rows q (integrableBoundedSymbol_memLp q hq) hreal)) v

theorem spatialDensitySquareRow_conj_kernel
    (q : BoundedSymbol (Point d)) (hq : Integrable q.symbol)
    (hreal : ∀ x, (starRingEnd ℂ) (q.symbol x) = q.symbol x)
    (ε : ℝ≥0) (t : ℝ) (l u : BoundedSymbol (Point d))
    (hl : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ < 0 → l.symbol ξ = 0)
    (hu : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ < 0 → u.symbol ξ = 0)
    (ξ : Point d) :
    spatialDensitySquareRow q hq ε t l u ξ =ᵐ[volume]
      fun η => (starRingEnd ℂ) (spatialDensitySquareKernel q l u ξ η) := by
  have h := multiplierSandwichRow_coeFn l u _ _
    (momentumDoubleCommutatorRow_coeFn (supportedMomentumShellTime (d := d) ε t) _ _
      (symbolRow_conj_kernel q (integrableBoundedSymbol_memLp q hq) hq hreal)) ξ
  exact h.trans (Eventually.of_forall fun η => congrArg (starRingEnd ℂ)
    (momentumDoubleCommutator_supported_kernel ε t l u hl hu
      (fun ξ η => 𝓕 q.symbol (ξ - η)) ξ η))

theorem spatialDensitySquareSandwich_kernel_and_hilbertSchmidtSq
    (q : BoundedSymbol (Point d)) (hq : Integrable q.symbol)
    (hreal : ∀ x, (starRingEnd ℂ) (q.symbol x) = q.symbol x)
    (ε : ℝ≥0) (t : ℝ) (l u : BoundedSymbol (Point d))
    (hl : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ < 0 → l.symbol ξ = 0)
    (hu : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ < 0 → u.symbol ξ = 0) :
    (∀ v : FreeL2 d, spatialDensitySquareSandwich q ε t l u v =ᵐ[volume]
      fun ξ => ∫ η, spatialDensitySquareKernel q l u ξ η * v η) ∧
    hilbertSchmidtSq (spatialDensitySquareSandwich q ε t l u) =
      ∫⁻ ξ : Point d, ∫⁻ η : Point d,
        ENNReal.ofReal (‖spatialDensitySquareKernel q l u ξ η‖ ^ 2) :=
  ⟨rows_integralKernel _ _ _ (spatialDensitySquareSandwich_rows q hq hreal ε t l u)
    (spatialDensitySquareRow_conj_kernel q hq hreal ε t l u hl hu),
    hilbertSchmidtSq_of_rows_kernel _ _ _
      (spatialDensitySquareSandwich_rows q hq hreal ε t l u)
      (spatialDensitySquareRow_conj_kernel q hq hreal ε t l u hl hu)⟩

theorem spatialDensitySquareSandwich_trace_zero
    (q : BoundedSymbol (Point d)) (hq : Integrable q.symbol)
    (ε : ℝ≥0) (t : ℝ) (l u : BoundedSymbol (Point d))
    (hl : MemLp l.symbol 2 volume) (hu : MemLp u.symbol 2 volume) :
    IsTraceClass (spatialDensitySquareSandwich q ε t l u) ∧
      operatorTrace (spatialDensitySquareSandwich q ε t l u) = 0 := by
  have hc := (integrableDensity_actualSandwich_trace_and_norm q l u hq hl hu).1
  rw [spatialDensitySquareSandwich, momentumDoubleCommutator_sandwich]
  exact momentumDoubleCommutator_trace_zero _ hc

end HighDimensionalNeumannPolya
