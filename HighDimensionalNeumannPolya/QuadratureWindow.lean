module

public import HighDimensionalNeumannPolya.SymbolKernelRows
public import HighDimensionalNeumannPolya.IntegrableDensitySandwich
public import HighDimensionalNeumannPolya.QuadratureIntegral

/-! Compress spatial coefficients to an arbitrary compact frequency
window. The rows of the compressed operator vanish off the window. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter Metric
open scoped Topology
variable {A : Set (Point d)}

def windowSymbol (ha : IsCompact A) : BoundedSymbol (Point d) where
  symbol := A.indicator (fun _ => 1)
  measurable := measurable_const.indicator ha.measurableSet
  bound := 1
  norm_le x := by by_cases hx : x ∈ A <;> simp [hx]

def windowVector (ha : IsCompact A) : FreeL2 d :=
  indicatorConstLp 2 ha.measurableSet ha.measure_lt_top.ne (1:ℂ)

def windowOperator (ha : IsCompact A) (m : BoundedSymbol (Point d)) :=
  (windowSymbol ha).operator volume * fourierConjugateSymbol m * (windowSymbol ha).operator volume

def windowRow (ha : IsCompact A) (m : BoundedSymbol (Point d)) (hi : Integrable m.symbol) :=
  multiplierSandwichRow (windowSymbol ha) (windowSymbol ha)
    (symbolRow m (integrableBoundedSymbol_memLp m hi))

variable (ha : IsCompact A) (m : BoundedSymbol (Point d)) (hi : Integrable m.symbol)
  (hr : ∀ y, (starRingEnd ℂ) (m.symbol y) = m.symbol y)

theorem windowVector_coe : ⇑(windowVector ha) =ᵐ[volume] A.indicator (fun _ => 1) :=
  indicatorConstLp_coeFn

include hr in
theorem windowOperator_rows (f : FreeL2 d) : windowOperator ha m f =ᵐ[volume]
    fun ξ => ⟪windowRow ha m hi ξ, f⟫_ℂ :=
  multiplierSandwich_rows _ _ _ _ (fourierConjugateSymbol_rows m _ hr) f

include hr in
theorem windowRow_coe {x : Point d} (hx : x ∈ A) :
    ⇑(windowRow ha m hi x) =ᵐ[volume]
      A.indicator (fun y => (starRingEnd ℂ) (𝓕 m.symbol (x-y))) := by
  refine (multiplierSandwichRow_coeFn _ _ _ _ (symbolRow_conj_kernel m _ hi hr) x).trans ?_
  filter_upwards with y
  by_cases hy : y ∈ A <;> simp [windowSymbol,hx,hy]

theorem windowRow_out {x : Point d} (hx : x ∉ A) : windowRow ha m hi x = 0 := by
  simp [windowRow,multiplierSandwichRow,windowSymbol,hx]

theorem windowVector_estimate {f : FreeL2 d} {r : ℝ}
    (h : ∀ᵐ x ∂volume, (x ∈ A → ‖f x‖ ≤ r) ∧ (x ∉ A → f x = 0)) :
    ‖f‖ ≤ r * ‖windowVector ha‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [h,windowVector_coe ha] with x hx he
  rw [he]
  by_cases hA : x ∈ A
  · simpa only [indicator_of_mem hA,norm_one,mul_one] using hx.1 hA
  rw [hx.2 hA,indicator_of_notMem hA,norm_zero,mul_zero]

end HighDimensionalNeumannPolya
