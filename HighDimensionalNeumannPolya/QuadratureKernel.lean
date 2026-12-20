module

public import HighDimensionalNeumannPolya.QuadratureRows
public import HighDimensionalNeumannPolya.QuadratureWindow

/-! Norm approximation of the compression of a Fourier-conjugated
coefficient, via uniform approximation of its rows. -/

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
namespace Quadrature
variable (Q : Quadrature A)
variable (ha : IsCompact A) (m : BoundedSymbol (Point d)) (hi : Integrable m.symbol)
  (hr : ∀ y, (starRingEnd ℂ) (m.symbol y) = m.symbol y)
  {T : Q.space →L[ℂ] Q.space} {δ : ℝ}

def FourierSamples (m : BoundedSymbol (Point d)) (T : Q.space →L[ℂ] Q.space) :=
  Q.Samples T (fun x y => 𝓕 m.symbol (x-y))

def Precision (m : BoundedSymbol (Point d)) (δ : ℝ) :=
  ∀ i j, ∀ x ∈ Q.cell i, ∀ y ∈ Q.cell j,
    ‖𝓕 m.symbol (Q.ξ i-Q.ξ j) - 𝓕 m.symbol (x-y)‖ ≤ δ

include hr in
theorem row_difference (ht : Q.FourierSamples m T) (he : Q.Precision m δ)
    {i : Q.ι} {x : Point d} (hx : x ∈ Q.cell i) :
    ‖Q.row T i - windowRow ha m hi x‖ ≤ δ * ‖windowVector ha‖ := by
  apply windowVector_estimate
  filter_upwards [Q.row_ae ht i,windowRow_coe ha m hi hr (Q.subset _ hx),Q.cover,
    Lp.coeFn_sub (Q.row T i) (windowRow ha m hi x)] with y hy hw hc hs
  rw [hs,Pi.sub_apply,hw]
  constructor
  · intro h
    obtain ⟨j,hj⟩ := hc h
    rw [hy.1 j hj,indicator_of_mem h,← map_sub,Complex.norm_conj]
    exact he i j x hx y hj
  intro h
  rw [hy.2 h,indicator_of_notMem h,sub_zero]

include hr hi in
theorem operator_estimate (ht : Q.FourierSamples m T) (he : Q.Precision m δ)
    (hd : 0 ≤ δ) :
    ‖Q.lift T - windowOperator ha m‖ ≤ δ * ‖windowVector ha‖^2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  rw [show δ * ‖windowVector ha‖^2 * ‖f‖ =
    δ * ‖windowVector ha‖ * ‖f‖ * ‖windowVector ha‖ by ring,sub_apply]
  apply windowVector_estimate
  filter_upwards [Q.lift_ae T f,windowOperator_rows ha m hi hr f,Q.cover,
    Lp.coeFn_sub (Q.lift T f) (windowOperator ha m f)] with x hx hw hc hs
  rw [hs,Pi.sub_apply,hw]
  constructor
  · intro h
    obtain ⟨i,hi'⟩ := hc h
    rw [hx.1 i hi',← inner_sub_left]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (Q.row_difference ha m hi hr ht he hi') (norm_nonneg _))
  intro h
  rw [hx.2 h,windowRow_out ha m hi h,inner_zero_left,sub_zero]

end Quadrature
end HighDimensionalNeumannPolya
