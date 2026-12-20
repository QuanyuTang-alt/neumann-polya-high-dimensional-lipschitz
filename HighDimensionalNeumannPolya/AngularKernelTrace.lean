module

public import HighDimensionalNeumannPolya.AngularKernelAverage
public import HighDimensionalNeumannPolya.KernelProductTrace

/-!
Measurable traces of angular edges paired with a fixed integral operator.
The product integral is identified almost everywhere from genuine
Hilbert--Schmidt classes; integrability is not inferred from a convention
for the value of a nonintegrable Bochner integral.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def angularSandwichKernel (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ)
    (l u : BoundedSymbol (Point d)) (k : Point d → Point d → ℂ)
    (U : OrthogonalFrame d) (ξ η : Point d) : ℂ :=
  l.symbol ξ *
    ((frameAngularValue ε r a U ξ : ℂ) - (frameAngularValue ε r a U η : ℂ)) *
      k ξ η * u.symbol η

theorem measurable_angularSandwichKernel (ε : ℝ≥0) (r : Point d)
    (a : BoundedContinuousFunction (ℝ × ℝ) ℝ)
    (l u : BoundedSymbol (Point d)) (k : Point d → Point d → ℂ)
    (hkm : Measurable (fun z : Point d × Point d => k z.1 z.2)) :
    Measurable (fun z : OrthogonalFrame d × (Point d × Point d) =>
      angularSandwichKernel ε r a l u k z.1 z.2.1 z.2.2) := by
  have hjoint : Continuous (fun z : OrthogonalFrame d × Point d =>
      frameAngularValue ε r a z.1 z.2) :=
    continuous_frameAngularValue ε r a.continuous
  have hξ : Continuous (fun z : OrthogonalFrame d × (Point d × Point d) =>
      frameAngularValue ε r a z.1 z.2.1) :=
    Continuous.comp (f := fun z : OrthogonalFrame d × (Point d × Point d) => (z.1, z.2.1))
      (g := fun z : OrthogonalFrame d × Point d => frameAngularValue ε r a z.1 z.2)
      hjoint (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hη : Continuous (fun z : OrthogonalFrame d × (Point d × Point d) =>
      frameAngularValue ε r a z.1 z.2.2) :=
    Continuous.comp (f := fun z : OrthogonalFrame d × (Point d × Point d) => (z.1, z.2.2))
      (g := fun z : OrthogonalFrame d × Point d => frameAngularValue ε r a z.1 z.2)
      hjoint (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  exact (((l.measurable.comp (measurable_fst.comp measurable_snd)).mul
    ((Complex.continuous_ofReal.comp hξ).measurable.sub
      (Complex.continuous_ofReal.comp hη).measurable)).mul
        (hkm.comp measurable_snd)).mul
          (u.measurable.comp (measurable_snd.comp measurable_snd))

theorem aestronglyMeasurable_angularCommutator_trace_pairing
    (ε : ℝ≥0) (r : Point d) (a : BoundedContinuousFunction (ℝ × ℝ) ℝ)
    (l u : BoundedSymbol (Point d)) (A : FreeL2 d →L[ℂ] FreeL2 d)
    (row : Point d → FreeL2 d) (k : Point d → Point d → ℂ)
    (hrow : ∀ f, A f =ᵐ[volume] fun ξ => ⟪row ξ, f⟫_ℂ)
    (hk : ∀ ξ, row ξ =ᵐ[volume] fun η => (starRingEnd ℂ) (k ξ η))
    (hkm : Measurable (fun z : Point d × Point d => k z.1 z.2))
    (T : FreeL2 d →L[ℂ] FreeL2 d) (hT : IsHilbertSchmidt T)
    (trow : Point d → FreeL2 d) (tk : Point d → Point d → ℂ)
    (htrow : ∀ f, T f =ᵐ[volume] fun ξ => ⟪trow ξ, f⟫_ℂ)
    (htk : ∀ ξ, trow ξ =ᵐ[volume] fun η => (starRingEnd ℂ) (tk ξ η))
    (htkm : Measurable (fun z : Point d × Point d => tk z.1 z.2))
    (hS : ∀ᵐ U ∂frameAverage d, IsHilbertSchmidt ((l.operator volume).comp
      ((multiplierCommutator (frameAngularSymbol ε r a U) A).comp (u.operator volume)))) :
    AEStronglyMeasurable (fun U : OrthogonalFrame d =>
      operatorTrace (T.adjoint * ((l.operator volume).comp
        ((multiplierCommutator (frameAngularSymbol ε r a U) A).comp (u.operator volume)))))
          (frameAverage d) := by
  let F (z : OrthogonalFrame d × (Point d × Point d)) : ℂ :=
    ⟪tk z.2.1 z.2.2, angularSandwichKernel ε r a l u k z.1 z.2.1 z.2.2⟫_ℂ
  have hm : Measurable F :=
    (htkm.comp measurable_snd).inner (measurable_angularSandwichKernel ε r a l u k hkm)
  have hmeas : StronglyMeasurable (fun U : OrthogonalFrame d =>
      ∫ z : Point d × Point d, F (U, z) ∂volume.prod volume) :=
    hm.stronglyMeasurable.integral_prod_right'
  apply hmeas.aestronglyMeasurable.congr
  filter_upwards [hS] with U hU
  let K := angularSandwichKernel ε r a l u k U
  have hKU : Measurable (Function.uncurry K) :=
    Measurable.comp
      (g := fun z : OrthogonalFrame d × (Point d × Point d) =>
        angularSandwichKernel ε r a l u k z.1 z.2.1 z.2.2)
      (f := fun z : Point d × Point d => (U, z))
      (measurable_angularSandwichKernel ε r a l u k hkm)
      (measurable_const.prodMk measurable_id)
  have hrows := multiplierSandwich_rows l u _
    (multiplierCommutatorRow (frameAngularSymbol ε r a U) row)
    (multiplierCommutator_rows _ A row hrow)
  have hkrows := multiplierSandwichRow_coeFn l u _
    (fun ξ η => ((frameAngularSymbol ε r a U).symbol ξ -
      (frameAngularSymbol ε r a U).symbol η) * k ξ η)
    (multiplierCommutatorRow_coeFn _ row k hk)
  have hKrows : ∀ ξ, multiplierSandwichRow l u
      (multiplierCommutatorRow (frameAngularSymbol ε r a U) row) ξ =ᵐ[volume]
        fun η => (starRingEnd ℂ) (K ξ η) := by
    intro ξ
    simpa only [K, angularSandwichKernel, frameAngularSymbol, mul_assoc] using hkrows ξ
  have ht := operatorTrace_adjoint_mul_eq_integral_kernel hT hU trow _ tk K
    htrow hrows htk hKrows htkm hKU
  have hi := kernel_pairing_integrable hT hU trow _ tk K
    htrow hrows htk hKrows htkm hKU
  exact (integral_prod _ hi).trans ht.2.symm

end HighDimensionalNeumannPolya
