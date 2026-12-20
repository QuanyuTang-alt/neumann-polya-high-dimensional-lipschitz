module

public import HighDimensionalNeumannPolya.AngularKernelAverage

/-! Measurability of the intrinsic square of the actual angular edge. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem measurable_angularCommutator_hilbertSchmidtSq
    (ε : ℝ≥0) (r : Point d) (a : BoundedContinuousFunction (ℝ × ℝ) ℝ)
    (l u : BoundedSymbol (Point d)) (A : FreeL2 d →L[ℂ] FreeL2 d)
    (row : Point d → FreeL2 d) (k : Point d → Point d → ℂ)
    (hrow : ∀ f, A f =ᵐ[volume] fun ξ => ⟪row ξ, f⟫_ℂ)
    (hk : ∀ ξ, row ξ =ᵐ[volume] fun η => (starRingEnd ℂ) (k ξ η))
    (hkm : Measurable (fun z : Point d × Point d => k z.1 z.2)) :
    Measurable (fun U : OrthogonalFrame d => hilbertSchmidtSq ((l.operator volume).comp
      ((multiplierCommutator (frameAngularSymbol ε r a U) A).comp (u.operator volume)))) := by
  let F (U : OrthogonalFrame d) (z : Point d × Point d) :=
    ENNReal.ofReal (‖l.symbol z.1 *
      ((frameAngularValue ε r a U z.1 : ℂ) - (frameAngularValue ε r a U z.2 : ℂ)) *
        k z.1 z.2 * u.symbol z.2‖ ^ 2)
  have hjoint : Continuous (fun z : OrthogonalFrame d × Point d =>
      frameAngularValue ε r a z.1 z.2) :=
    continuous_frameAngularValue (d := d) ε r (a := a) a.continuous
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
  have hm : Measurable (fun z : OrthogonalFrame d × (Point d × Point d) => F z.1 z.2) :=
    ENNReal.measurable_ofReal.comp
      (((((l.measurable.comp (measurable_fst.comp measurable_snd)).mul
        ((Complex.continuous_ofReal.comp hξ).measurable.sub
          (Complex.continuous_ofReal.comp hη).measurable)).mul
        (hkm.comp measurable_snd)).mul
        (u.measurable.comp (measurable_snd.comp measurable_snd))).norm.pow_const 2)
  have he (U : OrthogonalFrame d) :
      hilbertSchmidtSq ((l.operator volume).comp
        ((multiplierCommutator (frameAngularSymbol ε r a U) A).comp (u.operator volume))) =
          ∫⁻ z : Point d × Point d, F U z ∂volume.prod volume := by
    have hUF : Measurable (fun z : Point d × Point d => F U z) :=
      Measurable.comp
        (g := fun z : OrthogonalFrame d × (Point d × Point d) => F z.1 z.2)
        (f := fun z : Point d × Point d => (U, z))
        hm (measurable_const.prodMk measurable_id)
    rw [multiplierSandwich_hilbertSchmidtSq_eq l u _
      (multiplierCommutatorRow (frameAngularSymbol ε r a U) row) _
      (multiplierCommutator_rows _ A row hrow)
      (multiplierCommutatorRow_coeFn _ row k hk),
      lintegral_prod _ hUF.aemeasurable]
    simp only [F, frameAngularSymbol, mul_assoc]
  simp_rw [he]
  exact hm.lintegral_prod_right'

end HighDimensionalNeumannPolya
