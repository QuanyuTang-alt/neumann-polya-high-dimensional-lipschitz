module

public import HighDimensionalNeumannPolya.SupportedProjectionKernelTrace

/-!
The actual q_tau P kernel is retained in angular symmetrization.
Swapping the two momentum variables reverses the angular difference
and exchanges the endpoint multipliers. Both kernel integrals are
integrable before the swap is used.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def dampedPositionKernel (Ω : Opens (Point d)) (τ : ℝ≥0) (ξ η : Point d) : ℂ :=
  (dampedDisplacement τ (momentumLength (ξ - η) ^ 2) : ℂ) * positionKernel Ω ξ η

theorem measurable_dampedPositionKernel (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (τ : ℝ≥0) :
    Measurable (fun z : Point d × Point d => dampedPositionKernel Ω τ z.1 z.2) := by
  have hq : Continuous (fun z : Point d × Point d =>
      dampedDisplacement τ (momentumLength (z.1 - z.2) ^ 2)) := by
    unfold dampedDisplacement
    exact (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul
      ((continuous_momentumLength.comp (continuous_fst.sub continuous_snd)).pow 2)))).div_const _
  exact (Complex.continuous_ofReal.measurable.comp hq.measurable).mul
    (measurable_positionKernel_joint Ω hfinite)

def dampedAngularProjectionIntegrand (Ω : Opens (Point d)) (τ : ℝ≥0)
    (a m n : BoundedSymbol (Point d)) (ξ η : Point d) : ℂ :=
  ⟪positionKernel Ω ξ η,
    m.symbol ξ * ((a.symbol ξ - a.symbol η) * dampedPositionKernel Ω τ ξ η) *
      n.symbol η⟫_ℂ

theorem dampedAngularProjectionIntegrand_swap (Ω : Opens (Point d)) (τ : ℝ≥0)
    (a m n : BoundedSymbol (Point d)) (ξ η : Point d) :
    dampedAngularProjectionIntegrand Ω τ a m n η ξ =
      -dampedAngularProjectionIntegrand Ω τ a n m ξ η := by
  have hq : momentumLength (η - ξ) = momentumLength (ξ - η) := by
    unfold momentumLength
    rw [norm_sub_rev]
  simp only [dampedAngularProjectionIntegrand, RCLike.inner_apply,
    dampedPositionKernel, hq, conj_positionKernel]
  ring

theorem dampedAngular_projection_trace_kernel
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    {τ : ℝ≥0} (hτ : 0 < τ) (t : ℝ) (a m n : BoundedSymbol (Point d))
    (hm : ∀ ξ, shellX d t ξ < 0 → m.symbol ξ = 0)
    (hE : IsHilbertSchmidt (m.operator volume *
      multiplierCommutator a (dampedPositionOperator Ω τ hτ) * n.operator volume)) :
    let E := m.operator volume *
      multiplierCommutator a (dampedPositionOperator Ω τ hτ) * n.operator volume
    IsTraceClass (positionProjection Ω * E) ∧
      Integrable (fun z : Point d × Point d =>
        dampedAngularProjectionIntegrand Ω τ a m n z.1 z.2) (volume.prod volume) ∧
      operatorTrace (positionProjection Ω * E) =
        ∫ z : Point d × Point d, dampedAngularProjectionIntegrand Ω τ a m n z.1 z.2
          ∂volume.prod volume := by
  have hm' : ∀ ξ, frozenXSymbol 0 ((d : ℝ) / 2) t ξ < 0 → m.symbol ξ = 0 := by
    intro ξ hξ
    exact hm ξ (by simpa only [frozenXSymbol_zero_eq_shellX] using hξ)
  have hkm := measurable_dampedPositionKernel Ω hfinite τ
  have hk := multiplierCommutatorRow_coeFn a (dampedPositionRow Ω hfinite τ hτ)
    (dampedPositionKernel Ω τ) (dampedPositionRow_conj_kernel Ω hfinite hτ)
  have hcomm : Measurable (fun z : Point d × Point d =>
      (a.symbol z.1 - a.symbol z.2) * dampedPositionKernel Ω τ z.1 z.2) :=
    ((a.measurable.comp measurable_fst).sub (a.measurable.comp measurable_snd)).mul hkm
  exact supportedSandwich_projection_trace_kernel Ω hfinite 0 t m n hm'
    (multiplierCommutator a (dampedPositionOperator Ω τ hτ))
    (multiplierCommutatorRow a (dampedPositionRow Ω hfinite τ hτ)) _
    (multiplierCommutator_rows a _ _ (dampedPositionOperator_rows Ω hfinite hτ))
    hk hcomm hE

theorem dampedAngular_projection_trace_antisymmetric
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    {τ : ℝ≥0} (hτ : 0 < τ) (t : ℝ) (a m n : BoundedSymbol (Point d))
    (hm : ∀ ξ, shellX d t ξ < 0 → m.symbol ξ = 0)
    (hn : ∀ ξ, shellX d t ξ < 0 → n.symbol ξ = 0)
    (hE : IsHilbertSchmidt (m.operator volume *
      multiplierCommutator a (dampedPositionOperator Ω τ hτ) * n.operator volume))
    (hE' : IsHilbertSchmidt (n.operator volume *
      multiplierCommutator a (dampedPositionOperator Ω τ hτ) * m.operator volume)) :
    operatorTrace (positionProjection Ω * (m.operator volume *
      multiplierCommutator a (dampedPositionOperator Ω τ hτ) * n.operator volume)) =
      -operatorTrace (positionProjection Ω * (n.operator volume *
        multiplierCommutator a (dampedPositionOperator Ω τ hτ) * m.operator volume)) := by
  have h₁ := dampedAngular_projection_trace_kernel Ω hfinite hτ t a m n hm hE
  have h₂ := dampedAngular_projection_trace_kernel Ω hfinite hτ t a n m hn hE'
  rw [h₁.2.2, h₂.2.2]
  rw [← integral_prod_swap (fun z : Point d × Point d =>
    dampedAngularProjectionIntegrand Ω τ a m n z.1 z.2)]
  calc
    _ = ∫ z : Point d × Point d,
        -dampedAngularProjectionIntegrand Ω τ a n m z.1 z.2 ∂volume.prod volume := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z =>
        dampedAngularProjectionIntegrand_swap Ω τ a m n z.1 z.2
    _ = _ := integral_neg _

theorem radialDampedAngular_isHilbertSchmidt (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (a : BoundedSymbol (Point d)) (z w : CompactRadialProfile) {v t T : ℝ}
    (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    IsHilbertSchmidt ((z.symbol v).operator volume *
      multiplierCommutator a (dampedPositionOperator Ω τ hτ) * (w.symbol v).operator volume) := by
  have hS := (radialDampedOperator_hilbertSchmidtNorm_le Ω hfinite hpos hd z w
    hz hw ht htT hp hτ).1
  rw [multiplierCommutator_sandwich]
  change IsHilbertSchmidt (a.operator volume * radialDampedOperator Ω v z w τ hτ -
    radialDampedOperator Ω v z w τ hτ * a.operator volume)
  exact (hS.comp_left _).sub (hS.comp_right _)

end HighDimensionalNeumannPolya
