module

public import HighDimensionalNeumannPolya.AngularSupportedAverage
public import HighDimensionalNeumannPolya.AveragedHilbertSchmidtTrace

/-!
Actual angular edges have an averaged intrinsic Hilbert--Schmidt norm
of order sqrt(B/d), for both position channels. Their square-root rate
is obtained only after proving measurability and averaged finiteness.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def angularEdgeHeatConstant (ε β : ℝ≥0) (L b c : ℝ≥0) (T : ℝ) (n : ℕ) : ℝ :=
  3208 * (L : ℝ) ^ 2 * (ε : ℝ) ^ 2 * ((b : ℝ) * c) ^ 2 *
    frozenOverlapMassBound β 0 T * displacementGaussianHeatConstant (fullWeightExponent β / 32) n

theorem angularEdgeHeatConstant_nonneg (ε β : ℝ≥0) (L b c : ℝ≥0) (T : ℝ) (n : ℕ) :
    0 ≤ angularEdgeHeatConstant ε β L b c T n := by
  have hm := frozenOverlapMassBound_nonneg β 0 T
  have hn := (displacementGaussianHeatConstant_pos (fullWeightExponent β / 32) n).le
  unfold angularEdgeHeatConstant
  positivity

theorem averaged_position_angular_edge_norm_rate (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    (ε β : ℝ≥0) (r : Point d) (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) {L : ℝ≥0}
    (ha : LipschitzWith L a)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * (|t + 800 * (β : ℝ) ^ 2| + 40 * β +
      1600 * (β : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (l u : BoundedSymbol (Point d))
    (hl : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → l.symbol ξ = 0)
    (hu : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → u.symbol ξ = 0)
    (e : Point d) (he : ‖e‖ = 1) :
    let S := fun U : OrthogonalFrame d => (l.operator volume).comp
      ((multiplierCommutator (frameAngularSymbol ε r a U) (positionProjection Ω)).comp
        (u.operator volume))
    (∀ᵐ U ∂frameAverage d, IsHilbertSchmidt (S U)) ∧
      Integrable (fun U => hilbertSchmidtNorm (S U)) (frameAverage d) ∧
      (∫ U, hilbertSchmidtNorm (S U) ∂frameAverage d) ≤
        Real.sqrt (angularEdgeHeatConstant ε β L l.bound u.bound T 1) *
          Real.sqrt (relativeHeatMass Ω hfinite) / Real.sqrt d := by
  dsimp only
  have hkm : Measurable (fun z : Point d × Point d => positionKernel Ω z.1 z.2) :=
    ((continuous_fourierIntegral (integrable_positionIndicator Ω hfinite)).comp
      (continuous_fst.sub continuous_snd)).measurable
  have hm := measurable_angularCommutator_hilbertSchmidtSq ε r a l u (positionProjection Ω)
    (positionRow Ω hfinite) (positionKernel Ω) (positionProjection_rows Ω hfinite)
    (positionRow_conj_kernel Ω hfinite) hkm
  have hsq := averaged_position_angular_edge_heat_le Ω hfinite hpos hd ε β r a ha hr ht htT hp
    l u hl hu e he
  have hsq' := hsq.trans_eq (show _ = ENNReal.ofReal
      (angularEdgeHeatConstant ε β L l.bound u.bound T 1 * relativeHeatMass Ω hfinite / d) by
    congr 1
    unfold angularEdgeHeatConstant
    ring)
  exact averaged_hilbertSchmidtNorm_rate (frameAverage d) _ hm
    (angularEdgeHeatConstant_nonneg ε β L l.bound u.bound T 1)
    (relativeHeatMass_nonneg Ω hfinite hpos hd)
    (by exact_mod_cast (by omega : 0 < d)) hsq'

theorem averaged_damped_position_angular_edge_norm_rate (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    (ε β : ℝ≥0) (r : Point d) (a : BoundedContinuousFunction (ℝ × ℝ) ℝ) {L : ℝ≥0}
    (ha : LipschitzWith L a)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * (|t + 800 * (β : ℝ) ^ 2| + 40 * β +
      1600 * (β : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) (l u : BoundedSymbol (Point d))
    (hl : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → l.symbol ξ = 0)
    (hu : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → u.symbol ξ = 0)
    (e : Point d) (he : ‖e‖ = 1) :
    let S := fun U : OrthogonalFrame d => (l.operator volume).comp
      ((multiplierCommutator (frameAngularSymbol ε r a U) (dampedPositionOperator Ω τ hτ)).comp
        (u.operator volume))
    (∀ᵐ U ∂frameAverage d, IsHilbertSchmidt (S U)) ∧
      Integrable (fun U => hilbertSchmidtNorm (S U)) (frameAverage d) ∧
      (∫ U, hilbertSchmidtNorm (S U) ∂frameAverage d) ≤
        Real.sqrt (angularEdgeHeatConstant ε β L l.bound u.bound T 3) *
          Real.sqrt (relativeHeatMass Ω hfinite) / Real.sqrt d := by
  dsimp only
  let k (ξ η : Point d) :=
    (dampedDisplacement τ (momentumLength (ξ - η) ^ 2) : ℂ) * positionKernel Ω ξ η
  have hkm : Measurable (fun z : Point d × Point d => k z.1 z.2) := by
    have hp : Continuous (fun z : Point d × Point d =>
        dampedDisplacement τ (momentumLength (z.1 - z.2) ^ 2)) := by
      unfold dampedDisplacement
      exact (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul
        ((continuous_momentumLength.comp (continuous_fst.sub continuous_snd)).pow 2)))).div_const _
    exact (Complex.continuous_ofReal.measurable.comp hp.measurable).mul
      (((continuous_fourierIntegral (integrable_positionIndicator Ω hfinite)).comp
        (continuous_fst.sub continuous_snd)).measurable)
  have hm := measurable_angularCommutator_hilbertSchmidtSq ε r a l u (dampedPositionOperator Ω τ hτ)
    (dampedPositionRow Ω hfinite τ hτ) k (dampedPositionOperator_rows Ω hfinite hτ)
    (dampedPositionRow_conj_kernel Ω hfinite hτ) hkm
  have hsq := averaged_damped_position_angular_edge_heat_le Ω hfinite hpos hd ε β r a ha hr
    ht htT hp hτ l u hl hu e he
  have hsq' := hsq.trans_eq (show _ = ENNReal.ofReal
      (angularEdgeHeatConstant ε β L l.bound u.bound T 3 * relativeHeatMass Ω hfinite / d) by
    congr 1
    unfold angularEdgeHeatConstant
    ring)
  exact averaged_hilbertSchmidtNorm_rate (frameAverage d) _ hm
    (angularEdgeHeatConstant_nonneg ε β L l.bound u.bound T 3)
    (relativeHeatMass_nonneg Ω hfinite hpos hd)
    (by exact_mod_cast (by omega : 0 < d)) hsq'

end HighDimensionalNeumannPolya
