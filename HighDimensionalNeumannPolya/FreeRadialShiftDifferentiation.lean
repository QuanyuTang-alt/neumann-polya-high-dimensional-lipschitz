module

public import HighDimensionalNeumannPolya.FreeRadialCoordinateIdentity
public import HighDimensionalNeumannPolya.SourceRadialShiftDifferentiation
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
Radial shift differentiation under the genuine free momentum integral.
Local uniform support is proved from the first original profile and
also contains its scalar derivative.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped NNReal ENNReal Topology

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem CompactRadialProfile.momentumFunction_jointContinuous (u : CompactRadialProfile) :
    Continuous (fun x : ℝ × Point d => u.momentumFunction x.1 x.2) := by
  have hs : Continuous (fun x : ℝ × Point d => shellX d x.1 x.2) := by
    change Continuous (fun x : ℝ × Point d =>
      (d : ℝ) / 2 + x.1 - ‖(2 * Real.pi) • x.2‖ ^ 2)
    exact (continuous_const.add continuous_fst).sub
      (((continuous_snd.const_smul (2 * Real.pi)).norm).pow 2)
  exact Complex.continuous_ofReal.comp (u.smooth.continuous.comp hs)

theorem CompactRadialProfile.hasDerivAt_momentumFunction_shift (u : CompactRadialProfile)
    (v : ℝ) (ξ : Point d) :
    HasDerivAt (fun s => u.momentumFunction s ξ) (u.derivative.momentumFunction v ξ) v := by
  have hs := ((hasDerivAt_const v ((d : ℝ) / 2)).add (hasDerivAt_id v)).sub
    (hasDerivAt_const v (‖physicalMomentum ξ‖ ^ 2))
  change HasDerivAt (fun s => shellX d s ξ) (0 + 1 - 0) v at hs
  have hu := ((u.smooth.differentiable (by simp) (shellX d v ξ)).hasDerivAt).comp v hs
  have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt v hu
  simpa only [Function.comp_def, zero_add, sub_zero, mul_one, Complex.ofRealCLM_apply] using! h

theorem scalarRadialWord_jointContinuous (as : List SourceRadialLetter) :
    Continuous (fun x : ℝ × Point d => scalarRadialWord x.1 as x.2) := by
  induction as with
  | nil => exact continuous_const
  | cons a as ih => exact a.weight.momentumFunction_jointContinuous.mul ih

theorem scalarRadialShiftVariation_jointContinuous (as : List SourceRadialLetter) :
    Continuous (fun x : ℝ × Point d => scalarRadialShiftVariation x.1 as x.2) := by
  induction as with
  | nil => exact continuous_const
  | cons a as ih =>
    exact (a.weight.derivative.momentumFunction_jointContinuous.mul
      (scalarRadialWord_jointContinuous as)).add (a.weight.momentumFunction_jointContinuous.mul ih)

theorem hasDerivAt_scalarRadialWord (v : ℝ) (as : List SourceRadialLetter) (ξ : Point d) :
    HasDerivAt (fun s => scalarRadialWord s as ξ) (scalarRadialShiftVariation v as ξ) v := by
  induction as with
  | nil => exact hasDerivAt_const v 1
  | cons a as ih =>
    have h := (a.weight.hasDerivAt_momentumFunction_shift v ξ).mul ih
    simpa only [scalarRadialWord, scalarRadialShiftVariation, List.map_cons, List.prod_cons,
      Pi.mul_apply] using! h

theorem scalarRadialWord_localSupport (a : SourceRadialLetter) (as : List SourceRadialLetter)
    (v s : ℝ) (hs : s ∈ Ioo (v - 1) (v + 1)) (ξ : Point d)
    (hξ : (frozenFrequencyRadius 0 ((d : ℝ) / 2) (v + 1 + a.weight.radius) : ℝ) < ‖ξ‖) :
    scalarRadialWord s (a :: as) ξ = 0 ∧ scalarRadialShiftVariation s (a :: as) ξ = 0 := by
  let t := v + 1 + a.weight.radius
  have hst : s + a.weight.radius ≤ t := by dsimp only [t]; linarith only [hs.2]
  have hx : shellX d t ξ < 0 := by
    rw [← frozenXSymbol_zero_eq_shellX]
    exact frozenXSymbol_neg_outside _ _ _ ξ hξ
  have ha := a.weight.symbol_supported hst ξ hx
  have hd := a.weight.derivative_symbol_supported_original hst ξ hx
  simp only [scalarRadialWord, scalarRadialShiftVariation, List.map_cons, List.prod_cons,
    ha, hd, zero_mul, zero_add, and_self]

theorem hasDerivAt_freeRadialWord_integral (v : ℝ) (a : SourceRadialLetter)
    (as : List SourceRadialLetter) :
    HasDerivAt (fun s => ∫ ξ : Point d, scalarRadialWord s (a :: as) ξ)
      (∫ ξ : Point d, scalarRadialShiftVariation v (a :: as) ξ) v := by
  let K := Metric.closedBall (0 : Point d)
    (frozenFrequencyRadius 0 ((d : ℝ) / 2) (v + 1 + a.weight.radius) : ℝ)
  have hK : IsCompact K := isCompact_closedBall _ _
  let F := fun s (ξ : Point d) => scalarRadialWord s (a :: as) ξ
  let G := fun s (ξ : Point d) => scalarRadialShiftVariation s (a :: as) ξ
  have hF : Continuous F.uncurry := scalarRadialWord_jointContinuous (a :: as)
  have hG : Continuous G.uncurry := scalarRadialShiftVariation_jointContinuous (a :: as)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (s := Icc (v - 1) (v + 1) ×ˢ K) hG.continuousOn
  have hFx (s : ℝ) : Continuous (F s) := hF.comp (continuous_const.prodMk continuous_id)
  have hGx (s : ℝ) : Continuous (G s) := hG.comp (continuous_const.prodMk continuous_id)
  have hnear : Ioo (v - 1) (v + 1) ∈ 𝓝 v := Ioo_mem_nhds (by linarith) (by linarith)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict K) (F := F) (F' := G) (bound := fun _ => B)
    hnear (Eventually.of_forall fun s => (hFx s).aestronglyMeasurable)
    ((hFx v).continuousOn.integrableOn_compact hK) (hGx v).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem hK.measurableSet] with ξ hξ s hs
      exact hB (s, ξ) ⟨⟨hs.1.le, hs.2.le⟩, hξ⟩)
    (integrableOn_const hK.measure_lt_top.ne)
    (Eventually.of_forall fun ξ s _ => hasDerivAt_scalarRadialWord s (a :: as) ξ)
  have hsupp (s : ℝ) (hs : s ∈ Ioo (v - 1) (v + 1)) (ξ : Point d) (hξ : ξ ∉ K) :
      F s ξ = 0 ∧ G s ξ = 0 := by
    apply scalarRadialWord_localSupport a as v s hs ξ
    simpa only [K, Metric.mem_closedBall, dist_zero_right, not_le] using hξ
  have hv : v ∈ Ioo (v - 1) (v + 1) := ⟨by linarith, by linarith⟩
  have eG : (∫ ξ in K, G v ξ) = ∫ ξ, G v ξ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun ξ hξ => (hsupp v hv ξ hξ).2)
  rw [eG] at h
  apply h.2.congr_of_eventuallyEq
  filter_upwards [hnear] with s hs
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun ξ hξ => (hsupp s hs ξ hξ).1)).symm

def sourceRadialFreeShiftTrace (Ω : Opens (Point d)) (v : ℝ)
    (a : SourceRadialLetter) (as : List SourceRadialLetter) : ℂ :=
  sourceRadialFreeCoefficient Ω (a :: as) *
    ∫ ξ : Point d, scalarRadialShiftVariation v (a :: as) ξ

theorem hasDerivAt_sourceRadialFreeTrace (Ω : Opens (Point d)) (v : ℝ)
    (a : SourceRadialLetter) (as : List SourceRadialLetter) :
    HasDerivAt (fun s => sourceRadialFreeTrace Ω s a as)
      (sourceRadialFreeShiftTrace Ω v a as) v := by
  exact (hasDerivAt_freeRadialWord_integral v a as).const_mul
    (sourceRadialFreeCoefficient Ω (a :: as))

def sourceRadialRelativeShiftTrace (Ω : Opens (Point d)) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (a b : SourceRadialLetter) (as : List SourceRadialLetter) : ℂ :=
  operatorTrace (sourceRadialShiftVariation Ω v τ hτ (a :: b :: as)) -
    sourceRadialFreeShiftTrace Ω v a (b :: as)

theorem hasDerivAt_sourceRadialRelativeTrace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (v : ℝ) {τ : ℝ≥0} (hτ : 0 < τ)
    (a b : SourceRadialLetter) (as : List SourceRadialLetter) :
    HasDerivAt (fun s => sourceRadialRelativeTrace Ω s τ hτ a b as)
      (sourceRadialRelativeShiftTrace Ω v τ hτ a b as) v := by
  exact (hasDerivAt_sourceRadialWord_trace Ω hfinite v hτ a b as).2.sub
    (hasDerivAt_sourceRadialFreeTrace Ω v a (b :: as))

end HighDimensionalNeumannPolya
