module

public import HighDimensionalNeumannPolya.RetainedGFrameFamilyRemoval

/-!
Joint measurability of actual orthogonally pulled-back multipliers and
their literal source traces. Compact radial support is preserved exactly
in every frame, including words before the angular cutoff is imposed.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem continuous_orthogonalFrameSymbol (m : BoundedSymbol (Point d))
    (hm : Continuous m.symbol) :
    Continuous (fun z : OrthogonalFrame d × Point d =>
      (m.orthogonalPullback (frameIsometry z.1)).symbol z.2) := by
  apply hm.comp
  exact (continuous_subtype_val.comp continuous_fst).clm_apply continuous_snd

theorem weaklyMeasurable_boundedSymbols_of_joint
    (m : OrthogonalFrame d → BoundedSymbol (Point d))
    (hm : Measurable (fun z : OrthogonalFrame d × Point d => (m z.1).symbol z.2)) :
    WeaklyMeasurableOperators (fun U => (m U).operator volume) := by
  intro f g
  let J (z : OrthogonalFrame d × Point d) : ℂ := ⟪f z.2, (m z.1).symbol z.2 * g z.2⟫_ℂ
  have hj : Measurable J :=
    ((Lp.stronglyMeasurable f).measurable.comp measurable_snd).inner
      (hm.mul ((Lp.stronglyMeasurable g).measurable.comp measurable_snd))
  have hi : Measurable (fun U : OrthogonalFrame d => ∫ ξ, J (U, ξ)) :=
    hj.stronglyMeasurable.integral_prod_right'.measurable
  have he (U : OrthogonalFrame d) : ⟪f, (m U).operator volume g⟫_ℂ = ∫ ξ, J (U, ξ) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(m U).operator_coeFn volume g] with ξ hξ
    rw [hξ]
  simp_rw [he]
  exact hi

theorem CompactRadialProfile.symbol_orthogonal_invariant (C : CompactRadialProfile)
    (A : Point d ≃ₗᵢ[ℝ] Point d) (v : ℝ) (ξ : Point d) :
    (C.symbol v).symbol (A ξ) = (C.symbol v).symbol ξ := by
  change (C.profile (shellX d v (A ξ)) : ℂ) = (C.profile (shellX d v ξ) : ℂ)
  simp only [shellX, physicalMomentum, norm_smul, A.norm_map]

theorem retainedGFrameFamilyRelativeTrace_aestronglyMeasurable (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G : ℝ) (p : ℕ) (τ : ℝ≥0) (hτ : 0 < τ)
    (ws : List (ℂ × List RetainedRadialCoefficient))
    (hws : ∀ w ∈ ws, 2 ≤ w.2.length) :
    AEStronglyMeasurable (retainedGFrameFamilyRelativeTrace Ω ε ha hδ hδt hl hR r hr
      G p τ hτ ws) (frameAverage d) := by
  have hm (s : RetainedRadialCoefficient) :
      Measurable (fun z : OrthogonalFrame d × Point d =>
        ((retainedGPowerSymbol ε ha hδ hδt hl hR r hr G ⟨s.powers, p⟩
          s.positiveCutoff).orthogonalPullback (frameIsometry z.1)).symbol z.2) := by
    apply (continuous_orthogonalFrameSymbol _ _).measurable
    exact Complex.continuous_ofReal.comp
      (contDiff_physicalRealSymbol
        (contDiff_physicalRetainedGPower ε ha (hδ.trans_le hδt) hl r hr R G ⟨s.powers, p⟩)).continuous
  have hw (w : ℂ × List RetainedRadialCoefficient) (hw : w ∈ ws) :
      AEStronglyMeasurable (fun U => w.1 * scalarSourceRelativeTrace Ω τ hτ w.2
        (fun s => (retainedGPowerSymbol ε ha hδ hδt hl hR r hr G ⟨s.powers, p⟩
          s.positiveCutoff).orthogonalPullback (frameIsometry U))
        RetainedRadialCoefficient.kind) (frameAverage d) := by
    apply AEStronglyMeasurable.const_mul
    apply scalarSourceRelativeTrace_aestronglyMeasurable Ω hfinite 0 τ hτ
      (physicalSupportEndpoint ε t d) w.2 (hws w hw)
    · intro s _
      exact weaklyMeasurable_boundedSymbols_of_joint _ (hm s)
    · intro s _
      exact hm s
    · intro U s _ ξ
      change ((physicalSupportEndpoint ε t d).symbol 0).symbol ξ *
        (retainedGPowerSymbol ε ha hδ hδt hl hR r hr G ⟨s.powers, p⟩
          s.positiveCutoff).symbol (frameIsometry U ξ) = _
      rw [← CompactRadialProfile.symbol_orthogonal_invariant _ (frameIsometry U) 0 ξ]
      exact physicalSupportEndpoint_mul_supported ε
        (contDiff_physicalRetainedGPower ε ha (hδ.trans_le hδt) hl r hr R G ⟨s.powers, p⟩)
        (physicalRetainedGPower_supported ε ha t l r R G ⟨s.powers, p⟩) _ (fun _ => rfl) _
  induction ws with
  | nil => exact aestronglyMeasurable_const
  | cons w ws ih =>
    exact (hw w List.mem_cons_self).add
      (ih (fun v hv => hws v (List.mem_cons_of_mem w hv))
        (fun v hv => hw v (List.mem_cons_of_mem w hv)))

end HighDimensionalNeumannPolya
