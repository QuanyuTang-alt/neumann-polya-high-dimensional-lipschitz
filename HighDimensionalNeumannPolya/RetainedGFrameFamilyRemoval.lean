module

public import HighDimensionalNeumannPolya.RetainedGOriginalFamilyRemoval
public import HighDimensionalNeumannPolya.OrthogonalSourceTraces

/-!
Uniform original angular cutoff removal in every actual orthogonal frame.
The physical theorem is applied to the rotated domain, with its unchanged
relative heat mass. Original frame symbols are identified only after their
compact envelopes and penalized denominator are exactly removed.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def retainedGFrameFamilyRelativeTrace (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G : ℝ) (p : ℕ) (τ : ℝ≥0) (hτ : 0 < τ)
    (ws : List (ℂ × List RetainedRadialCoefficient)) (U : OrthogonalFrame d) : ℂ :=
  (ws.map (fun w => w.1 * scalarSourceRelativeTrace Ω τ hτ w.2
    (fun s => (retainedGPowerSymbol ε ha hδ hδt hl hR r hr G
      ⟨s.powers, p⟩ s.positiveCutoff).orthogonalPullback (frameIsometry U))
    RetainedRadialCoefficient.kind)).sum

theorem retainedGFrameFamilyRelativeTrace_eq_rotated (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G : ℝ) (p : ℕ) (τ : ℝ≥0) (hτ : 0 < τ)
    (ws : List (ℂ × List RetainedRadialCoefficient))
    (hws : ∀ w ∈ ws, 2 ≤ w.2.length) (U : OrthogonalFrame d) :
    retainedGFrameFamilyRelativeTrace Ω ε ha hδ hδt hl hR r hr G p τ hτ ws U =
      retainedGPhysicalFamilyRelativeTrace (orthogonalDomain (frameIsometry U).symm Ω)
        ε ha hδ hδt hl hR r hr G p τ hτ ws := by
  let Ω' := orthogonalDomain (frameIsometry U).symm Ω
  have hf : volume (Ω' : Set (Point d)) < ∞ := by rw [orthogonalDomain_volume]; exact hfinite
  unfold retainedGFrameFamilyRelativeTrace retainedGPhysicalFamilyRelativeTrace
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  apply congrArg (w.1 * ·)
  have ht := scalarSourceWordOperator_isTraceClass Ω' hf 0 τ hτ (physicalSupportEndpoint ε t d)
    w.2 (hws w hw)
    (fun s => retainedGPowerSymbol ε ha hδ hδt hl hR r hr G ⟨s.powers, p⟩ s.positiveCutoff)
    RetainedRadialCoefficient.kind (fun s _ ξ => physicalSupportEndpoint_mul_supported ε
      (contDiff_physicalRetainedGPower ε ha (hδ.trans_le hδt) hl r hr R G ⟨s.powers, p⟩)
      (physicalRetainedGPower_supported ε ha t l r R G ⟨s.powers, p⟩) _ (fun _ => rfl) ξ)
  have h := scalarSourceRelativeTrace_orthogonal_invariant (frameIsometry U) Ω' τ hτ w.2 _ _ ht
  rw [orthogonalDomain_inverse] at h
  exact h

theorem exists_retainedGFrameFamily_cutoff_removal (ε : ℝ≥0)
    {a δ T R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hR : 0 ≤ R)
    (τ : ℝ≥0) (hτ : 0 < τ) (ws : List (ℂ × List RetainedRadialCoefficient))
    (hws : ∀ w ∈ ws, 2 ≤ w.2.length) {η : ℝ} (hη : 0 < η) :
    ∃ G₀ : ℝ, 0 ≤ G₀ ∧ ∃ d₀ : ℕ, ∀ G : ℝ, G₀ ≤ G →
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
          ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
            ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
              ∀ U : OrthogonalFrame d,
                ‖retainedGFrameFamilyRelativeTrace Ω ε ha hδ hδt hl hR r hr G 0 τ hτ ws U -
                  retainedGFrameFamilyRelativeTrace Ω ε ha hδ hδt hl hR r hr G 1 τ hτ ws U‖ ≤
                    η * relativeHeatMass Ω hfinite := by
  obtain ⟨G₀, hG₀, D, hD⟩ := exists_retainedGOriginalFamily_cutoff_removal ε ha hδ hR
    τ hτ ws hws hη
  refine ⟨G₀, hG₀, D, ?_⟩
  intro G hG d hd Ω hfinite hpos t hδt htT l hl hl2 r hr U
  let Ω' := orthogonalDomain (frameIsometry U).symm Ω
  have hf : volume (Ω' : Set (Point d)) < ∞ := by rw [orthogonalDomain_volume]; exact hfinite
  have hp : 0 < volume (Ω' : Set (Point d)) := by rw [orthogonalDomain_volume]; exact hpos
  have h := hD G hG d hd Ω' hf hp t hδt htT l hl hl2 r hr
  rw [← retainedGPhysicalFamilyRelativeTrace_zero Ω' ε ha hδ hδt hl hR r hr G τ hτ ws,
    relativeHeatMass_orthogonalDomain] at h
  rw [retainedGFrameFamilyRelativeTrace_eq_rotated Ω hfinite ε ha hδ hδt hl hR r hr G 0
    τ hτ ws hws U, retainedGFrameFamilyRelativeTrace_eq_rotated Ω hfinite ε ha hδ hδt hl hR
      r hr G 1 τ hτ ws hws U]
  exact h

theorem retainedGFrameFamilyRelativeTrace_zero_independent (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G H : ℝ) (τ : ℝ≥0) (hτ : 0 < τ)
    (ws : List (ℂ × List RetainedRadialCoefficient)) (U : OrthogonalFrame d) :
    retainedGFrameFamilyRelativeTrace Ω ε ha hδ hδt hl hR r hr G 0 τ hτ ws U =
      retainedGFrameFamilyRelativeTrace Ω ε ha hδ hδt hl hR r hr H 0 τ hτ ws U := by
  unfold retainedGFrameFamilyRelativeTrace
  apply congrArg List.sum
  apply List.map_congr_left
  intro w _
  apply congrArg (w.1 * ·)
  apply scalarSourceRelativeTrace_symbols_congr
  intro s _ ξ
  change (physicalRetainedGPower ε a t l r R G ⟨s.powers, 0⟩
    (physicalMomentum (frameIsometry U ξ)) : ℂ) =
    (physicalRetainedGPower ε a t l r R H ⟨s.powers, 0⟩
      (physicalMomentum (frameIsometry U ξ)) : ℂ)
  rw [physicalRetainedGPower_zero, physicalRetainedGPower_zero]

theorem uniform_retainedGFrameFamily_eq_original {R : ℝ} (hR : 0 ≤ R) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ ε : ℝ≥0, ∀ a δ : ℝ, ∀ ha : 0 < a, ∀ hδ : 0 < δ,
        ∀ T G : ℝ, 0 ≤ T → 0 ≤ G → ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
          ∀ l : ℝ, ∀ hl : 0 ≤ l, ∀ r : Point d,
            ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
              ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                ∀ ws : List (ℂ × List RetainedRadialCoefficient), ∀ U : OrthogonalFrame d,
                  retainedGFrameFamilyRelativeTrace Ω ε ha hδ hδt hl hR r hr G 1 τ hτ ws U =
                    retainedGFamilyOriginalTrace Ω ε ha hδ t R T G r τ hτ ws U := by
  obtain ⟨D, hD⟩ := uniform_retainedOriginalFrameSymbol_eq_penalizedG hR
  refine ⟨D, ?_⟩
  intro d hd Ω ε a δ ha hδ T G hT hG t hδt htT l hl r hr τ hτ ws U
  unfold retainedGFrameFamilyRelativeTrace retainedGFamilyOriginalTrace
  apply congrArg List.sum
  apply List.map_congr_left
  intro w _
  apply congrArg (w.1 * ·)
  rw [scalarSourceRelativeTrace_map]
  apply scalarSourceRelativeTrace_symbols_congr
  intro s _ ξ
  change _ = (retainedOriginalFrameSymbol ε ha hδ t R r s.powers
    (retainedRadialEnvelope R T G) (retainedAngularEnvelope G)
      (retainedParameterEnvelope ε T) U).symbol ξ
  rw [hD d hd ε a δ ha hδ T G hT hG t hδt htT l r hr s.powers s.positiveCutoff U ξ]
  change (physicalRetainedGPower ε a t l r R G ⟨s.powers, 1⟩
    (physicalMomentum (frameIsometry U ξ)) : ℂ) = _
  rw [physicalRetainedGPower_one]
  have he : physicalMomentum (frameIsometry U ξ) = frameIsometry U (physicalMomentum ξ) := by
    simp only [physicalMomentum, map_smul]
  rw [he]

end HighDimensionalNeumannPolya
