module

public import HighDimensionalNeumannPolya.RetainedGContextIdentification

/-!
Uniform angular cutoff removal for the entire actual original polynomial
family. Every replacement term is identified with its marked closed word,
and one common cutoff is chosen before all dimensions, domains and source
parameters. No coefficient is replaced by a small uniform norm bound.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Polynomial NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def retainedGReplacementFamily (ws : List (ℂ × List RetainedRadialCoefficient)) :
    List (ℂ × RetainedGMarkedClosedWord) :=
  ws.flatMap (fun w => (coefficientReplacementContexts w.2).map
    (fun c => (w.1, retainedGContextMarkedWord c)))

theorem retainedGReplacementFamily_remaining_ne
    (ws : List (ℂ × List RetainedRadialCoefficient))
    (hws : ∀ w ∈ ws, 2 ≤ w.2.length) :
    ∀ w ∈ retainedGReplacementFamily ws, w.2.remaining ≠ [] := by
  intro w hw
  obtain ⟨v, hv, hctx⟩ := List.mem_flatMap.mp hw
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hctx
  apply retainedGContextMarkedWord_remaining_ne
  rw [← coefficientReplacementContexts_decomposition v.2 c hc]
  exact hws v hv

variable {d : ℕ}

def retainedGPhysicalFamilyRelativeTrace (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G : ℝ) (p : ℕ) (τ : ℝ≥0) (hτ : 0 < τ)
    (ws : List (ℂ × List RetainedRadialCoefficient)) : ℂ :=
  (ws.map (fun w => w.1 * scalarSourceRelativeTrace Ω τ hτ w.2
    (fun s => retainedGPowerSymbol ε ha hδ hδt hl hR r hr G ⟨s.powers, p⟩ s.positiveCutoff)
    RetainedRadialCoefficient.kind)).sum

theorem retainedGPhysicalFamilyRelativeTrace_zero (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G : ℝ) (τ : ℝ≥0) (hτ : 0 < τ)
    (ws : List (ℂ × List RetainedRadialCoefficient)) :
    retainedGPhysicalFamilyRelativeTrace Ω ε ha hδ hδt hl hR r hr G 0 τ hτ ws =
      retainedPhysicalFamilyRelativeTrace Ω ε ha (hδ.trans_le hδt) hl r hr R τ hτ ws := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro w _
  apply congrArg (w.1 * ·)
  apply scalarSourceRelativeTrace_symbols_congr
  intro s _ ξ
  change (physicalRetainedGPower ε a t l r R G ⟨s.powers, 0⟩ (physicalMomentum ξ) : ℂ) = _
  rw [physicalRetainedGPower_zero]
  rfl

theorem retainedGOriginalWord_context_sum (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G : ℝ) (τ : ℝ≥0) (hτ : 0 < τ)
    (xs : List RetainedRadialCoefficient) (hn : 2 ≤ xs.length) :
    scalarSourceRelativeTrace Ω τ hτ xs
        (fun s => retainedGPowerSymbol ε ha hδ hδt hl hR r hr G ⟨s.powers, 0⟩ s.positiveCutoff)
        RetainedRadialCoefficient.kind -
      scalarSourceRelativeTrace Ω τ hτ xs
        (fun s => retainedGPowerSymbol ε ha hδ hδt hl hR r hr G ⟨s.powers, 1⟩ s.positiveCutoff)
        RetainedRadialCoefficient.kind =
      ((coefficientReplacementContexts xs).map (fun c =>
        retainedGMarkedClosedRelativeTrace Ω ε ha hδ hδt hl hR r hr G (2 * G)
          (retainedGContextMarkedWord c).marked (retainedGContextMarkedWord c).kind τ hτ
          (retainedGContextMarkedWord c).remaining)).sum := by
  rw [scalarCoefficientTrace_context_sum Ω hfinite 0 τ hτ
    (physicalSupportEndpoint ε t d) xs hn]
  · apply congrArg List.sum
    apply List.map_congr_left
    intro c hc
    exact retainedGContextRelativeTrace_eq_marked Ω hfinite ε ha hδ hδt hl hR r hr
      G τ hτ c ((coefficientReplacementContexts_decomposition xs c hc) ▸ hn)
  · intro s _ ξ
    constructor <;> exact physicalSupportEndpoint_mul_supported ε
      (contDiff_physicalRetainedGPower ε ha (hδ.trans_le hδt) hl r hr R G _)
      (physicalRetainedGPower_supported ε ha t l r R G _) _ (fun _ => rfl) ξ

theorem retainedGOriginalFamily_context_sum (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G : ℝ) (τ : ℝ≥0) (hτ : 0 < τ)
    (ws : List (ℂ × List RetainedRadialCoefficient))
    (hws : ∀ w ∈ ws, 2 ≤ w.2.length) :
    retainedGPhysicalFamilyRelativeTrace Ω ε ha hδ hδt hl hR r hr G 0 τ hτ ws -
      retainedGPhysicalFamilyRelativeTrace Ω ε ha hδ hδt hl hR r hr G 1 τ hτ ws =
      retainedGFiniteMarkedRelativeTrace Ω ε ha hδ hδt hl hR r hr G (2 * G) τ hτ
        (retainedGReplacementFamily ws) := by
  unfold retainedGPhysicalFamilyRelativeTrace retainedGFiniteMarkedRelativeTrace
    retainedGReplacementFamily
  rw [← complex_list_sum_sub, complex_list_map_flatMap_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  rw [← mul_sub, retainedGOriginalWord_context_sum Ω hfinite ε ha hδ hδt hl hR r hr
    G τ hτ w.2 (hws w hw), ← List.sum_map_mul_left]
  simp only [List.map_map, Function.comp_def]

theorem exists_retainedGOriginalFamily_cutoff_removal (ε : ℝ≥0)
    {a δ T R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hR : 0 ≤ R)
    (τ : ℝ≥0) (hτ : 0 < τ) (ws : List (ℂ × List RetainedRadialCoefficient))
    (hws : ∀ w ∈ ws, 2 ≤ w.2.length) {η : ℝ} (hη : 0 < η) :
    ∃ G₀ : ℝ, 0 ≤ G₀ ∧ ∃ d₀ : ℕ, ∀ G : ℝ, G₀ ≤ G →
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
          ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
            ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
              ‖retainedPhysicalFamilyRelativeTrace Ω ε ha (hδ.trans_le hδt) hl r hr R τ hτ ws -
                retainedGPhysicalFamilyRelativeTrace Ω ε ha hδ hδt hl hR r hr G 1 τ hτ ws‖ ≤
                  η * relativeHeatMass Ω hfinite := by
  obtain ⟨G₀, hG₀, D, hD⟩ := exists_retainedGFiniteMarkedWords_tail_accuracy ε ha hδ hR
    τ hτ (retainedGReplacementFamily ws) (retainedGReplacementFamily_remaining_ne ws hws) hη
  refine ⟨G₀, hG₀, D, ?_⟩
  intro G hG d hd Ω hfinite hpos t hδt htT l hl hl2 r hr
  rw [← retainedGPhysicalFamilyRelativeTrace_zero Ω ε ha hδ hδt hl hR r hr G τ hτ ws,
    retainedGOriginalFamily_context_sum Ω hfinite ε ha hδ hδt hl hR r hr G τ hτ ws hws]
  exact hD G hG d hd Ω hfinite hpos t hδt htT l hl hl2 r hr

theorem exists_originalPolynomialPhysical_G_cutoff_removal (ε : ℝ≥0)
    {a δ T R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hR : 0 ≤ R)
    (τ : ℝ≥0) (hτ : 0 < τ) (q : ℝ[X]) (hq₀ : q.coeff 0 = 0) (hq₁ : q.coeff 1 = 0)
    (κ : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ G₀ : ℝ, 0 ≤ G₀ ∧ ∃ d₀ : ℕ, ∀ G : ℝ, G₀ ≤ G →
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
          ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
            ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
              let A := fixedLowXDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ
              ‖originalTestRelativeTrace Ω A (fixedLowXClassicalValue ε a t l R r) q.eval κ -
                retainedGPhysicalFamilyRelativeTrace Ω ε ha hδ hδt hl hR r hr G 1 τ hτ
                  (originalPolynomialWordFamily q κ)‖ ≤ η * relativeHeatMass Ω hfinite := by
  obtain ⟨G₀, hG₀, D, hD⟩ := exists_retainedGOriginalFamily_cutoff_removal ε ha hδ hR
    τ hτ (originalPolynomialWordFamily q κ) (originalPolynomialWordFamily_length q κ) hη
  refine ⟨G₀, hG₀, D, ?_⟩
  intro G hG d hd Ω hfinite hpos t hδt htT l hl hl2 r hr
  dsimp only
  rw [fixedLowXDampedNumerator_originalPolynomial_relativeTrace_family Ω hfinite ε
    ha hδ hδt hl hR r hr τ hτ q hq₀ hq₁ κ]
  exact hD G hG d hd Ω hfinite hpos t hδt htT l hl hl2 r hr

end HighDimensionalNeumannPolya
