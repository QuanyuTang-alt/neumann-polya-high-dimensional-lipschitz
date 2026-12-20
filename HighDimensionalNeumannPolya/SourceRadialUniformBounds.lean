module

public import HighDimensionalNeumannPolya.SourceRadialTraceBounds
public import HighDimensionalNeumannPolya.SeparatedFullAngularMixing

/-!
Every fixed original radial word of length at least two has one relative
trace bound in all sufficiently large dimensions. Both the bound and the
threshold precede every finite-positive-volume open set.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem uniform_sourceRadialListRelativeTrace_bound
    (τ : ℝ≥0) (hτ : 0 < τ) (xs : List SourceRadialLetter) (hn : 2 ≤ xs.length) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) →
          ‖sourceRadialListRelativeTrace Ω 0 τ hτ xs‖ ≤ K * relativeHeatMass Ω hfinite := by
  cases xs with
  | nil => simp only [List.length_nil] at hn; omega
  | cons a xs =>
    cases xs with
    | nil => simp only [List.length_cons, List.length_nil] at hn; omega
    | cons b xs =>
      let us := sourceRadialProfiles (a :: b :: xs)
      let T : ℝ := radialEndpointRadius us + (radialEndpointCutoff us).radius
      have hT : 0 ≤ T := by dsimp only [T]; positivity
      obtain ⟨D, hD⟩ := uniform_sourceRadialRelativeTrace hT
      let K := max (sourceRadialRelativeTraceBudget T τ us (a :: b :: xs)) 0
      refine ⟨K, le_max_right _ _, max D 4, ?_⟩
      intro d hd Ω hfinite hpos
      have hd4 : 4 ≤ d := (le_max_right D 4).trans hd
      have hu : ∀ u ∈ us, (0 : ℝ) + u.radius ≤ T := by
        intro u hu
        have hr : (u.radius : ℝ) ≤ radialEndpointRadius us := by
          exact_mod_cast le_radialEndpointRadius us u hu
        dsimp only [T]
        linarith only [hr, (radialEndpointCutoff us).radius.coe_nonneg]
      have hC : (0 : ℝ) + (radialEndpointCutoff us).radius ≤ T := by
        dsimp only [T]
        linarith only [(radialEndpointRadius us).coe_nonneg]
      have hs : ∀ q ∈ a :: b :: xs, q.weight ∈ us := by
        intro q hq
        exact List.mem_map.mpr ⟨q, hq, rfl⟩
      have h := hD d ((le_max_left D 4).trans hd) Ω hfinite hpos T hT le_rfl
        0 us a b xs hs hu hC τ hτ
      have he : sourceRadialListRelativeTrace Ω 0 τ hτ (a :: b :: xs) =
          sourceRadialRelativeTrace Ω 0 τ hτ a b xs := by
        simp only [sourceRadialListRelativeTrace, sourceRadialRelativeTrace, sourceRadialFreeTrace]
      rw [he]
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (relativeHeatMass_nonneg Ω hfinite hpos hd4))

end HighDimensionalNeumannPolya
