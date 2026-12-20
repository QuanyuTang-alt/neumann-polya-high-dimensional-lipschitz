module

public import HighDimensionalNeumannPolya.SharpFrameAverage
public import HighDimensionalNeumannPolya.RegularizedCappedLimit
public import HighDimensionalNeumannPolya.SharpMomentLimit

/-!
The quantitative conclusion of the integration step. The dimension
threshold may depend on all previously fixed parameters. The choice of
the spectral interval is made after the translation scale.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped NNReal Topology

namespace HighDimensionalNeumannPolya

namespace NormalizedDomain

variable {q T η : ℝ}

theorem upper_by_smooth_frame (hq : 0 < q) (hq' : q ≤ 1/16) (hT : 1 ≤ T)
    (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (a : ℝ) (ha : 0 < a), a < δ →
      ∀ (ε : ℝ≥0), (ε : ℝ) ≤ δ →
      ∀ u v : ℝ, 1/2 ≤ u → u < v → v ≤ 2 → 1-δ ≤ u → v ≤ 1+δ →
      ∃ d₀ : ℕ, ∀ X : NormalizedDomain, d₀ ≤ X.d →
      ∀ c : ℝ, 0 < c → X.excess < c → X.HasFrameBound ε ha hq T u v (η/6) →
        X.relative (cappedMoment q T) / X.B ≤ 2*c + η := by
  have hqT : q ≤ T := by linarith
  have hη' : 0 < η/6 := by positivity
  obtain ⟨δ₁, hδ₁, hr⟩ := regularized_capped_limit hq hqT hη'
  obtain ⟨δ₂, hδ₂, hg⟩ := gaussian_average_accuracy hq hqT hη'
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro a ha ha' ε hε u v hu huv hv hu' hv'
  obtain ⟨D, hm⟩ := gaussianMean_le_frameStep ε ha hq (by linarith) hqT hu huv hη'
  have hδ := min_le_right δ₁ δ₂
  refine ⟨max 4 D, ?_⟩
  intro X hd c hc he hb
  have hd₄ := (le_max_left _ _).trans hd
  have hh := X.integrated_frame_bound ha hq hqT hc he hη' hb
    (hm X ((le_max_right _ _).trans hd))
    (hg ε (hε.trans hδ) u v hu huv hv (by linarith only [hu', hδ])
      (by linarith only [hv', hδ]) X hd₄ a ha)
  have hl := (abs_le.mp (hr X hd₄ a ha (lt_min_iff.mp ha').1)).1
  rw [div_le_iff₀ X.B_pos]
  linarith only [hh, hl]

end NormalizedDomain

/-- A sufficient form of the comparison between a sharp threshold and
its smooth averages. Only the one-sided estimate is needed. -/
def SmoothFrameComparison : Prop :=
  ∀ q T η δ : ℝ, ∀ hq : 0 < q, q ≤ 1/16 → 1 ≤ T → 0 < η → 0 < δ →
    ∃ (a : ℝ) (ha : 0 < a), a < δ ∧ ∃ ε : ℝ≥0, (ε : ℝ) ≤ δ ∧
      ∃ u v : ℝ, 1/2 ≤ u ∧ u < v ∧ v ≤ 2 ∧ 1-δ ≤ u ∧ v ≤ 1+δ ∧
        ∃ D : ℕ, ∀ X : NormalizedDomain, D ≤ X.d → X.HasFrameBound ε ha
          hq T u v η

/-- The original small spectral tail assertion, restricted to excess at
most one, which contains all counterexample sequences. -/
def SmallVarianceTail : Prop :=
  ∀ X : ℕ → NormalizedDomain, Tendsto (fun n => (X n).d) atTop atTop →
    (∀ n, (X n).excess ≤ 1) → ∀ q : ℕ → ℝ, (∀ n, 0 < q n) → Tendsto q atTop (𝓝 0) →
      Tendsto (fun n => (X n).tail (q n) / (X n).B) atTop (𝓝 0)

theorem sharpGoal_of_frame_and_tail (hf : SmoothFrameComparison) (ht : SmallVarianceTail) :
    SharpGoal := by
  refine sharpGoal_of_moment_bounds ht ?_
  intro c X hc _ hd he q T hq hq' hT η hη
  obtain ⟨δ, hδ, hupp⟩ := NormalizedDomain.upper_by_smooth_frame hq hq' hT hη
  obtain ⟨a, ha, ha', ε, hε, u, v, hu, huv, hv, hu', hv', D, hD⟩ :=
    hf q T (η/6) δ hq hq' hT (by positivity) hδ
  obtain ⟨D', hd'⟩ := hupp a ha ha' ε hε u v hu huv hv hu' hv'
  filter_upwards [hd.eventually (eventually_ge_atTop D), hd.eventually (eventually_ge_atTop D')]
    with n hn hn'
  exact hd' (X n) hn' c hc (he n) (hD (X n) hn)

end HighDimensionalNeumannPolya
