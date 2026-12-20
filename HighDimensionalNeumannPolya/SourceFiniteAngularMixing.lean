module

public import HighDimensionalNeumannPolya.SourceFrameFrozenTrace
public import HighDimensionalNeumannPolya.SourceSingleAngularMixing

/-!
Genuine mixing of every fixed finite source word with smooth compact
radial and angular weights and at least two kernels. The threshold is
chosen before every domain, admissible translation and common shift.
Both the source trace and its free integral are the original ones.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def sourceFrameAngularProductLipschitzConstant : List SourceFrameCompactLetter → ℝ≥0
  | [] => 0
  | a :: as => ⟨‖a.weight.angular‖ * sourceFrameAngularProductLipschitzConstant as +
      ‖sourceFrameAngularProduct as‖ * a.weight.lipschitzConstant, by positivity⟩

theorem sourceFrameAngularProduct_lipschitz (as : List SourceFrameCompactLetter) :
    LipschitzWith (sourceFrameAngularProductLipschitzConstant as)
      (sourceFrameAngularProduct as) := by
  induction as with
  | nil => exact LipschitzWith.const (1 : ℝ)
  | cons a as ih =>
    exact boundedAngular_lipschitz_mul a.weight.angular (sourceFrameAngularProduct as)
      a.weight.lipschitz ih

def sourceFrameAngularFreezingShell (V : ℝ) (as : List SourceFrameCompactLetter) : ℝ :=
  V + radialEndpointRadius (sourceFrameCompactProfiles as) +
    (sourceFrameCompactCutoff as).radius

def sourceFrameAngularFreezingBound (V : ℝ) (ε τ : ℝ≥0) (hτ : 0 < τ)
    (a b : SourceFrameCompactLetter) (as : List SourceFrameCompactLetter) : ℝ :=
  |sourceFrameAngularFreezingConstant ε (sourceFrameAngularFreezingShell V (a :: b :: as))
    τ hτ (sourceFrameCompactCutoff (a :: b :: as)) (b :: as) a []|

theorem sourceFrameAngularFreezingShell_nonneg {V : ℝ} (hV : 0 ≤ V)
    (as : List SourceFrameCompactLetter) : 0 ≤ sourceFrameAngularFreezingShell V as := by
  unfold sourceFrameAngularFreezingShell
  positivity

theorem sourceFrameAngularFreezingShell_enclosed {V v : ℝ} (hv : |v| ≤ V)
    (as : List SourceFrameCompactLetter) :
    (∀ a ∈ as, v + a.weight.radial.radius ≤ sourceFrameAngularFreezingShell V as) ∧
      v + (sourceFrameCompactCutoff as).radius ≤ sourceFrameAngularFreezingShell V as := by
  have hvV := (le_abs_self v).trans hv
  constructor
  · intro a ha
    have hr : (a.weight.radial.radius : ℝ) ≤ radialEndpointRadius (sourceFrameCompactProfiles as) :=
      by exact_mod_cast (le_radialEndpointRadius (sourceFrameCompactProfiles as) a.weight.radial
        (List.mem_map.mpr ⟨a, ha, rfl⟩))
    unfold sourceFrameAngularFreezingShell
    have hc := (sourceFrameCompactCutoff as).radius.coe_nonneg
    linarith only [hvV, hr, hc]
  · unfold sourceFrameAngularFreezingShell
    have hr := (radialEndpointRadius (sourceFrameCompactProfiles as)).coe_nonneg
    linarith only [hvV, hr]

theorem uniform_sourceFrameAngularFreezing {V : ℝ} (hV : 0 ≤ V)
    (ε : ℝ≥0) (a b : SourceFrameCompactLetter) (as : List SourceFrameCompactLetter)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ r : Point d, (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
          ∀ v : ℝ, |v| ≤ V →
            let F := sourceFrameRelativeTrace Ω v τ hτ ε r (a :: b :: as)
            let G := sourceRadialAngularRelativeTrace Ω v τ hτ ε r
              (sourceFrameAngularProduct (a :: b :: as)) (sourceFrameRadialLetters (a :: b :: as))
            Integrable (fun U => F U - G U) (frameAverage d) ∧
              (∫ U, ‖F U - G U‖ ∂frameAverage d) ≤
                sourceFrameAngularFreezingBound V ε τ hτ a b as *
                  relativeHeatMass Ω hfinite / Real.sqrt d := by
  let T := sourceFrameAngularFreezingShell V (a :: b :: as)
  have hT : 0 ≤ T := sourceFrameAngularFreezingShell_nonneg hV _
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * T)
  refine ⟨max D 4, le_max_right _ _, ?_⟩
  intro d hd Ω hfinite hpos r hr v hv
  have hd4 := (le_max_right D 4).trans hd
  have hdd : (D : ℝ) ≤ d := by exact_mod_cast (le_max_left D 4).trans hd
  have hp : 2 * |T| ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg hT]
    linarith only [hD, hdd]
  have he := sourceFrameAngularFreezingShell_enclosed hv (a :: b :: as)
  have h := sourceFrameAngularFreezing_trace_le Ω hfinite hpos hd4 ε r hr
    (sourceFrameCompactCutoff (a :: b :: as)) a [] (b :: as) he.1 he.2 hT le_rfl hp hτ
  have hi := h.1.congr (Filter.Eventually.of_forall fun U =>
    (sourceFrameRelativeTrace_sub_frozen_eq Ω hfinite v hτ ε r a b as U).symm)
  refine ⟨hi, ?_⟩
  simp_rw [sourceFrameRelativeTrace_sub_frozen_eq Ω hfinite v hτ ε r a b as]
  apply h.2.trans
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (relativeHeatMass_nonneg Ω hfinite hpos hd4)
  exact le_abs_self _

theorem uniform_sourceFrameAngularFreezing_smallError {V : ℝ} (hV : 0 ≤ V)
    (ε : ℝ≥0) (a b : SourceFrameCompactLetter) (as : List SourceFrameCompactLetter)
    (τ : ℝ≥0) (hτ : 0 < τ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ r : Point d, (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
          ∀ v : ℝ, |v| ≤ V →
            let F := sourceFrameRelativeTrace Ω v τ hτ ε r (a :: b :: as)
            let G := sourceRadialAngularRelativeTrace Ω v τ hτ ε r
              (sourceFrameAngularProduct (a :: b :: as)) (sourceFrameRadialLetters (a :: b :: as))
            Integrable (fun U => F U - G U) (frameAverage d) ∧
              (∫ U, ‖F U - G U‖ ∂frameAverage d) ≤ δ * relativeHeatMass Ω hfinite := by
  obtain ⟨D, hD4, hD⟩ := uniform_sourceFrameAngularFreezing hV ε a b as τ hτ
  let C := sourceFrameAngularFreezingBound V ε τ hτ a b as
  have hC : 0 ≤ C := abs_nonneg _
  obtain ⟨Dδ, hDδ⟩ := exists_nat_ge ((C / δ) ^ 2)
  refine ⟨max D Dδ, hD4.trans (le_max_left _ _), ?_⟩
  intro d hd Ω hfinite hpos r hr v hv
  have hdD := (le_max_left D Dδ).trans hd
  have hd4 := hD4.trans hdD
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hdd : (Dδ : ℝ) ≤ d := by exact_mod_cast (le_max_right D Dδ).trans hd
  have hs : C / δ ≤ Real.sqrt d := by
    have he := Real.sq_sqrt hdpos.le
    have hn := Real.sqrt_nonneg (d : ℝ)
    have hsq := hDδ.trans hdd
    nlinarith only [he, hn, hsq, div_nonneg hC hδ.le]
  have hc : C / Real.sqrt d ≤ δ := by
    have h := (div_le_iff₀ hδ).mp hs
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hdpos)).mpr (by linarith only [h])
  have h := hD d hdD Ω hfinite hpos r hr v hv
  refine ⟨h.1, h.2.trans ?_⟩
  calc
    _ = (C / Real.sqrt d) * relativeHeatMass Ω hfinite := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (relativeHeatMass_nonneg Ω hfinite hpos hd4)

theorem uniform_sourceFiniteAngularMixing {V : ℝ} (hV : 0 ≤ V)
    (ε : ℝ≥0) (a b : SourceFrameCompactLetter) (as : List SourceFrameCompactLetter)
    (τ : ℝ≥0) (hτ : 0 < τ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ r : Point d, (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
          ∀ v : ℝ, |v| ≤ V →
            Integrable (sourceFrameRelativeTrace Ω v τ hτ ε r (a :: b :: as)) (frameAverage d) ∧
              ‖(∫ U, sourceFrameRelativeTrace Ω v τ hτ ε r (a :: b :: as) U ∂frameAverage d) -
                (gaussianAngularMean ε r (sourceFrameAngularProduct (a :: b :: as)) : ℂ) *
                  (Real.exp v : ℂ) * sourceRadialRelativeTrace Ω 0 τ hτ
                    a.radialLetter b.radialLetter (sourceFrameRadialLetters as)‖ ≤
                δ * relativeHeatMass Ω hfinite := by
  let w := sourceFrameAngularProduct (a :: b :: as)
  let A : ℝ≥0 := ⟨‖w‖, norm_nonneg _⟩
  let K := sourceFrameAngularProductLipschitzConstant (a :: b :: as)
  obtain ⟨DF, _, hDF⟩ := uniform_sourceFrameAngularFreezing_smallError hV ε a b as τ hτ
    (half_pos hδ)
  obtain ⟨DM, hDM⟩ := uniform_sourceSingleAngularMixing_smallError hV A K ε
    a.radialLetter b.radialLetter (sourceFrameRadialLetters as) τ hτ (half_pos hδ)
  refine ⟨max DF DM, ?_⟩
  intro d hd Ω hfinite hpos r hr v hv
  let F := sourceFrameRelativeTrace Ω v τ hτ ε r (a :: b :: as)
  let G := sourceRadialAngularRelativeTrace Ω v τ hτ ε r w
    (sourceFrameRadialLetters (a :: b :: as))
  have hF := hDF d ((le_max_left DF DM).trans hd) Ω hfinite hpos r hr v hv
  have hG := (integral_sourceRadialAngularRelativeTrace Ω hfinite v hτ ε r w
    (sourceFrameRadialLetters (a :: b :: as)) (by
      simp only [sourceFrameRadialLetters, List.length_map, List.length_cons]; omega)).1
  have hFG : Integrable (fun U => F U - G U) (frameAverage d) := hF.1
  have hi : Integrable F (frameAverage d) :=
    (hFG.add hG).congr (Filter.Eventually.of_forall fun U => by
      change (F U - G U) + G U = F U
      ring)
  have hm := hDM d ((le_max_right DF DM).trans hd) Ω hfinite hpos r hr w le_rfl
    (sourceFrameAngularProduct_lipschitz _) v hv
  have he : (∫ U, F U ∂frameAverage d) - (∫ U, G U ∂frameAverage d) =
      ∫ U, F U - G U ∂frameAverage d := (integral_sub hi hG).symm
  have hn : ‖(∫ U, F U ∂frameAverage d) - (∫ U, G U ∂frameAverage d)‖ ≤
      (δ / 2) * relativeHeatMass Ω hfinite := by
    rw [he]
    exact (norm_integral_le_integral_norm _).trans hF.2
  refine ⟨hi, ?_⟩
  calc
    _ = ‖((∫ U, F U ∂frameAverage d) - (∫ U, G U ∂frameAverage d)) +
      ((∫ U, G U ∂frameAverage d) - (gaussianAngularMean ε r w : ℂ) *
        (Real.exp v : ℂ) * sourceRadialRelativeTrace Ω 0 τ hτ
          a.radialLetter b.radialLetter (sourceFrameRadialLetters as))‖ := by congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ (δ / 2) * relativeHeatMass Ω hfinite + (δ / 2) * relativeHeatMass Ω hfinite :=
      add_le_add hn hm
    _ = _ := by ring

end HighDimensionalNeumannPolya
