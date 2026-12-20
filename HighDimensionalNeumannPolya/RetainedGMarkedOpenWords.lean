module

public import HighDimensionalNeumannPolya.RetainedGMarkedMixedWords
public import HighDimensionalNeumannPolya.MarkedOpenProjectionWords

/-!
Open retained projection paths with their literal final multiplier.
The endpoint is merged with every cutoff power before the final
commutator is estimated. This is the reduction used next to damped factors.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def retainedGMarkedOpenBudget (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ T R : ℝ)
    (z : RetainedGPowers) (us : List PositiveRetainedGPowers) (v : PositiveRetainedGPowers) : ℝ :=
  (retainedGPrefixHilbertSchmidtBudget ε a ha δ T R z us +
    retainedGMarkedCommutatorConstant ε a ha δ T (us.foldl RetainedGPowers.advance z) +
      retainedGMarkedCommutatorConstant ε a ha δ T z * retainedGProductBudget δ R us) *
        fixedProductLowXBound δ R v.powers.retained.powers +
          retainedGMarkedCommutatorConstant ε a ha δ T
            ((us.foldl RetainedGPowers.advance z).advance v)

variable {d : ℕ}

theorem retainedGMarkedOpenWord_bound (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R)
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G : ℝ) {H : ℝ} (hH : 0 ≤ H) (z : RetainedGPowers)
    (us : List PositiveRetainedGPowers) (v : PositiveRetainedGPowers) :
    let P := positionProjection Ω
    let letter := retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G
    let M := fun s => (retainedGMarkedSymbol ε ha (hδ.trans_le hδt) hl r hr R G H s).operator volume
    let final := (us.foldl RetainedGPowers.advance z).advance v
    IsHilbertSchmidt
      (M z * projectionWord P (us.map letter) * (letter v).operator - M final * P) ∧
      hilbertSchmidtNorm
        (M z * projectionWord P (us.map letter) * (letter v).operator - M final * P) ≤
          fixedProductMarkGain ε .highG H * retainedGMarkedOpenBudget ε a ha δ T R z us v *
            Real.sqrt (relativeHeatMass Ω hfinite) := by
  let P := positionProjection Ω
  let letter := retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G
  let M (s : RetainedGPowers) :=
    (retainedGMarkedSymbol ε ha (hδ.trans_le hδt) hl r hr R G H s).operator volume
  let C := retainedGMarkedCommutatorConstant ε a ha δ T
  have hm (s : RetainedGPowers) (u : PositiveRetainedGPowers) :
      M (s.advance u) = M s * (letter u).operator :=
    retainedGMarkedSymbol_operator_mul ε ha hδ hδt hl hR r hr G H s u.powers u.positiveCutoff
  have hmarked (s : RetainedGPowers) : IsHilbertSchmidt (M s * P - P * M s) ∧
      hilbertSchmidtNorm (M s * P - P * M s) ≤
        fixedProductMarkGain ε .highG H * C s * Real.sqrt (relativeHeatMass Ω hfinite) :=
    retainedGMarkedSymbol_commutator_control Ω hfinite hpos hd ε ha hδ hδt htT hl hl2 hp
      r hr R G hH s
  have hc (u : PositiveRetainedGPowers) :
      ProjectionLetterControlled P (relativeHeatMass Ω hfinite) (letter u) :=
    retainedGProjectionLetter_controlled Ω hfinite hpos hd ε ha hδ hδt htT hl hl2 hR hp r hr G u
  have h := projectionPrefix_open_reduction P (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (relativeHeatMass_nonneg Ω hfinite hpos hd)
    (fixedProductMarkGain_pos ε .highG H).le M RetainedGPowers.advance C
    (fun _ => Real.sqrt_nonneg _) letter us v (fun s u _ => hm s u) (fun s => hm s v)
    hmarked (fun u _ => hc u) (hc v).1 z
  have hbudgets := retainedGPrefix_budgets ε ha hδ hδt hl hR r hr T G z us
  refine ⟨h.1, ?_⟩
  simpa only [prefixOpenHilbertSchmidtBudget, letter, C, hbudgets.1, hbudgets.2.2,
    retainedGProjectionLetter_bound, retainedGMarkedOpenBudget, M, P] using h.2

end HighDimensionalNeumannPolya
