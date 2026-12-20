module

public import HighDimensionalNeumannPolya.RetainedGAnchoredProfiles
public import HighDimensionalNeumannPolya.RetainedGMarkedMixedWords
public import HighDimensionalNeumannPolya.UncompressedMixedTrace

/-!
Literal retained words beginning at a marked position vertex and meeting
one damped vertex. The original initial multiplier is restored explicitly.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def retainedGMarkedAnchoredWordConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T R : ℝ) (z : RetainedGPowers) (us : List PositiveRetainedGPowers)
    (v : PositiveRetainedGPowers) : ℝ :=
  Real.sqrt (retainedGAnchoredSquareConstant ε a ha δ T v.powers) *
    (retainedGPrefixHilbertSchmidtBudget ε a ha δ T R z us +
      retainedGMarkedCommutatorConstant ε a ha δ T (us.foldl RetainedGPowers.advance z)) +
    retainedGMarkedAnchoredTraceConstant ε a ha δ T
      ((us.foldl RetainedGPowers.advance z).advance v) +
    retainedGMarkedCommutatorConstant ε a ha δ T z * retainedGProductBudget δ R us *
      Real.sqrt (retainedGAnchoredSquareConstant ε a ha δ T v.powers)

variable {d : ℕ}

theorem retainedGMarkedAnchoredWord_bound (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R)
    (hp : 2 * (|t + 1 + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G : ℝ) {H : ℝ} (hH : 0 ≤ H) (z : RetainedGPowers)
    (us : List PositiveRetainedGPowers) (v : PositiveRetainedGPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    let P := positionProjection Ω
    let letter := retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G
    let M := (retainedGMarkedSymbol ε ha (hδ.trans_le hδt) hl r hr R G H z).operator volume
    let S := retainedGAnchoredDampedOperator Ω ε ha hδ hδt hl hR r hr G v τ hτ
    IsTraceClass ((M * projectionWord P (us.map letter)) * S) ∧
      ‖operatorTrace ((M * projectionWord P (us.map letter)) * S)‖ ≤
        fixedProductMarkGain ε .highG H *
          retainedGMarkedAnchoredWordConstant ε a ha δ T R z us v *
            relativeHeatMass Ω hfinite := by
  have ht : 0 < t := hδ.trans_le hδt
  have hp0 : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht.le]
    have hp' := hp
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 1 + 800 * (ε : ℝ) ^ 2)] at hp'
    linarith only [hp', sq_nonneg (ε : ℝ)]
  let P := positionProjection Ω
  let letter := retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G
  let M (s : RetainedGPowers) :=
    (retainedGMarkedSymbol ε ha ht hl r hr R G H s).operator volume
  let C := retainedGMarkedCommutatorConstant ε a ha δ T
  let S := retainedGAnchoredDampedOperator Ω ε ha hδ hδt hl hR r hr G v τ hτ
  let final := us.foldl RetainedGPowers.advance z
  have hmerge (s : RetainedGPowers) (u : PositiveRetainedGPowers) (_hu : u ∈ us) :
      M (s.advance u) = M s * (letter u).operator :=
    retainedGMarkedSymbol_operator_mul ε ha hδ hδt hl hR r hr G H s u.powers u.positiveCutoff
  have hmarked (s : RetainedGPowers) : IsHilbertSchmidt (M s * P - P * M s) ∧
      hilbertSchmidtNorm (M s * P - P * M s) ≤
        fixedProductMarkGain ε .highG H * C s * Real.sqrt (relativeHeatMass Ω hfinite) :=
    retainedGMarkedSymbol_commutator_control Ω hfinite hpos hd ε ha hδ hδt htT
      hl hl2 hp0 r hr R G hH s
  have hc (u : PositiveRetainedGPowers) (_hu : u ∈ us) :
      ProjectionLetterControlled P (relativeHeatMass Ω hfinite) (letter u) :=
    retainedGProjectionLetter_controlled Ω hfinite hpos hd ε ha hδ hδt htT
      hl hl2 hR hp0 r hr G u
  have hS := retainedGAnchoredDamped_hilbertSchmidt_bound Ω hfinite hpos hd ε
    ha hδ hδt htT hl hl2 hR hp r hr G v τ hτ
  have hefree : M z * projectionFreeProduct (us.map letter) = M final :=
    projectionPrefix_freeProduct M RetainedGPowers.advance letter us hmerge z
  have heS : P * (M z * projectionFreeProduct (us.map letter)) * S =
      P * retainedGMarkedAnchoredDampedOperator Ω ε ha ht hl r hr
        R G H (final.advance v) τ hτ := by
    rw [hefree, mul_assoc]
    exact congrArg (P * ·)
      (retainedGMarkedSymbol_left_anchoredDamped Ω ε ha hδ hδt hl hR r hr G H final v τ hτ)
  have hsingle := retainedGMarkedAnchoredDamped_bounds Ω hfinite hpos hd ε
    ha hδ hδt htT hl hl2 hp r hr R G hH (final.advance v) τ hτ
  have hnfree : ‖operatorTrace (P * (M z * projectionFreeProduct (us.map letter)) * S)‖ ≤
      fixedProductMarkGain ε .highG H *
        retainedGMarkedAnchoredTraceConstant ε a ha δ T (final.advance v) *
          relativeHeatMass Ω hfinite := by
    rw [heS]
    exact hsingle.2.2.2
  have hcompressed := onePositionFactor_prefix_trace_le P (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (relativeHeatMass_nonneg Ω hfinite hpos hd)
    (fixedProductMarkGain_pos ε .highG H).le M RetainedGPowers.advance C
    (fun _ => Real.sqrt_nonneg _) letter us hmerge hmarked hc z S hS.1 hS.2
    (heS ▸ hsingle.2.2.1) hnfree
  have hcontrols : ∀ u ∈ us.map letter,
      ProjectionLetterControlled P (relativeHeatMass Ω hfinite) u := by
    intro u hu
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hu
    exact hc s hs
  have hresult := uncompressed_projectionPrefix_trace_le P (M z) S
    (positionProjection_idempotent Ω) (relativeHeatMass_nonneg Ω hfinite hpos hd)
    (fixedProductMarkGain_pos ε .highG H).le (Real.sqrt_nonneg _)
    (us.map letter) (hmarked z).1 (hmarked z).2 hS.1 hS.2
    (projectionWord_norm_le P (norm_positionProjection_le Ω) (us.map letter) hcontrols)
    hcompressed.1 hcompressed.2
  have hbudgets := retainedGPrefix_budgets ε ha hδ hδt hl hR r hr T G z us
  dsimp only [P, M, S, C, final, letter] at hresult
  rw [hbudgets.1, hbudgets.2.2] at hresult
  simpa only [retainedGMarkedAnchoredWordConstant, retainedGMarkedCommutatorConstant] using hresult

end HighDimensionalNeumannPolya
