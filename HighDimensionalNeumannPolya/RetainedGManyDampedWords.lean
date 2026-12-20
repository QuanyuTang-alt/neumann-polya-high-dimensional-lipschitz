module

public import HighDimensionalNeumannPolya.RetainedGCompactWords
public import HighDimensionalNeumannPolya.RetainedGMarkedOpenWords
public import HighDimensionalNeumannPolya.OpenPrefixMixedTrace

/-!
Actual retained words with any number of damped vertices.
Two selected damped factors carry the Hilbert--Schmidt estimates;
every remaining kernel and coefficient retains its fixed-damping bound.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def retainedGCompactDampedHSConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T R : ℝ) (τ : ℝ≥0) (before after : List RetainedGKernelLetter)
    (v : PositiveRetainedGPowers) : ℝ :=
  retainedGCompactWordBudget δ R τ before * retainedGCompactWordBudget δ R τ after *
    Real.sqrt (retainedGAnchoredSquareConstant ε a ha δ T v.powers)

theorem retainedGCompactDampedHSConstant_nonneg (ε : ℝ≥0) {a δ T R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hR : 0 ≤ R) (τ : ℝ≥0)
    (before after : List RetainedGKernelLetter) (v : PositiveRetainedGPowers) :
    0 ≤ retainedGCompactDampedHSConstant ε a ha δ T R τ before after v :=
  mul_nonneg (mul_nonneg (retainedGCompactWordBudget_nonneg hδ hR τ before)
    (retainedGCompactWordBudget_nonneg hδ hR τ after)) (Real.sqrt_nonneg _)

variable {d : ℕ}

theorem retainedGMarkedDamped_manyWords_bound (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R)
    (hp : 2 * (|t + 1 + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G : ℝ) {H : ℝ} (hH : 0 ≤ H) (z : RetainedGPowers)
    (τ : ℝ≥0) (hτ : 0 < τ) (before after : List RetainedGKernelLetter)
    (v : PositiveRetainedGPowers) :
    let S := retainedGMarkedAnchoredDampedOperator Ω ε ha (hδ.trans_le hδt) hl r hr R G H z τ hτ
    let Y := retainedGCompactWordOperator Ω ε ha hδ hδt hl hR r hr G τ hτ
      (before ++ (v, .damped) :: after)
    IsTraceClass (S * Y) ∧ ‖operatorTrace (S * Y)‖ ≤
      Real.sqrt (fixedProductMarkGain ε .highG H) *
        (Real.sqrt (retainedGMarkedAnchoredSquareConstant ε a ha δ T z) *
          retainedGCompactDampedHSConstant ε a ha δ T R τ before after v) *
            relativeHeatMass Ω hfinite := by
  have hS := retainedGMarkedAnchoredDamped_bounds Ω hfinite hpos hd ε
    ha hδ hδt htT hl hl2 hp r hr R G hH z τ hτ
  have hY := retainedGCompactWordOperator_damped_hilbertSchmidt_bound Ω hfinite hpos hd ε
    ha hδ hδt htT hl hl2 hR hp r hr G τ hτ before after v
  have hclass := hilbertSchmidt_mul_isTraceClass hS.1 hY.1
  refine ⟨hclass, ?_⟩
  apply (norm_operatorTrace_le_traceNorm hclass).trans
  apply (traceNorm_hilbertSchmidt_mul_le hS.1 hY.1).trans
  apply (mul_le_mul hS.2.1 hY.2 (hilbertSchmidtNorm_nonneg _)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _))).trans_eq
  calc
    _ = Real.sqrt (fixedProductMarkGain ε .highG H) *
      (Real.sqrt (retainedGMarkedAnchoredSquareConstant ε a ha δ T z) *
        retainedGCompactDampedHSConstant ε a ha δ T R τ before after v) *
          Real.sqrt (relativeHeatMass Ω hfinite) ^ 2 := by
      dsimp only [retainedGCompactDampedHSConstant]
      ring
    _ = _ := by rw [Real.sq_sqrt (relativeHeatMass_nonneg Ω hfinite hpos hd)]

theorem retainedGMarkedPosition_manyDampedWords_bound (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R)
    (hp : 2 * (|t + 1 + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G : ℝ) {H : ℝ} (hH : 0 ≤ H) (z : RetainedGPowers)
    (us : List PositiveRetainedGPowers) (v : PositiveRetainedGPowers)
    (τ : ℝ≥0) (hτ : 0 < τ) (before after : List RetainedGKernelLetter)
    (w : PositiveRetainedGPowers) :
    let P := positionProjection Ω
    let letter := retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G
    let M := (retainedGMarkedSymbol ε ha (hδ.trans_le hδt) hl r hr R G H z).operator volume
    let S := retainedGAnchoredDampedOperator Ω ε ha hδ hδt hl hR r hr G v τ hτ
    let Y := retainedGCompactWordOperator Ω ε ha hδ hδt hl hR r hr G τ hτ
      (before ++ (w, .damped) :: after)
    let final := (us.foldl RetainedGPowers.advance z).advance v
    let s := retainedGCompactDampedHSConstant ε a ha δ T R τ before after w
    IsTraceClass ((M * projectionWord P (us.map letter)) * S * Y) ∧
      ‖operatorTrace ((M * projectionWord P (us.map letter)) * S * Y)‖ ≤
        (fixedProductMarkGain ε .highG H *
          ((retainedGMarkedOpenBudget ε a ha δ T R z us v +
            retainedGMarkedCommutatorConstant ε a ha δ T final) * (2 / τ) * s) +
          Real.sqrt (fixedProductMarkGain ε .highG H) *
            (Real.sqrt (retainedGMarkedAnchoredSquareConstant ε a ha δ T final) * s)) *
              relativeHeatMass Ω hfinite := by
  have ht : 0 < t := hδ.trans_le hδt
  have hp0 : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht.le]
    have hp' := hp
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 1 + 800 * (ε : ℝ) ^ 2)] at hp'
    linarith only [hp', sq_nonneg (ε : ℝ)]
  have hred := retainedGMarkedOpenWord_bound Ω hfinite hpos hd ε ha hδ hδt htT hl hl2 hR
    hp0 r hr G hH z us v
  let final := (us.foldl RetainedGPowers.advance z).advance v
  have hcomm := retainedGMarkedSymbol_commutator_control Ω hfinite hpos hd ε
    ha hδ hδt htT hl hl2 hp0 r hr R G hH final
  have hS := retainedGMarkedAnchoredDamped_bounds Ω hfinite hpos hd ε
    ha hδ hδt htT hl hl2 hp r hr R G hH final τ hτ
  have hY := retainedGCompactWordOperator_damped_hilbertSchmidt_bound Ω hfinite hpos hd ε
    ha hδ hδt htT hl hl2 hR hp r hr G τ hτ before after w
  have hbudgets := retainedGPrefix_budgets ε ha hδ hδt hl hR r hr T G z us
  have hopen : 0 ≤ retainedGMarkedOpenBudget ε a ha δ T R z us v := by
    have h := prefixOpenHilbertSchmidtBudget_nonneg RetainedGPowers.advance
      (retainedGMarkedCommutatorConstant ε a ha δ T) (fun _ => Real.sqrt_nonneg _)
      (retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G) z us v
    dsimp only [prefixOpenHilbertSchmidtBudget] at h
    rw [hbudgets.1, hbudgets.2.2, retainedGProjectionLetter_bound] at h
    exact h
  have h := openPrefix_mixed_trace_le (positionProjection Ω)
    ((retainedGMarkedSymbol ε ha ht hl r hr R G H z).operator volume *
      projectionWord (positionProjection Ω)
        (us.map (retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G)) *
          (retainedGPowerSymbol ε ha hδ hδt hl hR r hr G v.powers v.positiveCutoff).operator volume)
    ((retainedGMarkedSymbol ε ha ht hl r hr R G H final).operator volume)
    (dampedPositionOperator Ω τ hτ) ((physicalSupportAnchorSymbol ε t).operator volume)
    (retainedGCompactWordOperator Ω ε ha hδ hδt hl hR r hr G τ hτ
      (before ++ (w, .damped) :: after))
    (norm_positionProjection_le Ω) (relativeHeatMass_nonneg Ω hfinite hpos hd)
    (fixedProductMarkGain_pos ε .highG H).le hopen (Real.sqrt_nonneg _) (by positivity)
    hred.1 hred.2 hcomm.1 hcomm.2 (norm_dampedPositionOperator_le Ω hτ)
    ((physicalSupportAnchorSymbol ε t).norm_operator_le volume) hY.1 hY.2 hS.1 hS.2.1
  simpa only [retainedGAnchoredDampedOperator, retainedGMarkedAnchoredDampedOperator,
    retainedGProjectionLetter, symbolProjectionLetter, retainedGCompactDampedHSConstant,
    retainedGMarkedCommutatorConstant, final, mul_assoc] using h

end HighDimensionalNeumannPolya
