module

public import HighDimensionalNeumannPolya.RetainedGAnchoredMixedWords

/-!
A marked damped vertex followed by any projection path. The coefficient
immediately following the damped kernel remains its actual right endpoint.
Trace rotation uses the proved trace-class supported damped factor.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem retainedGMarkedDamped_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) {a t l : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (R G H : ℝ) (z v : RetainedGPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    IsTraceClass (retainedGMarkedDampedOperator Ω ε ha ht hl r hr R G H z v τ hτ) := by
  let V := (retainedGSupportedSymbol ε ha ht hl r hr R G v).operator volume
  have hEV : (physicalSupportAnchorSymbol ε t).operator volume * V = V :=
    physicalSupportAnchorSymbol_operator_mul ε
      (physicalRetainedGPower_supported ε ha t l r R G v) _ (fun _ => rfl)
  have h := (retainedGMarkedAnchoredDamped_isTraceClass Ω hfinite ε ha ht hl r hr
    R G H z τ hτ).comp_right V
  change IsTraceClass (((retainedGMarkedSymbol ε ha ht hl r hr R G H z).operator volume *
    dampedPositionOperator Ω τ hτ * (physicalSupportAnchorSymbol ε t).operator volume) * V) at h
  rw [mul_assoc ((retainedGMarkedSymbol ε ha ht hl r hr R G H z).operator volume *
    dampedPositionOperator Ω τ hτ), hEV] at h
  exact h

theorem retainedGMarkedSingleDampedWord_bound (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G : ℝ) {H : ℝ} (hH : 0 ≤ H) (z v : RetainedGPowers)
    (us : List PositiveRetainedGPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    let P := positionProjection Ω
    let letter := retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G
    let S := retainedGMarkedDampedOperator Ω ε ha (hδ.trans_le hδt) hl r hr R G H z v τ hτ
    let final := us.foldl RetainedGPowers.advance z
    IsTraceClass (S * projectionWord P (us.map letter)) ∧
      ‖operatorTrace (S * projectionWord P (us.map letter))‖ ≤
        (Real.sqrt (fixedProductMarkGain ε .highG H) *
          (2 * Real.sqrt (retainedGMarkedDampedSquareConstant ε a ha δ T z v) *
            projectionCommutatorBudget (us.map letter)) +
          fixedProductMarkGain ε .highG H *
            retainedGMarkedDampedTraceConstant ε a ha δ T final v) * relativeHeatMass Ω hfinite := by
  have ht : 0 < t := hδ.trans_le hδt
  have hp0 : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht.le]
    have hp' := hp
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)] at hp'
    linarith only [hp', sq_nonneg (ε : ℝ)]
  let P := positionProjection Ω
  let letter := retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G
  let S := retainedGMarkedDampedOperator Ω ε ha ht hl r hr R G H z v τ hτ
  let M (s : RetainedGPowers) := (retainedGMarkedSymbol ε ha ht hl r hr R G H s).operator volume
  let V := (retainedGSupportedSymbol ε ha ht hl r hr R G v).operator volume
  let final := us.foldl RetainedGPowers.advance z
  have hmerge (s : RetainedGPowers) (u : PositiveRetainedGPowers) (_hu : u ∈ us) :
      M (s.advance u) = M s * (letter u).operator :=
    retainedGMarkedSymbol_operator_mul ε ha hδ hδt hl hR r hr G H s u.powers u.positiveCutoff
  have hefree : M z * projectionFreeProduct (us.map letter) = M final :=
    projectionPrefix_freeProduct M RetainedGPowers.advance letter us hmerge z
  have hcomm : projectionFreeProduct (us.map letter) * M z =
      M z * projectionFreeProduct (us.map letter) := by
    rw [retainedGProjectionWord_freeProduct ε ha hδ hδt hl hR r hr T G us]
    exact boundedSymbol_operator_mul_comm volume _ _
  have heS : projectionFreeProduct (us.map letter) * S =
      retainedGMarkedDampedOperator Ω ε ha ht hl r hr R G H final v τ hτ := by
    change projectionFreeProduct (us.map letter) * (M z * (dampedPositionOperator Ω τ hτ * V)) =
      M final * (dampedPositionOperator Ω τ hτ * V)
    rw [← mul_assoc, hcomm, hefree]
  have htS := retainedGMarkedDamped_isTraceClass Ω hfinite ε ha ht hl r hr R G H z v τ hτ
  have hS := retainedGMarkedDamped_hilbertSchmidt_bound Ω hfinite hpos hd ε
    ha hδ hδt htT hl hl2 hp r hr R G hH z v τ hτ
  have hsingle := retainedGMarkedDamped_bounds Ω hfinite hpos hd ε
    ha hδ hδt htT hl hl2 hp r hr R G hH final v τ hτ
  have he : operatorTrace (S * (P * projectionFreeProduct (us.map letter))) =
      operatorTrace (P * retainedGMarkedDampedOperator Ω ε ha ht hl r hr
        R G H final v τ hτ) := by
    have hc := (operatorTrace_cyclic htS (P * projectionFreeProduct (us.map letter))).symm
    change operatorTrace (S * (P * projectionFreeProduct (us.map letter))) =
      operatorTrace ((P * projectionFreeProduct (us.map letter)) * S) at hc
    rw [mul_assoc, heS] at hc
    exact hc
  have hnfree : ‖operatorTrace (S * (P * projectionFreeProduct (us.map letter)))‖ ≤
      fixedProductMarkGain ε .highG H *
        retainedGMarkedDampedTraceConstant ε a ha δ T final v * relativeHeatMass Ω hfinite := by
    rw [he]
    simpa only [PositionKernelKind.amplitude, mul_one] using hsingle.2.2
  have hc : ∀ u ∈ us.map letter, ProjectionLetterControlled P (relativeHeatMass Ω hfinite) u := by
    intro u hu
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
    exact retainedGProjectionLetter_controlled Ω hfinite hpos hd ε ha hδ hδt htT
      hl hl2 hR hp0 r hr G w
  have h := onePositionFactor_projectionWord_trace_le P (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (relativeHeatMass_nonneg Ω hfinite hpos hd)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (us.map letter) hc hS.1 hS.2
    (htS.comp_right _) hnfree
  refine ⟨h.1, h.2.trans_eq ?_⟩
  ring

end HighDimensionalNeumannPolya
