module

public import HighDimensionalNeumannPolya.RetainedGClosedWordIdentification
public import HighDimensionalNeumannPolya.OpenPrefixHilbertSchmidt

/-!
A marked position path, one genuine damped factor, and an arbitrary
remaining position path. The right coefficient of the damped factor is
retained. The remaining path is reduced with the marked Hilbert--Schmidt
gain before the actual free product is cyclically merged.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def retainedGMarkedOpenDampedConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T R : ℝ) (z : RetainedGPowers) (us : List PositiveRetainedGPowers)
    (v : PositiveRetainedGPowers) (τ : ℝ≥0) : ℝ :=
  (retainedGMarkedOpenBudget ε a ha δ T R z us v +
    retainedGMarkedCommutatorConstant ε a ha δ T
      ((us.foldl RetainedGPowers.advance z).advance v)) * (2 / τ)

theorem retainedGMarkedOpenBudget_nonneg (ε : ℝ≥0) {a δ T R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hR : 0 ≤ R)
    (z : RetainedGPowers) (us : List PositiveRetainedGPowers)
    (v : PositiveRetainedGPowers) :
    0 ≤ retainedGMarkedOpenBudget ε a ha δ T R z us v := by
  have hp : 0 ≤ retainedGPrefixHilbertSchmidtBudget ε a ha δ T R z us := by
    induction us generalizing z with
    | nil => exact le_rfl
    | cons u us ih =>
      exact add_nonneg
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
          (fixedProductLowXBound_nonneg hδ hR _)) (retainedGProductBudget_nonneg hδ hR us))
        (ih (z.advance u))
  have hu := retainedGProductBudget_nonneg hδ hR us
  have hv := fixedProductLowXBound_nonneg hδ hR v.powers.retained.powers
  unfold retainedGMarkedOpenBudget retainedGMarkedCommutatorConstant
  positivity

variable {d : ℕ}

theorem retainedGMarkedOpenDamped_hilbertSchmidt_bound (Ω : Opens (Point d))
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
    let final := (us.foldl RetainedGPowers.advance z).advance v
    IsHilbertSchmidt ((M * projectionWord P (us.map letter)) * S) ∧
      hilbertSchmidtNorm ((M * projectionWord P (us.map letter)) * S) ≤
        (fixedProductMarkGain ε .highG H *
          retainedGMarkedOpenDampedConstant ε a ha δ T R z us v τ +
            Real.sqrt (fixedProductMarkGain ε .highG H) *
              Real.sqrt (retainedGMarkedAnchoredSquareConstant ε a ha δ T final)) *
                Real.sqrt (relativeHeatMass Ω hfinite) := by
  have ht : 0 < t := hδ.trans_le hδt
  have hp0 : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht.le]
    have hp' := hp
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 1 + 800 * (ε : ℝ) ^ 2)] at hp'
    linarith only [hp', sq_nonneg (ε : ℝ)]
  let final := (us.foldl RetainedGPowers.advance z).advance v
  have hred := retainedGMarkedOpenWord_bound Ω hfinite hpos hd ε ha hδ hδt htT hl hl2 hR
    hp0 r hr G hH z us v
  have hcomm := retainedGMarkedSymbol_commutator_control Ω hfinite hpos hd ε
    ha hδ hδt htT hl hl2 hp0 r hr R G hH final
  have hS := retainedGMarkedAnchoredDamped_bounds Ω hfinite hpos hd ε
    ha hδ hδt htT hl hl2 hp r hr R G hH final τ hτ
  have h := openPrefix_hilbertSchmidt_le (positionProjection Ω)
    ((retainedGMarkedSymbol ε ha ht hl r hr R G H z).operator volume *
      projectionWord (positionProjection Ω)
        (us.map (retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G)) *
          (retainedGPowerSymbol ε ha hδ hδt hl hR r hr G v.powers v.positiveCutoff).operator volume)
    ((retainedGMarkedSymbol ε ha ht hl r hr R G H final).operator volume)
    (dampedPositionOperator Ω τ hτ) ((physicalSupportAnchorSymbol ε t).operator volume)
    (norm_positionProjection_le Ω) (fixedProductMarkGain_pos ε .highG H).le
    (retainedGMarkedOpenBudget_nonneg ε ha hδ hR z us v) (Real.sqrt_nonneg _) (by positivity)
    hred.1 hred.2 hcomm.1 hcomm.2 (norm_dampedPositionOperator_le Ω hτ)
    ((physicalSupportAnchorSymbol ε t).norm_operator_le volume) hS.1 hS.2.1
  simpa only [retainedGAnchoredDampedOperator, retainedGMarkedAnchoredDampedOperator,
    retainedGMarkedOpenDampedConstant, retainedGMarkedCommutatorConstant, final, mul_assoc] using h

def retainedGMarkedSingleDampedFreeConstant (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T R : ℝ) (z : RetainedGPowers) (us : List PositiveRetainedGPowers)
    (v w : RetainedGPowers) : ℝ :=
  Real.sqrt (retainedGDampedSquareConstant ε a ha δ T v w) *
    (retainedGPrefixHilbertSchmidtBudget ε a ha δ T R z us +
      retainedGMarkedCommutatorConstant ε a ha δ T (us.foldl RetainedGPowers.advance z)) +
    retainedGMarkedDampedTraceConstant ε a ha δ T
      ((us.foldl RetainedGPowers.advance z).combine v) w

theorem retainedGMarkedSingleDampedPositionTails_bound (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l R : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2) (hR : 0 ≤ R)
    (hp : 2 * (|t + 1 + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G : ℝ) {H : ℝ} (hH : 0 ≤ H) (z : RetainedGPowers)
    (us vs : List PositiveRetainedGPowers) (v w : PositiveRetainedGPowers)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    let P := positionProjection Ω
    let letter := retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G
    let M := (retainedGMarkedSymbol ε ha (hδ.trans_le hδt) hl r hr R G H z).operator volume
    let S := retainedGDampedOperator Ω ε ha (hδ.trans_le hδt) hl r hr R G v.powers w.powers τ hτ
    let gain := fixedProductMarkGain ε .highG H
    let s := (gain * retainedGMarkedOpenDampedConstant ε a ha δ T R z us v τ +
      Real.sqrt gain * Real.sqrt (retainedGMarkedAnchoredSquareConstant ε a ha δ T
        ((us.foldl RetainedGPowers.advance z).advance v))) *
          fixedProductLowXBound δ R w.powers.retained.powers
    IsTraceClass ((M * projectionWord P (us.map letter)) * S * projectionWord P (vs.map letter)) ∧
      ‖operatorTrace ((M * projectionWord P (us.map letter)) * S * projectionWord P (vs.map letter))‖ ≤
        (2 * s * retainedGCommutatorBudget ε a ha δ T R vs +
          gain * retainedGMarkedSingleDampedFreeConstant ε a ha δ T R
            (vs.foldl RetainedGPowers.advance z) us v.powers w.powers) *
              relativeHeatMass Ω hfinite := by
  have ht : 0 < t := hδ.trans_le hδt
  have hp0 : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht.le]
    have hp' := hp
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 1 + 800 * (ε : ℝ) ^ 2)] at hp'
    linarith only [hp', sq_nonneg (ε : ℝ)]
  have hp1 : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    have hp' := hp
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 1 + 800 * (ε : ℝ) ^ 2)] at hp'
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)]
    linarith only [hp']
  let P := positionProjection Ω
  let letter := retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G
  let M (s : RetainedGPowers) := (retainedGMarkedSymbol ε ha ht hl r hr R G H s).operator volume
  let S := retainedGDampedOperator Ω ε ha ht hl r hr R G v.powers w.powers τ hτ
  let A := (M z * projectionWord P (us.map letter)) * S
  let A₀ := (M z * projectionWord P (us.map letter)) *
    retainedGAnchoredDampedOperator Ω ε ha hδ hδt hl hR r hr G v τ hτ
  let W := (retainedGPowerSymbol ε ha hδ hδt hl hR r hr G w.powers w.positiveCutoff).operator volume
  have hW : W = (retainedGSupportedSymbol ε ha ht hl r hr R G w.powers).operator volume := by
    apply BoundedSymbol.operator_eq_of_symbol_eq
    intro ξ
    rfl
  have hW' :
      (retainedGPowerSymbol ε ha hδ hδt hl hR r hr G w.powers w.positiveCutoff).operator volume =
        (retainedGSupportedSymbol ε ha ht hl r hr R G w.powers).operator volume := hW
  have hV : (retainedGPowerSymbol ε ha hδ hδt hl hR r hr G v.powers v.positiveCutoff).operator volume =
      (retainedGSupportedSymbol ε ha ht hl r hr R G v.powers).operator volume := by
    apply BoundedSymbol.operator_eq_of_symbol_eq
    intro ξ
    rfl
  have heA : A₀ * W = A := by
    dsimp only [A₀, A, retainedGAnchoredDampedOperator]
    rw [mul_assoc _ _ W, mul_assoc _ _ W, physicalSupportAnchorSymbol_mul_retained ε ha hδ hδt hl hR r hr G w,
      hW', hV]
    simp only [S, retainedGDampedOperator, supportedDampedOperator,
      retainedGSupportedSymbol, ← ContinuousLinearMap.mul_def, mul_assoc]
  have hA₀ := retainedGMarkedOpenDamped_hilbertSchmidt_bound Ω hfinite hpos hd ε
    ha hδ hδt htT hl hl2 hR hp r hr G hH z us v τ hτ
  have htA₀ := (retainedGMarkedAnchoredWord_bound Ω hfinite hpos hd ε
    ha hδ hδt htT hl hl2 hR hp r hr G hH z us v τ hτ).1
  have htA : IsTraceClass A := heA ▸ htA₀.comp_right W
  have hA : IsHilbertSchmidt A := heA ▸ hA₀.1.comp_right W
  let gain := fixedProductMarkGain ε .highG H
  let s := (gain * retainedGMarkedOpenDampedConstant ε a ha δ T R z us v τ +
    Real.sqrt gain * Real.sqrt (retainedGMarkedAnchoredSquareConstant ε a ha δ T
      ((us.foldl RetainedGPowers.advance z).advance v))) *
      fixedProductLowXBound δ R w.powers.retained.powers
  have hs : 0 ≤ s := by
    have ho := retainedGMarkedOpenBudget_nonneg ε (T := T) ha hδ hR z us v
    have hw := fixedProductLowXBound_nonneg hδ hR w.powers.retained.powers
    have hg := (fixedProductMarkGain_pos ε .highG H).le
    dsimp only [s, gain, retainedGMarkedOpenDampedConstant, retainedGMarkedCommutatorConstant]
    positivity
  have hnA : hilbertSchmidtNorm A ≤ s * Real.sqrt (relativeHeatMass Ω hfinite) := by
    have hnW : ‖W‖ ≤ fixedProductLowXBound δ R w.powers.retained.powers :=
      (retainedGPowerSymbol ε ha hδ hδt hl hR r hr G w.powers w.positiveCutoff).norm_operator_le volume
    rw [← heA]
    apply (hilbertSchmidtNorm_comp_right_le hA₀.1 W).trans
    apply (mul_le_mul hnW hA₀.2 (hilbertSchmidtNorm_nonneg _)
      (fixedProductLowXBound_nonneg hδ hR _)).trans_eq
    dsimp only [s, gain]
    ring
  let z' := vs.foldl RetainedGPowers.advance z
  have hmerge (s : RetainedGPowers) (u : PositiveRetainedGPowers) (_hu : u ∈ vs) :
      M (s.advance u) = M s * (letter u).operator :=
    retainedGMarkedSymbol_operator_mul ε ha hδ hδt hl hR r hr G H s u.powers u.positiveCutoff
  have hefree : M z * projectionFreeProduct (vs.map letter) = M z' :=
    projectionPrefix_freeProduct M RetainedGPowers.advance letter vs hmerge z
  have hcomm : projectionFreeProduct (vs.map letter) * M z =
      M z * projectionFreeProduct (vs.map letter) := by
    rw [retainedGProjectionWord_freeProduct ε ha hδ hδt hl hR r hr T G vs]
    exact boundedSymbol_operator_mul_comm volume _ _
  have he : operatorTrace (A * (P * projectionFreeProduct (vs.map letter))) =
      operatorTrace ((P * M z' * projectionWord P (us.map letter)) * S) := by
    have hc := (operatorTrace_cyclic htA (P * projectionFreeProduct (vs.map letter))).symm
    change operatorTrace (A * (P * projectionFreeProduct (vs.map letter))) =
      operatorTrace ((P * projectionFreeProduct (vs.map letter)) * A) at hc
    have hleft : projectionFreeProduct (vs.map letter) * M z = M z' := hcomm.trans hefree
    simp only [A, mul_assoc] at hc
    rw [← mul_assoc (projectionFreeProduct (vs.map letter)) (M z), hleft] at hc
    simpa only [A, mul_assoc] using hc
  have hmain := retainedGMarkedDampedWord_bound Ω hfinite hpos hd ε ha hδ hδt htT hl hl2 hR
    hp1 r hr G hH z' us v.powers w.powers τ hτ
  have hnmain : ‖operatorTrace (A * (P * projectionFreeProduct (vs.map letter)))‖ ≤
      gain * retainedGMarkedSingleDampedFreeConstant ε a ha δ T R z' us v.powers w.powers *
        relativeHeatMass Ω hfinite := by
    rw [he]
    exact hmain.2
  have hc : ∀ u ∈ vs.map letter, ProjectionLetterControlled P (relativeHeatMass Ω hfinite) u := by
    intro u hu
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hu
    exact retainedGProjectionLetter_controlled Ω hfinite hpos hd ε ha hδ hδt htT
      hl hl2 hR hp0 r hr G b
  have h := onePositionFactor_projectionWord_trace_le P (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (relativeHeatMass_nonneg Ω hfinite hpos hd) hs
    (vs.map letter) hc hA hnA (htA.comp_right _) hnmain
  rw [retainedGProjectionWord_commutatorBudget ε ha hδ hδt hl hR r hr T G vs] at h
  exact h

theorem exists_retainedGMarkedSingleDampedPositionTails_accuracy (ε : ℝ≥0)
    {a δ T R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hR : 0 ≤ R)
    (z : RetainedGPowers) (us vs : List PositiveRetainedGPowers)
    (v w : PositiveRetainedGPowers) (τ : ℝ≥0) (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ G₀ : ℝ, 0 ≤ G₀ ∧ ∃ d₀ : ℕ, ∀ G : ℝ, G₀ ≤ G →
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
          ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
            ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
              let P := positionProjection Ω
              let letter := retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G
              let M := (retainedGMarkedSymbol ε ha (hδ.trans_le hδt) hl r hr
                R G (2 * G) z).operator volume
              let S := retainedGDampedOperator Ω ε ha (hδ.trans_le hδt) hl r hr
                R G v.powers w.powers τ hτ
              IsTraceClass ((M * projectionWord P (us.map letter)) * S *
                projectionWord P (vs.map letter)) ∧
                ‖operatorTrace ((M * projectionWord P (us.map letter)) * S *
                  projectionWord P (vs.map letter))‖ ≤ η * relativeHeatMass Ω hfinite := by
  let final := (us.foldl RetainedGPowers.advance z).advance v
  let b := fixedProductLowXBound δ R w.powers.retained.powers
  let c := retainedGCommutatorBudget ε a ha δ T R vs
  let C := 2 * retainedGMarkedOpenDampedConstant ε a ha δ T R z us v τ * b * c +
    retainedGMarkedSingleDampedFreeConstant ε a ha δ T R
      (vs.foldl RetainedGPowers.advance z) us v.powers w.powers
  let K := 2 * Real.sqrt (retainedGMarkedAnchoredSquareConstant ε a ha δ T final) * b * c
  obtain ⟨H₀, hH₀, hacc⟩ := exists_highGTwoTerm_accuracy ε C K hη
  obtain ⟨D, hD⟩ := exists_retainedGAnchored_dimension ε δ T hδ
  refine ⟨H₀, hH₀, D, ?_⟩
  intro G hG d hd Ω hfinite hpos t hδt htT l hl hl2 r hr
  have hGn : 0 ≤ G := hH₀.trans hG
  have h2G : H₀ ≤ 2 * G := by linarith only [hG, hGn]
  have hw := retainedGMarkedSingleDampedPositionTails_bound Ω hfinite hpos (hD d hd).1 ε
    ha hδ hδt htT hl hl2 hR ((hD d hd).2 t hδt htT) r hr G
    (by positivity : 0 ≤ 2 * G) z us vs v w τ hτ
  refine ⟨hw.1, hw.2.trans ?_⟩
  have he : 2 *
      ((fixedProductMarkGain ε .highG (2 * G) *
        retainedGMarkedOpenDampedConstant ε a ha δ T R z us v τ +
          Real.sqrt (fixedProductMarkGain ε .highG (2 * G)) *
            Real.sqrt (retainedGMarkedAnchoredSquareConstant ε a ha δ T final)) * b) * c +
      fixedProductMarkGain ε .highG (2 * G) *
        retainedGMarkedSingleDampedFreeConstant ε a ha δ T R
          (vs.foldl RetainedGPowers.advance z) us v.powers w.powers =
      fixedProductMarkGain ε .highG (2 * G) * C +
        Real.sqrt (fixedProductMarkGain ε .highG (2 * G)) * K := by
    dsimp only [C, K]
    ring
  change (2 * ((_ * _ + _ * _) * b) * c + _ * _) * _ ≤ _
  rw [he]
  exact mul_le_mul_of_nonneg_right (hacc (2 * G) h2G)
    (relativeHeatMass_nonneg Ω hfinite hpos (hD d hd).1)

end HighDimensionalNeumannPolya
