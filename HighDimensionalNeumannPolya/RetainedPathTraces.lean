module

public import HighDimensionalNeumannPolya.RetainedNumeratorPaths

/-!
Trace class and exact cyclic closure of the actual physical and radial
numerator powers. Every term with exponent at least two has at least two
kernels, so the literal words, rather than only their sandwiches, have traces.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def physicalSupportEndpointRadius (ε : ℝ≥0) (t : ℝ) (d : ℕ) : ℝ≥0 :=
  ⟨(d : ℝ) / 2 + (2 * Real.pi *
    (frozenFrequencyRadius ε ((d : ℝ) / 2) t : ℝ)) ^ 2, by positivity⟩

def physicalSupportEndpoint (ε : ℝ≥0) (t : ℝ) (d : ℕ) : CompactRadialProfile where
  profile := radialEndpointBump (physicalSupportEndpointRadius ε t d)
  smooth := (radialEndpointBump _).contDiff
  compact := (radialEndpointBump _).hasCompactSupport

theorem physicalSupportEndpoint_eq_one (ε : ℝ≥0) (t : ℝ) (ξ : Point d)
    (hξ : ‖ξ‖ ≤ frozenFrequencyRadius ε ((d : ℝ) / 2) t) :
    ((physicalSupportEndpoint ε t d).symbol 0).symbol ξ = 1 := by
  have hnorm : ‖physicalMomentum ξ‖ ≤ 2 * Real.pi *
      (frozenFrequencyRadius ε ((d : ℝ) / 2) t : ℝ) := by
    rw [norm_physicalMomentum]
    exact mul_le_mul_of_nonneg_left hξ (by positivity)
  have hsq := pow_le_pow_left₀ (norm_nonneg (physicalMomentum ξ)) hnorm 2
  have hx : |shellX d 0 ξ| ≤ (physicalSupportEndpointRadius ε t d : ℝ) := by
    rw [abs_le]
    change -((d : ℝ) / 2 + _ ^ 2) ≤ shellX d 0 ξ ∧
      shellX d 0 ξ ≤ (d : ℝ) / 2 + _ ^ 2
    simp only [shellX, add_zero]
    constructor <;> nlinarith only [hsq, sq_nonneg ‖physicalMomentum ξ‖,
      (Nat.cast_nonneg d : (0 : ℝ) ≤ d),
      sq_nonneg (2 * Real.pi * (frozenFrequencyRadius ε ((d : ℝ) / 2) t : ℝ))]
  have he : (physicalSupportEndpoint ε t d).profile (shellX d 0 ξ) = 1 := by
    apply (radialEndpointBump _).one_of_mem_closedBall
    change dist (shellX d 0 ξ) 0 ≤ (physicalSupportEndpointRadius ε t d : ℝ) + 1
    rw [dist_zero_right, Real.norm_eq_abs]
    linarith only [hx]
  change ((physicalSupportEndpoint ε t d).profile (shellX d 0 ξ) : ℂ) = 1
  rw [he, Complex.ofReal_one]

theorem PositiveRetainedPowers.physicalSymbol_endpoint (s : PositiveRetainedPowers)
    (ε : ℝ≥0) {a t l : ℝ} (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (R : ℝ) (ξ : Point d) :
    ((physicalSupportEndpoint ε t d).symbol 0).symbol ξ *
      (s.physicalSymbol ε ha ht hl r hr R).symbol ξ =
        (s.physicalSymbol ε ha ht hl r hr R).symbol ξ := by
  by_cases hξ : ‖ξ‖ ≤ frozenFrequencyRadius ε ((d : ℝ) / 2) t
  · rw [physicalSupportEndpoint_eq_one ε t ξ hξ, one_mul]
  · have hz : (s.physicalSymbol ε ha ht hl r hr R).symbol ξ = 0 :=
      supportedPolynomialBoundedSymbol_supported
        (contDiff_physicalFixedRetainedProduct ε ha ht hl r hr R s.powers)
        (physicalFixedRetainedProduct_supported ε ha t l r R s.powers)
          ξ (lt_of_not_ge hξ)
    rw [hz, mul_zero]

theorem physicalRetainedKernelWord_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a t l : ℝ} (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (R : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (xs : List (PositiveRetainedPowers × RadialKernelKind))
    (hn : 2 ≤ xs.length) :
    IsTraceClass (kernelWord
      (fun s => (s.physicalSymbol ε ha ht hl r hr R).operator volume)
      (fun k => k.operator Ω τ hτ) xs) :=
  scalarSourceWordOperator_isTraceClass Ω hfinite 0 τ hτ
    (physicalSupportEndpoint ε t d) xs hn
    (fun s => s.1.physicalSymbol ε ha ht hl r hr R) Prod.snd
    (fun s _ ξ => s.1.physicalSymbol_endpoint ε ha ht hl r hr R ξ)

theorem radialRetainedKernelWord_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {a : ℝ} (ha : 0 < a)
    (R v : ℝ) (τ : ℝ≥0) (hτ : 0 < τ)
    (xs : List (PositiveRetainedPowers × RadialKernelKind)) (hn : 2 ≤ xs.length) :
    IsTraceClass (kernelWord
      (fun s => ((s.radialProfile ha R).symbol v).operator volume)
      (fun k => k.operator Ω τ hτ) xs) := by
  let ys : List SourceRadialLetter := xs.map (fun s => ⟨s.1.radialProfile ha R, s.2⟩)
  have hys : 2 ≤ ys.length := by rw [List.length_map]; exact hn
  have h := sourceRadialWord_isTraceClass_of_length Ω hfinite v hτ ys hys
  simpa only [ys, kernelWord, sourceRadialWordOperator, SourceRadialLetter.operator,
    List.map_map, Function.comp_def] using h

theorem physicalNumeratorChoice_trace_close (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a t l : ℝ} (ha : 0 < a) (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (R : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (ss : List NumeratorPathKind) (hn : 2 ≤ ss.length) :
    let m := fun s : PositiveRetainedPowers =>
      (s.physicalSymbol ε ha ht hl r hr R).operator volume
    let k := fun k : RadialKernelKind => k.operator Ω τ hτ
    IsTraceClass ((numeratorChoicePath ss).value m k) ∧
      IsTraceClass (kernelWord m k ((numeratorChoicePath ss).close
        PositiveRetainedPowers.combine)) ∧
      operatorTrace ((numeratorChoicePath ss).value m k) =
        operatorTrace (kernelWord m k ((numeratorChoicePath ss).close
          PositiveRetainedPowers.combine)) := by
  have hs : ss ≠ [] := by intro h; rw [h, List.length_nil] at hn; omega
  have hlen := hn.trans (numeratorChoicePath_length_ge ss hs)
  have hp : (numeratorChoicePath ss).letters ≠ [] := by
    intro h
    rw [h, List.length_nil] at hlen
    omega
  exact KernelPath.trace_close PositiveRetainedPowers.combine _ _
    (fun s v => physicalRetainedPowerSymbol_operator_mul ε ha ht hl r hr R s.powers v.powers)
    _ hp (physicalRetainedKernelWord_isTraceClass Ω hfinite ε ha ht hl r hr R τ hτ _ hlen)

theorem radialNumeratorChoice_trace_close (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {a : ℝ} (ha : 0 < a)
    (R v : ℝ) (τ : ℝ≥0) (hτ : 0 < τ)
    (ss : List NumeratorPathKind) (hn : 2 ≤ ss.length) :
    let m := fun s : PositiveRetainedPowers =>
      ((s.radialProfile ha R).symbol v).operator volume
    let k := fun k : RadialKernelKind => k.operator Ω τ hτ
    IsTraceClass ((numeratorChoicePath ss).value m k) ∧
      IsTraceClass (kernelWord m k ((numeratorChoicePath ss).close
        PositiveRetainedPowers.combine)) ∧
      operatorTrace ((numeratorChoicePath ss).value m k) =
        operatorTrace (kernelWord m k ((numeratorChoicePath ss).close
          PositiveRetainedPowers.combine)) := by
  have hs : ss ≠ [] := by intro h; rw [h, List.length_nil] at hn; omega
  have hlen := hn.trans (numeratorChoicePath_length_ge ss hs)
  have hp : (numeratorChoicePath ss).letters ≠ [] := by
    intro h
    rw [h, List.length_nil] at hlen
    omega
  exact KernelPath.trace_close PositiveRetainedPowers.combine _ _
    (fun s w => s.radialOperator_mul w ha R v) _ hp
    (radialRetainedKernelWord_isTraceClass Ω hfinite ha R v τ hτ _ hlen)

theorem fixedLowXDampedNumerator_pow_trace_paths (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (τ : ℝ≥0) (hτ : 0 < τ) (n : ℕ) (hn : 2 ≤ n) :
    let A := fixedLowXDampedNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr τ hτ
    let m := fun s : PositiveRetainedPowers =>
      (s.physicalSymbol ε ha (hδ.trans_le hδt) hl r hr R).operator volume
    let k := fun k : RadialKernelKind => k.operator Ω τ hτ
    IsTraceClass (A ^ n) ∧ operatorTrace (A ^ n) =
      ((numeratorPowerChoices n).map (fun ss => numeratorChoiceCoefficient ss *
        operatorTrace (kernelWord m k ((numeratorChoicePath ss).close
          PositiveRetainedPowers.combine)))).sum := by
  dsimp only
  rw [fixedLowXDampedNumerator_pow_paths Ω ε ha hδ hδt hl hR r hr τ hτ n (by omega)]
  have ht (ss) (hss : ss ∈ numeratorPowerChoices n) :=
    physicalNumeratorChoice_trace_close Ω hfinite ε ha (hδ.trans_le hδt) hl r hr R τ hτ ss
      (by rw [numeratorPowerChoices_length n ss hss]; exact hn)
  have hsum := operatorTrace_list_sum (numeratorPowerChoices n)
    (fun ss => numeratorChoiceCoefficient ss • (numeratorChoicePath ss).value
      (fun s => (s.physicalSymbol ε ha (hδ.trans_le hδt) hl r hr R).operator volume)
      (fun k => k.operator Ω τ hτ)) (fun ss hss => (ht ss hss).1.smul _)
  refine ⟨hsum.1, hsum.2.trans ?_⟩
  apply congrArg List.sum
  apply List.map_congr_left
  intro ss hss
  rw [operatorTrace_smul (ht ss hss).1, (ht ss hss).2.2]

theorem rawRetainedNumerator_pow_trace_paths (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {a : ℝ} (ha : 0 < a)
    (R : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) (n : ℕ) (hn : 2 ≤ n) :
    let A := rawRetainedNumerator Ω ha R τ hτ
    let m := fun s : PositiveRetainedPowers => ((s.radialProfile ha R).symbol 0).operator volume
    let k := fun k : RadialKernelKind => k.operator Ω τ hτ
    IsTraceClass (A ^ n) ∧ operatorTrace (A ^ n) =
      ((numeratorPowerChoices n).map (fun ss => numeratorChoiceCoefficient ss *
        operatorTrace (kernelWord m k ((numeratorChoicePath ss).close
          PositiveRetainedPowers.combine)))).sum := by
  dsimp only
  rw [rawRetainedNumerator_pow_paths Ω ha R τ hτ n (by omega)]
  have ht (ss) (hss : ss ∈ numeratorPowerChoices n) :=
    radialNumeratorChoice_trace_close Ω hfinite ha R 0 τ hτ ss
      (by rw [numeratorPowerChoices_length n ss hss]; exact hn)
  have hsum := operatorTrace_list_sum (numeratorPowerChoices n)
    (fun ss => numeratorChoiceCoefficient ss • (numeratorChoicePath ss).value
      (fun s => ((s.radialProfile ha R).symbol 0).operator volume)
      (fun k => k.operator Ω τ hτ)) (fun ss hss => (ht ss hss).1.smul _)
  refine ⟨hsum.1, hsum.2.trans ?_⟩
  apply congrArg List.sum
  apply List.map_congr_left
  intro ss hss
  rw [operatorTrace_smul (ht ss hss).1, (ht ss hss).2.2]

end HighDimensionalNeumannPolya
