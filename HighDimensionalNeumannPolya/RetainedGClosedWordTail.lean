module

public import HighDimensionalNeumannPolya.RetainedGClosedWordTraces

/-!
Every literal finite kernel word with one high angular mark has a
uniformly small genuine relative trace. Damping and the radial cutoff
are fixed before choosing the angular cutoff and dimension.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem retainedGKernelWord_cases (xs : List RetainedGKernelLetter) :
    (∃ us : List PositiveRetainedGPowers, xs = us.map (fun u => (u, .position))) ∨
      ∃ us : List PositiveRetainedGPowers, ∃ v : PositiveRetainedGPowers,
        ∃ after : List RetainedGKernelLetter,
          xs = us.map (fun u => (u, .position)) ++ (v, .damped) :: after := by
  induction xs with
  | nil => exact Or.inl ⟨[], rfl⟩
  | cons x xs ih =>
    rcases x with ⟨v, k⟩
    cases k with
    | damped => exact Or.inr ⟨[], v, xs, rfl⟩
    | position =>
      rcases ih with ⟨us, rfl⟩ | ⟨us, w, after, rfl⟩
      · exact Or.inl ⟨v :: us, rfl⟩
      · exact Or.inr ⟨v :: us, w, after, rfl⟩

def retainedGKernelFreeScalar (xs : List RetainedGKernelLetter) : ℂ :=
  (xs.map (fun x => x.2.freeScalar)).prod

theorem retainedGKernelFreeScalar_position (us : List PositiveRetainedGPowers) :
    retainedGKernelFreeScalar (us.map (fun u => (u, .position))) = 1 := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simpa only [retainedGKernelFreeScalar, List.map_cons, List.prod_cons,
      RadialKernelKind.freeScalar, one_mul] using ih

theorem retainedGKernelFreeScalar_damped (before after : List RetainedGKernelLetter)
    (v : PositiveRetainedGPowers) :
    retainedGKernelFreeScalar (before ++ (v, .damped) :: after) = 0 := by
  simp only [retainedGKernelFreeScalar, List.map_append, List.prod_append, List.map_cons,
    List.prod_cons, RadialKernelKind.freeScalar, zero_mul, mul_zero]

variable {d : ℕ}

def retainedGMarkedClosedRelativeTrace (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G H : ℝ) (z : RetainedGPowers) (K : RadialKernelKind)
    (τ : ℝ≥0) (hτ : 0 < τ) (xs : List RetainedGKernelLetter) : ℂ :=
  operatorTrace (retainedGMarkedClosedWordOperator Ω ε ha hδ hδt hl hR r hr G H z K τ hτ xs) -
    ((domainVolume (Ω : Set (Point d)) : ℂ) * (K.freeScalar * retainedGKernelFreeScalar xs)) *
      ∫ ξ, (retainedGMarkedSymbol ε ha (hδ.trans_le hδt) hl r hr R G H z).symbol ξ *
        scalarSourceFreeValue xs
          (fun x => retainedGPowerSymbol ε ha hδ hδt hl hR r hr G x.1.powers x.1.positiveCutoff) ξ

theorem retainedGMarkedClosedRelativeTrace_damped (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G H : ℝ) (z : RetainedGPowers) (K : RadialKernelKind)
    (τ : ℝ≥0) (hτ : 0 < τ) (xs : List RetainedGKernelLetter)
    (hk : K = .damped ∨ retainedGKernelFreeScalar xs = 0) :
    retainedGMarkedClosedRelativeTrace Ω ε ha hδ hδt hl hR r hr G H z K τ hτ xs =
      operatorTrace (retainedGMarkedClosedWordOperator Ω ε ha hδ hδt hl hR r hr G H z K τ hτ xs) := by
  have hz : K.freeScalar * retainedGKernelFreeScalar xs = 0 := by
    rcases hk with rfl | hk
    · exact zero_mul _
    · rw [hk, mul_zero]
  simp only [retainedGMarkedClosedRelativeTrace, hz, mul_zero, zero_mul, sub_zero]

theorem exists_retainedGMarkedClosedWord_tail_accuracy (ε : ℝ≥0)
    {a δ T R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hR : 0 ≤ R)
    (z : RetainedGPowers) (K : RadialKernelKind) (τ : ℝ≥0) (hτ : 0 < τ)
    (xs : List RetainedGKernelLetter) (hne : xs ≠ []) {η : ℝ} (hη : 0 < η) :
    ∃ G₀ : ℝ, 0 ≤ G₀ ∧ ∃ d₀ : ℕ, ∀ G : ℝ, G₀ ≤ G →
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
          ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
            ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
              IsTraceClass (retainedGMarkedClosedWordOperator Ω ε ha hδ hδt hl hR r hr
                G (2 * G) z K τ hτ xs) ∧
                ‖retainedGMarkedClosedRelativeTrace Ω ε ha hδ hδt hl hR r hr
                  G (2 * G) z K τ hτ xs‖ ≤ η * relativeHeatMass Ω hfinite := by
  rcases retainedGKernelWord_cases xs with ⟨us, rfl⟩ | ⟨us, v, after, rfl⟩
  · have huns : us ≠ [] := by intro h; subst us; exact hne rfl
    cases K with
    | position =>
      obtain ⟨G₀, hG₀, D, hD⟩ := exists_retainedGMarkedProjection_tail_accuracy ε ha hδ hR z us hη
      refine ⟨G₀, hG₀, D, ?_⟩
      intro G hG d hd Ω hfinite hpos t hδt htT l hl hl2 r hr
      refine ⟨(retainedGMarkedClosedWord_trace_eq Ω hfinite ε ha hδ hδt hl hR r hr
        G (2 * G) z .position τ hτ _ hne).1, ?_⟩
      have hw := (hD G hG d hd Ω hfinite hpos t hδt htT l hl hl2 r hr).2
      unfold retainedGMarkedClosedRelativeTrace
      rw [retainedGMarkedClosedWord_position_trace_eq Ω hfinite ε ha hδ hδt hl hR r hr
        T G (2 * G) z τ hτ us huns, retainedGKernelFreeScalar_position]
      simpa only [scalarSourceFreeValue, List.map_map, Function.comp_def,
        RadialKernelKind.freeScalar, one_mul, mul_one] using hw
    | damped =>
      cases us with
      | nil => exact (huns rfl).elim
      | cons v us =>
        obtain ⟨G₀, hG₀, D, hD⟩ := exists_retainedGMarkedSingleDampedWord_tail_accuracy ε
          ha hδ hR z v.powers us τ hτ hη
        refine ⟨G₀, hG₀, D, ?_⟩
        intro G hG d hd Ω hfinite hpos t hδt htT l hl hl2 r hr
        refine ⟨(retainedGMarkedClosedWord_trace_eq Ω hfinite ε ha hδ hδt hl hR r hr
          G (2 * G) z .damped τ hτ _ hne).1, ?_⟩
        rw [retainedGMarkedClosedRelativeTrace_damped Ω ε ha hδ hδt hl hR r hr
          G (2 * G) z .damped τ hτ _ (Or.inl rfl)]
        rw [List.map_cons, retainedGMarkedClosedWord_singleMarkedDamped_trace_eq Ω hfinite ε
          ha hδ hδt hl hR r hr T G (2 * G) z v us τ hτ]
        exact (hD G hG d hd Ω hfinite hpos t hδt htT l hl hl2 r hr).2
  · have hfree := retainedGKernelFreeScalar_damped
      (us.map (fun u => (u, RadialKernelKind.position))) after v
    cases K with
    | damped =>
      obtain ⟨G₀, hG₀, D, hD⟩ := exists_retainedGMarkedDamped_manyWords_tail_accuracy ε
        ha hδ hR z τ hτ (us.map (fun u => (u, .position))) after v hη
      refine ⟨G₀, hG₀, D, ?_⟩
      intro G hG d hd Ω hfinite hpos t hδt htT l hl hl2 r hr
      rw [retainedGMarkedClosedRelativeTrace_damped Ω ε ha hδ hδt hl hR r hr
        G (2 * G) z .damped τ hτ _ (Or.inl rfl)]
      exact hD G hG d hd Ω hfinite hpos t hδt htT l hl hl2 r hr
    | position =>
      rcases retainedGKernelWord_cases after with ⟨vs, rfl⟩ | ⟨vs, w, rest, rfl⟩
      · cases vs with
        | nil =>
          obtain ⟨G₀, hG₀, D, hD⟩ := exists_retainedGMarkedAnchoredWord_tail_accuracy ε
            ha hδ hR z us v τ hτ hη
          refine ⟨G₀, hG₀, D, ?_⟩
          intro G hG d hd Ω hfinite hpos t hδt htT l hl hl2 r hr
          refine ⟨(retainedGMarkedClosedWord_trace_eq Ω hfinite ε ha hδ hδt hl hR r hr
            G (2 * G) z .position τ hτ _ hne).1, ?_⟩
          rw [retainedGMarkedClosedRelativeTrace_damped Ω ε ha hδ hδt hl hR r hr
            G (2 * G) z .position τ hτ _ (Or.inr hfree),
            retainedGMarkedClosedWord_position_damped_split Ω ε ha hδ hδt hl hR r hr
              T G (2 * G) z us v τ hτ]
          simpa only [retainedGCompactWordOperator, anchoredScalarSourceWordOperator,
            List.map_nil, List.prod_nil, mul_one] using
              (hD G hG d hd Ω hfinite hpos t hδt htT l hl hl2 r hr).2
        | cons w vs =>
          obtain ⟨G₀, hG₀, D, hD⟩ := exists_retainedGMarkedSingleDampedPositionTails_accuracy ε
            ha hδ hR z us vs v w τ hτ hη
          refine ⟨G₀, hG₀, D, ?_⟩
          intro G hG d hd Ω hfinite hpos t hδt htT l hl hl2 r hr
          refine ⟨(retainedGMarkedClosedWord_trace_eq Ω hfinite ε ha hδ hδt hl hR r hr
            G (2 * G) z .position τ hτ _ hne).1, ?_⟩
          rw [retainedGMarkedClosedRelativeTrace_damped Ω ε ha hδ hδt hl hR r hr
            G (2 * G) z .position τ hτ _ (Or.inr hfree),
            List.map_cons, retainedGMarkedClosedWord_singleDampedPositionTails_trace_eq Ω hfinite ε
              ha hδ hδt hl hR r hr T G (2 * G) z us vs v w τ hτ]
          exact (hD G hG d hd Ω hfinite hpos t hδt htT l hl hl2 r hr).2
      · obtain ⟨G₀, hG₀, D, hD⟩ := exists_retainedGMarkedPosition_manyDamped_tail_accuracy ε
          ha hδ hR z us v τ hτ (vs.map (fun u => (u, .position))) rest w hη
        refine ⟨G₀, hG₀, D, ?_⟩
        intro G hG d hd Ω hfinite hpos t hδt htT l hl hl2 r hr
        refine ⟨(retainedGMarkedClosedWord_trace_eq Ω hfinite ε ha hδ hδt hl hR r hr
          G (2 * G) z .position τ hτ _ hne).1, ?_⟩
        rw [retainedGMarkedClosedRelativeTrace_damped Ω ε ha hδ hδt hl hR r hr
          G (2 * G) z .position τ hτ _ (Or.inr hfree),
          retainedGMarkedClosedWord_position_damped_split Ω ε ha hδ hδt hl hR r hr
            T G (2 * G) z us v τ hτ]
        exact (hD G hG d hd Ω hfinite hpos t hδt htT l hl hl2 r hr).2

end HighDimensionalNeumannPolya
