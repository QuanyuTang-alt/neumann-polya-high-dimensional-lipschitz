module

public import HighDimensionalNeumannPolya.SourceFrameAngularFreezing
public import HighDimensionalNeumannPolya.SourceRadialMarkedCommonCutoff
public import HighDimensionalNeumannPolya.SourceRadialAngularAverage

/-!
The finite angular freezing estimate for literal source relative traces.
The free integral is preserved exactly: every angular factor is evaluated
at the same momentum there. No free-trace error is introduced.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def SourceFrameCompactLetter.radialLetter (a : SourceFrameCompactLetter) : SourceRadialLetter :=
  ⟨a.weight.radial, a.kind⟩

def sourceFrameRadialLetters (as : List SourceFrameCompactLetter) : List SourceRadialLetter :=
  as.map SourceFrameCompactLetter.radialLetter

def sourceFrameAngularProduct (as : List SourceFrameCompactLetter) :
    BoundedContinuousFunction (ℝ × ℝ) ℝ :=
  (as.map (fun a => a.weight.angular)).prod

variable {d : ℕ}

def scalarFrameWord (ε : ℝ≥0) (r : Point d) (v : ℝ)
    (as : List SourceFrameCompactLetter) (U : OrthogonalFrame d) (ξ : Point d) : ℂ :=
  (as.map (fun a => (a.weight.symbol ε r v U).symbol ξ)).prod

def sourceFrameRelativeTrace (Ω : Opens (Point d)) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (as : List SourceFrameCompactLetter) (U : OrthogonalFrame d) : ℂ :=
  operatorTrace (sourceFrameCompactWordOperator Ω v τ hτ ε r as U) -
    sourceRadialFreeCoefficient Ω (sourceFrameRadialLetters as) *
      ∫ ξ : Point d, scalarFrameWord ε r v as U ξ

theorem sourceFrameRadialLetters_profiles (as : List SourceFrameCompactLetter) :
    sourceRadialProfiles (sourceFrameRadialLetters as) = sourceFrameCompactProfiles as := by
  simp only [sourceRadialProfiles, sourceFrameRadialLetters, sourceFrameCompactProfiles,
    List.map_map, Function.comp_def, SourceFrameCompactLetter.radialLetter]

theorem sourceFrameFrozenFirst_kind (as : List SourceFrameCompactLetter)
    (a : SourceFrameCompactLetter) : (sourceFrameFrozenFirst as a).kind = a.kind := by
  induction as generalizing a with
  | nil => rfl
  | cons b bs ih => exact ih (a.absorbAngular b)

theorem sourceFrameFrozenFirst_angular (as : List SourceFrameCompactLetter)
    (a : SourceFrameCompactLetter) :
    (sourceFrameFrozenFirst as a).weight.angular =
      a.weight.angular * sourceFrameAngularProduct as := by
  induction as generalizing a with
  | nil =>
    simp only [sourceFrameFrozenFirst, sourceFrameAngularProduct, List.map_nil,
      List.prod_nil, mul_one]
  | cons b bs ih =>
    rw [sourceFrameFrozenFirst, ih]
    change (a.weight.angular * b.weight.angular) * sourceFrameAngularProduct bs = _
    simp only [sourceFrameAngularProduct, List.map_cons, List.prod_cons, mul_assoc]

theorem scalarFrameWord_eq_angular_product (ε : ℝ≥0) (r : Point d) (v : ℝ)
    (as : List SourceFrameCompactLetter) (U : OrthogonalFrame d) (ξ : Point d) :
    scalarFrameWord ε r v as U ξ =
      (frameAngularSymbol ε r (sourceFrameAngularProduct as) U).symbol ξ *
        scalarRadialWord v (sourceFrameRadialLetters as) ξ := by
  induction as with
  | nil =>
    simp only [scalarFrameWord, sourceFrameAngularProduct, sourceFrameRadialLetters,
      scalarRadialWord, List.map_nil, List.prod_nil, mul_one]
    rfl
  | cons a as ih =>
    change (a.weight.symbol ε r v U).symbol ξ * scalarFrameWord ε r v as U ξ = _
    rw [ih]
    change ((a.weight.radial.symbol v).symbol ξ *
      (frameAngularSymbol ε r a.weight.angular U).symbol ξ) *
        ((frameAngularSymbol ε r (sourceFrameAngularProduct as) U).symbol ξ *
          scalarRadialWord v (sourceFrameRadialLetters as) ξ) =
      (frameAngularSymbol ε r (a.weight.angular * sourceFrameAngularProduct as) U).symbol ξ *
        ((a.weight.radial.symbol v).symbol ξ * scalarRadialWord v (sourceFrameRadialLetters as) ξ)
    change _ = ((a.weight.angular _ * (sourceFrameAngularProduct as) _ : ℝ) : ℂ) * _
    rw [Complex.ofReal_mul]
    change ((a.weight.radial.symbol v).symbol ξ * (a.weight.angular _ : ℂ)) *
      ((sourceFrameAngularProduct as _ : ℂ) * scalarRadialWord v (sourceFrameRadialLetters as) ξ) = _
    ring

theorem sourceFrameCompactWord_isTraceClass_of_length (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (v : ℝ) {τ : ℝ≥0}
    (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (as : List SourceFrameCompactLetter) (hn : 2 ≤ as.length) (U : OrthogonalFrame d) :
    IsTraceClass (sourceFrameCompactWordOperator Ω v τ hτ ε r as U) := by
  cases as with
  | nil => simp only [List.length_nil] at hn; omega
  | cons a as =>
    cases as with
    | nil => simp only [List.length_cons, List.length_nil] at hn; omega
    | cons b bs =>
      exact sourceFrameCompactWord_isTraceClass Ω hfinite a b bs
        (le_max_left (v + a.weight.radial.radius) (v + b.weight.radial.radius))
        (le_max_right (v + a.weight.radial.radius) (v + b.weight.radial.radius)) hτ ε r U

theorem sourceFrameCommonEdges_trace_eq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (v : ℝ) {τ : ℝ≥0}
    (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d) (us : List CompactRadialProfile)
    (as : List SourceFrameCompactLetter) (hn : 2 ≤ as.length)
    (hs : ∀ a ∈ as, a.weight.radial ∈ us) (U : OrthogonalFrame d) :
    operatorTrace (frameCompactWordOperator Ω v τ hτ ε r
      (sourceFrameCommonEdges (radialEndpointCutoff us) as) U) =
        operatorTrace (sourceFrameCompactWordOperator Ω v τ hτ ε r as U) := by
  have hne : as ≠ [] := by intro he; subst as; simp only [List.length_nil] at hn; omega
  let C := ((radialEndpointCutoff us).symbol (d := d) v).operator volume
  have hcut (a : SourceFrameCompactLetter) (ha : a ∈ as) :
      C * (a.weight.symbol ε r v U).operator volume =
        (a.weight.symbol ε r v U).operator volume := by
    unfold SmoothAngularRadialWeight.symbol
    rw [boundedSymbolMul_operator, ← mul_assoc]
    change (((radialEndpointCutoff us).symbol v).operator volume *
      (a.weight.radial.symbol v).operator volume) *
        (frameAngularSymbol ε r a.weight.angular U).operator volume = _
    rw [radialEndpointCutoff_operator_mul us a.weight.radial (hs a ha) v]
  have hop : frameCompactWordOperator Ω v τ hτ ε r
      (sourceFrameCommonEdges (radialEndpointCutoff us) as) U =
        sourceFrameCompactWordOperator Ω v τ hτ ε r as U * C := by
    unfold sourceFrameCommonEdges frameCompactWordOperator sourceFrameCompactWordOperator
      SourceFrameCompactLetter.operator
    simp only [List.map_map, Function.comp_def, SourceFrameCompactLetter.supported,
      FrameCompactEdge.operator, SmoothAngularRadialWeight.ofRadial_operator]
    exact compact_word_eq_endpoint
      (fun a : SourceFrameCompactLetter => (a.weight.symbol ε r v U).operator volume)
      (fun a : SourceFrameCompactLetter => a.kind.operator Ω τ hτ) C as hne hcut
  have hleft : C * sourceFrameCompactWordOperator Ω v τ hτ ε r as U =
      sourceFrameCompactWordOperator Ω v τ hτ ε r as U := by
    cases as with
    | nil => exact (hne rfl).elim
    | cons a as =>
      simp only [sourceFrameCompactWordOperator, List.map_cons, List.prod_cons,
        SourceFrameCompactLetter.operator, ← mul_assoc]
      rw [hcut a List.mem_cons_self]
  have hc := operatorTrace_cyclic
    (sourceFrameCompactWord_isTraceClass_of_length Ω hfinite v hτ ε r as hn U) C
  change operatorTrace (C * sourceFrameCompactWordOperator Ω v τ hτ ε r as U) =
    operatorTrace (sourceFrameCompactWordOperator Ω v τ hτ ε r as U * C) at hc
  rw [hleft] at hc
  rw [hop]
  exact hc.symm

theorem sourceFrameErasedCommonWord_operator (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d) (us : List CompactRadialProfile)
    (as : List SourceFrameCompactLetter) (U : OrthogonalFrame d) :
    frameCompactWordOperator Ω v τ hτ ε r
      (sourceFrameCommonEdges (radialEndpointCutoff us)
        (as.map SourceFrameCompactLetter.eraseAngular)) U =
      supportedRadialWordOperator Ω v τ hτ (sourceRadialCommonEdges us
        (sourceFrameRadialLetters as)) := by
  unfold frameCompactWordOperator sourceFrameCommonEdges supportedRadialWordOperator
    sourceRadialCommonEdges sourceFrameRadialLetters
  simp only [List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro a _
  change ((SmoothAngularRadialWeight.ofRadial a.weight.radial).symbol ε r v U).operator volume *
      a.kind.operator Ω τ hτ *
        ((SmoothAngularRadialWeight.ofRadial (radialEndpointCutoff us)).symbol ε r v U).operator volume =
    (a.weight.radial.symbol v).operator volume * a.kind.operator Ω τ hτ *
      ((radialEndpointCutoff us).symbol v).operator volume
  rw [SmoothAngularRadialWeight.ofRadial_operator, SmoothAngularRadialWeight.ofRadial_operator]

theorem sourceFrameFrozenCommonWord_operator (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d) (us : List CompactRadialProfile)
    (a : SourceFrameCompactLetter) (as : List SourceFrameCompactLetter) (U : OrthogonalFrame d) :
    frameCompactWordOperator Ω v τ hτ ε r
      (sourceFrameCommonEdges (radialEndpointCutoff us) (sourceFrameFrozenWord a [] as)) U =
      (frameAngularSymbol ε r (sourceFrameAngularProduct (a :: as)) U).operator volume *
        supportedRadialWordOperator Ω v τ hτ (sourceRadialCommonEdges us
          (sourceFrameRadialLetters (a :: as))) := by
  change ((sourceFrameFrozenFirst as a).supported (radialEndpointCutoff us)).operator
    Ω v τ hτ ε r U * frameCompactWordOperator Ω v τ hτ ε r
      (sourceFrameCommonEdges (radialEndpointCutoff us)
        (as.map SourceFrameCompactLetter.eraseAngular)) U = _
  rw [(sourceFrameFrozenFirst as a).supported_angular_factor,
    sourceFrameErasedCommonWord_operator]
  have he : ((sourceFrameFrozenFirst as a).eraseAngular.supported (radialEndpointCutoff us)).operator
      Ω v τ hτ ε r U = (a.radialLetter.supported (radialEndpointCutoff us)).operator Ω v τ hτ := by
    change ((SmoothAngularRadialWeight.ofRadial (sourceFrameFrozenFirst as a).weight.radial).symbol
      ε r v U).operator volume * (sourceFrameFrozenFirst as a).kind.operator Ω τ hτ *
        ((SmoothAngularRadialWeight.ofRadial (radialEndpointCutoff us)).symbol ε r v U).operator volume = _
    rw [sourceFrameFrozenFirst_radial, sourceFrameFrozenFirst_kind,
      SmoothAngularRadialWeight.ofRadial_operator, SmoothAngularRadialWeight.ofRadial_operator]
    rfl
  rw [he, sourceFrameFrozenFirst_angular]
  simp only [sourceFrameAngularProduct, sourceFrameRadialLetters, sourceRadialCommonEdges,
    supportedRadialWordOperator, List.map_cons, List.prod_cons, mul_assoc]

theorem sourceFrameRelativeTrace_sub_frozen_eq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (v : ℝ) {τ : ℝ≥0}
    (hτ : 0 < τ) (ε : ℝ≥0) (r : Point d)
    (a b : SourceFrameCompactLetter) (as : List SourceFrameCompactLetter) (U : OrthogonalFrame d) :
    sourceFrameRelativeTrace Ω v τ hτ ε r (a :: b :: as) U -
      sourceRadialAngularRelativeTrace Ω v τ hτ ε r (sourceFrameAngularProduct (a :: b :: as))
        (sourceFrameRadialLetters (a :: b :: as)) U =
      operatorTrace (frameCompactWordOperator Ω v τ hτ ε r
        (sourceFrameCommonEdges (sourceFrameCompactCutoff (a :: b :: as)) (a :: b :: as)) U) -
      operatorTrace (frameCompactWordOperator Ω v τ hτ ε r
        (sourceFrameCommonEdges (sourceFrameCompactCutoff (a :: b :: as))
          (sourceFrameFrozenWord a [] (b :: as))) U) := by
  let us := sourceFrameCompactProfiles (a :: b :: as)
  have hn : 2 ≤ (a :: b :: as).length := by simp only [List.length_cons]; omega
  have hs : ∀ x ∈ a :: b :: as, x.weight.radial ∈ us := by
    intro x hx
    exact List.mem_map.mpr ⟨x, hx, rfl⟩
  have hrad : ∀ x ∈ sourceFrameRadialLetters (a :: b :: as), x.weight ∈ us := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    exact hs z hz
  change _ = operatorTrace (frameCompactWordOperator Ω v τ hτ ε r
    (sourceFrameCommonEdges (radialEndpointCutoff us) (a :: b :: as)) U) -
      operatorTrace (frameCompactWordOperator Ω v τ hτ ε r
        (sourceFrameCommonEdges (radialEndpointCutoff us)
          (sourceFrameFrozenWord a [] (b :: as))) U)
  rw [sourceFrameCommonEdges_trace_eq Ω hfinite v hτ ε r us _ hn hs U,
    sourceFrameFrozenCommonWord_operator Ω v hτ ε r us a (b :: as) U,
    sourceRadialCommonEdges_marked_trace_eq Ω hfinite v hτ _ us
      (sourceFrameRadialLetters (a :: b :: as)) (by simpa only [sourceFrameRadialLetters,
        List.length_map] using hn) hrad]
  unfold sourceFrameRelativeTrace sourceRadialAngularRelativeTrace sourceRadialMarkedRelativeTrace
  simp_rw [scalarFrameWord_eq_angular_product]
  ring

end HighDimensionalNeumannPolya
