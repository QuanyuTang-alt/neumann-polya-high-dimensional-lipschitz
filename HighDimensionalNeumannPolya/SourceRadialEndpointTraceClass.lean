module

public import HighDimensionalNeumannPolya.SourceRadialEndpointExpansion

/-!
Trace class of each individual endpoint insertion. Two compact source
weights suffice, even when a prefix separates their kernels.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal BigOperators

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem compactMomentumSourceWord_twoEndpoints_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    (a b : CompactMomentumLetter d) (before after : List (CompactMomentumLetter d)) :
    IsTraceClass (a.base Ω τ hτ * compactMomentumSourceWord Ω τ hτ before *
      b.base Ω τ hτ * compactMomentumSourceWord Ω τ hτ after) := by
  cases before with
  | nil =>
    simpa only [compactMomentumSourceWord, operatorWord, List.map_nil, List.prod_nil,
      List.map_cons, List.prod_cons, mul_one, mul_assoc] using
        compactMomentumSourceWord_isTraceClass Ω hfinite hτ a b after
  | cons c cs =>
    have hc := compactMomentumSourceWord_isTraceClass Ω hfinite hτ a c cs
    have h := (hc.comp_right (b.base Ω τ hτ)).comp_right
      (compactMomentumSourceWord Ω τ hτ after)
    simpa only [compactMomentumSourceWord, operatorWord, List.map_cons, List.prod_cons,
      ← ContinuousLinearMap.mul_def, mul_assoc] using h

theorem sourceRadialWord_twoEndpoints_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (v : ℝ) {τ : ℝ≥0} (hτ : 0 < τ)
    (a b : SourceRadialLetter) (before after : List SourceRadialLetter) :
    IsTraceClass (a.operator Ω v τ hτ * sourceRadialWordOperator Ω v τ hτ before *
      b.operator Ω v τ hτ * sourceRadialWordOperator Ω v τ hτ after) := by
  have h := compactMomentumSourceWord_twoEndpoints_isTraceClass Ω hfinite hτ
    (CompactMomentumLetter.ofRadial a v) (CompactMomentumLetter.ofRadial b v)
    (before.map (fun c => CompactMomentumLetter.ofRadial c v))
    (after.map (fun c => CompactMomentumLetter.ofRadial c v))
  simpa only [compactMomentumSourceWord_ofRadial, CompactMomentumLetter.ofRadial_base] using h

theorem sourceRadialEndpointShift_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (v : ℝ) {τ : ℝ≥0} (hτ : 0 < τ)
    (a : SourceRadialLetter) (s : FirstWordDescriptor SourceRadialLetter) :
    IsTraceClass (sourceRadialEndpointShift Ω v τ hτ a s) := by
  have h := sourceRadialWord_twoEndpoints_isTraceClass Ω hfinite v hτ a s.edge.derivative
    s.before s.after
  simpa only [sourceRadialEndpointShift, sourceRadialEndpointMiddle, sourceRadialEndpointTail,
    SourceRadialLetter.operator, SourceRadialLetter.derivative, mul_assoc] using h

theorem sourceRadialEndpointDot_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (v : ℝ) {τ : ℝ≥0} (hτ : 0 < τ)
    (a : SourceRadialLetter) (s : FirstWordDescriptor SourceRadialLetter) :
    IsTraceClass (sourceRadialEndpointDot Ω v τ hτ a s) := by
  let A := fun j : Fin d => (CompactMomentumLetter.ofRadial a v).coordinate j
  let B := fun j : Fin d => (CompactMomentumLetter.ofRadial s.edge.derivative v).coordinate j
  have h (j : Fin d) := compactMomentumSourceWord_twoEndpoints_isTraceClass Ω hfinite hτ
    (A j) (B j) (s.before.map (fun c => CompactMomentumLetter.ofRadial c v))
    (s.after.map (fun c => CompactMomentumLetter.ofRadial c v))
  have hs := (operatorTrace_fintype_sum (fun j : Fin d =>
    (A j).base Ω τ hτ * sourceRadialWordOperator Ω v τ hτ s.before *
      (B j).base Ω τ hτ * sourceRadialWordOperator Ω v τ hτ s.after)
    (fun j => by simpa only [compactMomentumSourceWord_ofRadial] using h j)).1
  simpa only [sourceRadialEndpointDot, radialEndpointDotOperator, sourceRadialEndpointMiddle,
    sourceRadialEndpointTail, radialCoordinateOperator, A, B, CompactMomentumLetter.base,
    CompactMomentumLetter.coordinate, CompactMomentumLetter.ofRadial,
    SourceRadialLetter.derivative, Finset.sum_mul, mul_assoc] using hs

def sourceRadialEndpointDisplacement (Ω : Opens (Point d)) (v t : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (a : SourceRadialLetter)
    (s : FirstWordDescriptor SourceRadialLetter) : FreeL2 d →L[ℂ] FreeL2 d :=
  radialEndpointDisplacementOperator a.weight s.edge.weight.derivative v t
    (sourceRadialEndpointMiddle Ω v τ hτ a s) * sourceRadialEndpointTail Ω v τ hτ s

theorem sourceRadialEndpointDisplacement_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {v t : ℝ} {τ : ℝ≥0} (hτ : 0 < τ)
    (a : SourceRadialLetter) (s : FirstWordDescriptor SourceRadialLetter)
    (ha : v + a.weight.radius ≤ t)
    (hs : v + s.edge.weight.derivative.radius ≤ t) :
    IsTraceClass (sourceRadialEndpointDisplacement Ω v t τ hτ a s) := by
  let A : SourceRadialLetter := ⟨a.weight.timesArgument, a.kind⟩
  let B : SourceRadialLetter := ⟨s.edge.weight.derivative.timesArgument, s.edge.kind⟩
  let L := A.operator Ω v τ hτ * sourceRadialWordOperator Ω v τ hτ s.before *
    s.edge.derivative.operator Ω v τ hτ * sourceRadialWordOperator Ω v τ hτ s.after
  let R := a.operator Ω v τ hτ * sourceRadialWordOperator Ω v τ hτ s.before *
    B.operator Ω v τ hτ * sourceRadialWordOperator Ω v τ hτ s.after
  have hL : IsTraceClass L :=
    sourceRadialWord_twoEndpoints_isTraceClass Ω hfinite v hτ A s.edge.derivative s.before s.after
  have hR : IsTraceClass R :=
    sourceRadialWord_twoEndpoints_isTraceClass Ω hfinite v hτ a B s.before s.after
  have hc :=
    (((sourceRadialEndpointShift_isTraceClass Ω hfinite v hτ a s).smul
      (2 * (↑((d : ℝ) / 2 + v) : ℂ))).sub (hL.add hR)).sub
        ((sourceRadialEndpointDot_isTraceClass Ω hfinite v hτ a s).smul (2 : ℂ))
  have he := sourceRadialEndpointDot_eq_shift_sub_correction Ω hτ a s ha hs
  have hec : sourceRadialEndpointCorrection Ω v t τ hτ a s =
      L + R + sourceRadialEndpointDisplacement Ω v t τ hτ a s := by
    simp only [sourceRadialEndpointCorrection, sourceRadialEndpointDisplacement, L, R, A, B,
      SourceRadialLetter.operator, SourceRadialLetter.derivative,
      sourceRadialEndpointMiddle, sourceRadialEndpointTail, add_mul, mul_assoc]
  rw [hec] at he
  have heq :
      (2 * (↑((d : ℝ) / 2 + v) : ℂ)) • sourceRadialEndpointShift Ω v τ hτ a s -
        (L + R) - (2 : ℂ) • sourceRadialEndpointDot Ω v τ hτ a s =
      sourceRadialEndpointDisplacement Ω v t τ hτ a s := by
    rw [he]
    abel
  rwa [heq] at hc

end HighDimensionalNeumannPolya
