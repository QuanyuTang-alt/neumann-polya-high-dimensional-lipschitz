module

public import HighDimensionalNeumannPolya.RetainedGManyDampedTail
public import HighDimensionalNeumannPolya.ScalarSourceClosedWords

/-!
Literal closed words with one high angular mark. Their raw trace equals
the compact anchored trace, and their position prefixes are identified
with the actual projection paths.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def retainedGMarkedClosedWordOperator (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G H : ℝ) (z : RetainedGPowers) (K : RadialKernelKind)
    (τ : ℝ≥0) (hτ : 0 < τ) (xs : List RetainedGKernelLetter) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  ((retainedGMarkedSymbol ε ha (hδ.trans_le hδt) hl r hr R G H z).operator volume *
    K.operator Ω τ hτ * (physicalSupportAnchorSymbol ε t).operator volume) *
      retainedGCompactWordOperator Ω ε ha hδ hδt hl hR r hr G τ hτ xs

theorem retainedGMarkedClosedWord_raw_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G H : ℝ) (z : RetainedGPowers) (K : RadialKernelKind)
    (τ : ℝ≥0) (hτ : 0 < τ) (xs : List RetainedGKernelLetter) (hne : xs ≠ []) :
    IsTraceClass ((retainedGMarkedSymbol ε ha (hδ.trans_le hδt) hl r hr R G H z).operator volume *
      K.operator Ω τ hτ * scalarSourceWordOperator Ω τ hτ xs
        (fun x => retainedGPowerSymbol ε ha hδ hδt hl hR r hr G x.1.powers x.1.positiveCutoff)
        Prod.snd) := by
  apply scalarSourceMarkedWord_isTraceClass Ω hfinite 0 τ hτ
    (physicalSupportEndpoint ε t d) _ K xs hne _ Prod.snd
  · exact physicalSupportEndpoint_mul_supported ε
      (contDiff_physicalHighGCutoff H
        (contDiff_physicalRetainedGPower ε ha (hδ.trans_le hδt) hl r hr R G z))
      ((physicalRetainedGPower_supported ε ha t l r R G z).highGCutoff H) _ (fun _ => rfl)
  · intro x _
    exact physicalSupportEndpoint_mul_supported ε
      (contDiff_physicalRetainedGPower ε ha (hδ.trans_le hδt) hl r hr R G x.1.powers)
      (physicalRetainedGPower_supported ε ha t l r R G x.1.powers) _ (fun _ => rfl)

theorem retainedGMarkedClosedWord_trace_eq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G H : ℝ) (z : RetainedGPowers) (K : RadialKernelKind)
    (τ : ℝ≥0) (hτ : 0 < τ) (xs : List RetainedGKernelLetter) (hne : xs ≠ []) :
    IsTraceClass (retainedGMarkedClosedWordOperator Ω ε ha hδ hδt hl hR r hr
      G H z K τ hτ xs) ∧
      operatorTrace (retainedGMarkedClosedWordOperator Ω ε ha hδ hδt hl hR r hr G H z K τ hτ xs) =
        operatorTrace ((retainedGMarkedSymbol ε ha (hδ.trans_le hδt) hl r hr R G H z).operator volume *
          K.operator Ω τ hτ * scalarSourceWordOperator Ω τ hτ xs
            (fun x => retainedGPowerSymbol ε ha hδ hδt hl hR r hr G x.1.powers x.1.positiveCutoff)
            Prod.snd) := by
  exact anchoredScalarSourceWordOperator_marked_trace_eq Ω τ hτ
    ((physicalSupportAnchorSymbol ε t).operator volume) _ _ xs hne _ Prod.snd
    (fun x _ => physicalSupportAnchorSymbol_mul_retained ε ha hδ hδt hl hR r hr G x.1)
    (physicalSupportAnchorSymbol_mul_marked ε ha (hδ.trans_le hδt) hl r hr R G H z)
    (retainedGMarkedClosedWord_raw_isTraceClass Ω hfinite ε ha hδ hδt hl hR r hr
      G H z K τ hτ xs hne)

theorem retainedGCompactWord_anchor_left (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (G : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) (xs : List RetainedGKernelLetter) (hne : xs ≠ []) :
    (physicalSupportAnchorSymbol ε t).operator volume *
      retainedGCompactWordOperator Ω ε ha hδ hδt hl hR r hr G τ hτ xs =
        retainedGCompactWordOperator Ω ε ha hδ hδt hl hR r hr G τ hτ xs :=
  anchoredScalarSourceWordOperator_anchor_left Ω τ hτ _ xs hne _ Prod.snd
    (fun x _ => physicalSupportAnchorSymbol_mul_retained ε ha hδ hδt hl hR r hr G x.1)

theorem retainedGMarkedClosedWord_position_damped_split (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (T G H : ℝ) (z : RetainedGPowers) (us : List PositiveRetainedGPowers)
    (v : PositiveRetainedGPowers) (τ : ℝ≥0) (hτ : 0 < τ) (after : List RetainedGKernelLetter) :
    retainedGMarkedClosedWordOperator Ω ε ha hδ hδt hl hR r hr G H z .position τ hτ
      (us.map (fun u => (u, .position)) ++ (v, .damped) :: after) =
        ((retainedGMarkedSymbol ε ha (hδ.trans_le hδt) hl r hr R G H z).operator volume *
          projectionWord (positionProjection Ω)
            (us.map (retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G))) *
              retainedGAnchoredDampedOperator Ω ε ha hδ hδt hl hR r hr G v τ hτ *
                retainedGCompactWordOperator Ω ε ha hδ hδt hl hR r hr G τ hτ after := by
  let Z := retainedGAnchoredDampedOperator Ω ε ha hδ hδt hl hR r hr G v τ hτ *
    retainedGCompactWordOperator Ω ε ha hδ hδt hl hR r hr G τ hτ after
  have hZ : (physicalSupportAnchorSymbol ε t).operator volume * Z = Z := by
    dsimp only [Z, retainedGAnchoredDampedOperator]
    simp only [← mul_assoc, physicalSupportAnchorSymbol_mul_retained ε ha hδ hδt hl hR r hr G v]
  have hp := anchoredScalarSourceProjection_prefix Ω τ hτ
    ((physicalSupportAnchorSymbol ε t).operator volume) us
    (fun u => retainedGPowerSymbol ε ha hδ hδt hl hR r hr G u.powers u.positiveCutoff)
    (fun _ => .position) (retainedGProjectionLetter ε ha hδ hδt hl hR r hr T G)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun u _ => physicalSupportAnchorSymbol_mul_retained ε ha hδ hδt hl hR r hr G u) Z hZ
  have hc :
      retainedGCompactWordOperator Ω ε ha hδ hδt hl hR r hr G τ hτ
        (us.map (fun u => (u, .position))) =
      anchoredScalarSourceWordOperator Ω τ hτ ((physicalSupportAnchorSymbol ε t).operator volume) us
        (fun u => retainedGPowerSymbol ε ha hδ hδt hl hR r hr G u.powers u.positiveCutoff)
        (fun _ => .position) := by
    simp only [retainedGCompactWordOperator, anchoredScalarSourceWordOperator,
      List.map_map, Function.comp_def]
  unfold retainedGMarkedClosedWordOperator
  rw [retainedGCompactWordOperator_append, hc]
  change _ * (_ * Z) = _
  simpa only [RadialKernelKind.operator, Z, mul_assoc] using
    congrArg ((retainedGMarkedSymbol ε ha (hδ.trans_le hδt) hl r hr R G H z).operator volume * ·) hp

end HighDimensionalNeumannPolya
