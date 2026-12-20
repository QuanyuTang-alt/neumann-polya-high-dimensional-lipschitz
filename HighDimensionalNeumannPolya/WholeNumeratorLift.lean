module

public import HighDimensionalNeumannPolya.WholeNumeratorCompression
public import HighDimensionalNeumannPolya.FrequencyLift

/-!
The actual whole-space numerator is the zero extension of its actual
coefficient numerator. In particular the inside numerator is trace class,
and its trace is exactly the coefficient trace.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem edge_sandwich_eq_frequencyLift {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) (b c : EdgeKind)
    (A : FreeL2 d →L[ℂ] FreeL2 d) :
    let R := frozenFrequencyRadius 0 ((d : ℝ) / 2) t
    edgeShellMultiplier h hk t b * A * edgeShellMultiplier h hk t c =
      frequencyLift R (frequencyCompression R
        (edgeShellMultiplier h hk t b * A * edgeShellMultiplier h hk t c)) :=
  supported_sandwich_eq_frequencyLift _
    (shellProfileSymbol _ _ _ (h.profiles b) (by cases b <;> unfold edgeProfile <;> fun_prop) t)
    (shellProfileSymbol _ _ _ (h.profiles c) (by cases c <;> unfold edgeProfile <;> fun_prop) t)
    (shellProfileSymbol_supported _ _ t) (shellProfileSymbol_supported _ _ t) A

theorem channelRootDoubleCommutator_eq_frequencyLift (Ω : Opens (Point d)) (b : PositionChannel)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    let R := frozenFrequencyRadius 0 ((d : ℝ) / 2) t
    channelRootDoubleCommutator Ω b h hk t =
      frequencyLift R (frequencyCompression R (channelRootDoubleCommutator Ω b h hk t)) := by
  have hs := edge_sandwich_eq_frequencyLift h hk t .root .root (shellDoubleCommutator Ω t)
  change weightedShellDoubleCommutator Ω (shellProfileSymbol k C 0 h hk t) t =
    frequencyLift _ (frequencyCompression _ _) at hs
  cases b with
  | inside => exact hs
  | outside =>
    change -weightedShellDoubleCommutator Ω (shellProfileSymbol k C 0 h hk t) t = _
    exact (congrArg (fun A : FreeL2 d →L[ℂ] FreeL2 d => -A) hs).trans
      (by
        change -frequencyLift _ (frequencyCompression _
            (weightedShellDoubleCommutator Ω (shellProfileSymbol k C 0 h hk t) t)) =
          frequencyLift _ (frequencyCompression _
            (-weightedShellDoubleCommutator Ω (shellProfileSymbol k C 0 h hk t) t))
        rw [frequencyCompression_neg, frequencyLift_neg])

theorem wholeSpaceNumerator_eq_frequencyLift (Ω : Opens (Point d)) (b : PositionChannel)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    let R := frozenFrequencyRadius 0 ((d : ℝ) / 2) t
    wholeSpaceNumerator Ω b h hk t =
      frequencyLift R (frequencyCompression R (wholeSpaceNumerator Ω b h hk t)) := by
  let R := frozenFrequencyRadius 0 ((d : ℝ) / 2) t
  let A := edgeShellMultiplier (d := d) h hk t .xroot * channelProjection Ω b *
    edgeShellMultiplier h hk t .root
  let B := edgeShellMultiplier (d := d) h hk t .root * channelProjection Ω b *
    edgeShellMultiplier h hk t .xroot
  let C₀ := edgeShellMultiplier (d := d) h hk t .root * channelProjection Ω b *
    edgeShellMultiplier h hk t .square * channelProjection Ω b *
      edgeShellMultiplier h hk t .root
  let L := channelRootDoubleCommutator Ω b h hk t
  have hA := edge_sandwich_eq_frequencyLift h hk t .xroot .root (channelProjection Ω b)
  have hB := edge_sandwich_eq_frequencyLift h hk t .root .xroot (channelProjection Ω b)
  have hmiddle := edge_sandwich_eq_frequencyLift h hk t .root .root
    (channelProjection Ω b * edgeShellMultiplier h hk t .square * channelProjection Ω b)
  have hthird : C₀ = edgeShellMultiplier h hk t .root *
      (channelProjection Ω b * edgeShellMultiplier h hk t .square * channelProjection Ω b) *
        edgeShellMultiplier h hk t .root := by
    dsimp only [C₀]
    noncomm_ring
  have hC := (hthird.trans hmiddle).trans
    (congrArg (fun T : FreeL2 d →L[ℂ] FreeL2 d =>
      frequencyLift R (frequencyCompression R T)) hthird.symm)
  have hL := channelRootDoubleCommutator_eq_frequencyLift Ω b h hk t
  let addF := fun A B : FreeL2 d →L[ℂ] FreeL2 d => A + B
  let subF := fun A B : FreeL2 d →L[ℂ] FreeL2 d => A - B
  change A + B - C₀ + L = frequencyLift R (frequencyCompression R (A + B - C₀ + L))
  exact (congrArg₂ addF (congrArg₂ subF (congrArg₂ addF hA hB) hC) hL).trans
    (frequencyReconstruction_fourTerms R A B C₀ L).symm

theorem wholeSpaceNumerator_inside_eq_coefficientLift (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    let R := frozenFrequencyRadius 0 ((d : ℝ) / 2) t
    wholeSpaceNumerator Ω .inside h hk t =
      frequencyLift R (frozenNumerator Ω R (shellProfileWeight R k C 0 h hk t)
        (regularizationWeight 0 R) ((d : ℝ) / 2) t) :=
  (wholeSpaceNumerator_eq_frequencyLift Ω .inside h hk t).trans
    (congrArg (frequencyLift _) (frequencyCompression_wholeSpaceNumerator_inside Ω hfinite h hk t))

theorem wholeSpaceNumerator_inside_isTraceClass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    IsTraceClass (wholeSpaceNumerator Ω .inside h hk t) := by
  rw [wholeSpaceNumerator_inside_eq_coefficientLift Ω hfinite h hk t]
  exact frequencyLift_isTraceClass _
    (frozenNumerator_isTraceClass Ω hfinite _ _ _ _ _)

theorem wholeSpaceNumerator_inside_operatorTrace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    let R := frozenFrequencyRadius 0 ((d : ℝ) / 2) t
    operatorTrace (wholeSpaceNumerator Ω .inside h hk t) =
      operatorTrace (frozenNumerator Ω R (shellProfileWeight R k C 0 h hk t)
        (regularizationWeight 0 R) ((d : ℝ) / 2) t) := by
  rw [wholeSpaceNumerator_inside_eq_coefficientLift Ω hfinite h hk t]
  exact frequencyLift_operatorTrace _
    (frozenNumerator_isTraceClass Ω hfinite _ _ _ _ _)

end HighDimensionalNeumannPolya
