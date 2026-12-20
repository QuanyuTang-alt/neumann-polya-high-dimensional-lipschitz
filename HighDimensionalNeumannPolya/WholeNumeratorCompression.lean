module

public import HighDimensionalNeumannPolya.ShellCoefficientAlgebra
public import HighDimensionalNeumannPolya.WholeSpaceSelfAdjoint

/-!
Exact compression of the whole-space numerator, including its two
position projections in the quartic term. The inside channel equals
the numerator of the actual modulated Sobolev trial construction.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem shell_source_polynomial_eq {A : Type*} [Ring A] (P K X H L Y : A)
    (hX : X = Y * K) (hH : H = K * K) :
    X * P * K + K * P * X - K * P * H * P * K + L =
      Y * K * P * K + K * P * Y * K - K * P * (K * K) * P * K + L := by
  rw [hX, hH]
  noncomm_ring

def edgeCoefficientMultiplier (R : ℝ≥0) {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) (b : EdgeKind) :
    frequencySpace (d := d) R →L[ℂ] frequencySpace (d := d) R :=
  (shellProfileWeight R (edgeProfile k b) (edgeProfileConstant C b)
    (edgeProfileDegree b) (h.profiles b) (by cases b <;> unfold edgeProfile <;> fun_prop) t).operator

theorem edgeCoefficientMultiplier_root (R : ℝ≥0) {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    edgeCoefficientMultiplier (d := d) R h hk t .root =
      (shellProfileWeight R k C 0 h hk t).operator := rfl

theorem edgeCoefficientMultiplier_square (R : ℝ≥0) {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    edgeCoefficientMultiplier (d := d) R h hk t .square =
      edgeCoefficientMultiplier R h hk t .root * edgeCoefficientMultiplier R h hk t .root :=
  shellCoefficient_square R h hk t

theorem edgeCoefficientMultiplier_xroot (R : ℝ≥0) {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    edgeCoefficientMultiplier (d := d) R h hk t .xroot =
      FrozenTrial.radialX (momentum R) 0 ((d : ℝ) / 2) t *
        edgeCoefficientMultiplier R h hk t .root :=
  shellCoefficient_xroot R h hk t

theorem frequencyCompression_edge_sandwich (R : ℝ≥0) {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) (b c : EdgeKind)
    (A : FreeL2 d →L[ℂ] FreeL2 d) :
    frequencyCompression R (edgeShellMultiplier h hk t b * A * edgeShellMultiplier h hk t c) =
      edgeCoefficientMultiplier R h hk t b * frequencyCompression R A *
        edgeCoefficientMultiplier R h hk t c := by
  change frequencyCompression R
      ((shellProfileSymbol _ _ _ _ _ t).operator volume * A *
        (shellProfileSymbol _ _ _ _ _ t).operator volume) = _
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
  rw [frequencyCompression_sandwich]
  simp only [edgeCoefficientMultiplier, shellProfileWeight_operator]

theorem frequencyCompression_edge_middle (Ω : Opens (Point d)) (b : PositionChannel)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    let R := frozenFrequencyRadius 0 ((d : ℝ) / 2) t
    frequencyCompression R
      (channelProjection Ω b * edgeShellMultiplier h hk t .square * channelProjection Ω b) =
      frequencyCompression R (channelProjection Ω b) *
        edgeCoefficientMultiplier R h hk t .square *
          frequencyCompression R (channelProjection Ω b) := by
  dsimp only
  change frequencyCompression _
    (channelProjection Ω b * (shellProfileSymbol _ _ _ _ _ t).operator volume *
      channelProjection Ω b) = _
  rw [frequencyCompression_supported_middle _ _ (shellProfileSymbol_supported _ _ t)]
  simp only [edgeCoefficientMultiplier, shellProfileWeight_operator]

theorem frequencyCompression_wholeSpaceNumerator (Ω : Opens (Point d)) (b : PositionChannel)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    let R := frozenFrequencyRadius 0 ((d : ℝ) / 2) t
    let P := frequencyCompression R (channelProjection Ω b)
    let K := edgeCoefficientMultiplier R h hk t .root
    let X := edgeCoefficientMultiplier R h hk t .xroot
    let H := edgeCoefficientMultiplier R h hk t .square
    frequencyCompression R (wholeSpaceNumerator Ω b h hk t) =
      X * P * K + K * P * X - K * P * H * P * K +
        frequencyCompression R (channelRootDoubleCommutator Ω b h hk t) := by
  let R := frozenFrequencyRadius 0 ((d : ℝ) / 2) t
  change frequencyCompression R (wholeSpaceNumerator Ω b h hk t) = _
  have h₁ := frequencyCompression_edge_sandwich R h hk t .xroot .root (channelProjection Ω b)
  have h₂ := frequencyCompression_edge_sandwich R h hk t .root .xroot (channelProjection Ω b)
  have h₃ := frequencyCompression_edge_sandwich R h hk t .root .root
    (channelProjection Ω b * edgeShellMultiplier h hk t .square * channelProjection Ω b)
  have hmiddle := frequencyCompression_edge_middle Ω b h hk t
  change frequencyCompression R _ = _ at hmiddle
  have hthird :
      edgeShellMultiplier h hk t .root * channelProjection Ω b *
        edgeShellMultiplier h hk t .square * channelProjection Ω b *
          edgeShellMultiplier h hk t .root =
      edgeShellMultiplier h hk t .root *
        (channelProjection Ω b * edgeShellMultiplier h hk t .square * channelProjection Ω b) *
          edgeShellMultiplier h hk t .root := by noncomm_ring
  have hquartic := (congrArg (frequencyCompression R) hthird).trans h₃
  have hquartic := hquartic.trans (congrArg
    (fun A => edgeCoefficientMultiplier R h hk t .root * A *
      edgeCoefficientMultiplier R h hk t .root) hmiddle)
  let A := edgeShellMultiplier (d := d) h hk t .xroot * channelProjection Ω b *
    edgeShellMultiplier h hk t .root
  let B := edgeShellMultiplier (d := d) h hk t .root * channelProjection Ω b *
    edgeShellMultiplier h hk t .xroot
  let C₀ := edgeShellMultiplier (d := d) h hk t .root * channelProjection Ω b *
    edgeShellMultiplier h hk t .square * channelProjection Ω b *
      edgeShellMultiplier h hk t .root
  let L := channelRootDoubleCommutator Ω b h hk t
  change frequencyCompression R (A + B - C₀ + L) = _
  have hlinear : frequencyCompression R (A + B - C₀ + L) =
      frequencyCompression R A + frequencyCompression R B - frequencyCompression R C₀ +
        frequencyCompression R L :=
    (frequencyCompression_add R (A + B - C₀) L).trans
      (congrArg (fun T => T + frequencyCompression R L)
        ((frequencyCompression_sub R (A + B) C₀).trans
          (congrArg (fun T => T - frequencyCompression R C₀) (frequencyCompression_add R A B))))
  let addC := fun A B : frequencySpace (d := d) R →L[ℂ] frequencySpace (d := d) R => A + B
  let subC := fun A B : frequencySpace (d := d) R →L[ℂ] frequencySpace (d := d) R => A - B
  refine hlinear.trans ((congrArg₂ addC
    (congrArg₂ subC (congrArg₂ addC h₁ h₂) hquartic) rfl).trans ?_)
  simp only [addC, subC, mul_assoc]
  rfl

theorem frequencyCompression_wholeSpaceNumerator_inside (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    let R := frozenFrequencyRadius 0 ((d : ℝ) / 2) t
    frequencyCompression R (wholeSpaceNumerator Ω .inside h hk t) =
      frozenNumerator Ω R (shellProfileWeight R k C 0 h hk t)
        (regularizationWeight 0 R) ((d : ℝ) / 2) t := by
  let R := frozenFrequencyRadius 0 ((d : ℝ) / 2) t
  change frequencyCompression R (wholeSpaceNumerator Ω .inside h hk t) =
    frozenNumerator Ω R (shellProfileWeight R k C 0 h hk t)
      (regularizationWeight 0 R) ((d : ℝ) / 2) t
  let P := FrozenTrial.gram (coefficientRestriction Ω R)
  let K := edgeCoefficientMultiplier (d := d) R h hk t .root
  let X := edgeCoefficientMultiplier (d := d) R h hk t .xroot
  let H := edgeCoefficientMultiplier (d := d) R h hk t .square
  let L := (shellProfileWeight (d := d) R k C 0 h hk t).operator *
    FrozenTrial.doubleCommutator P (momentum R) *
      (shellProfileWeight (d := d) R k C 0 h hk t).operator
  have hwhole := frequencyCompression_wholeSpaceNumerator Ω .inside h hk t
  have hposition := frequencyCompression_positionProjection Ω R
  change frequencyCompression R (channelProjection Ω .inside) = P at hposition
  have hdouble := frequencyCompression_weightedShellDoubleCommutator Ω hfinite R h hk t
  change frequencyCompression R (channelRootDoubleCommutator Ω .inside h hk t) = L at hdouble
  have hwhole' : frequencyCompression R (wholeSpaceNumerator Ω .inside h hk t) =
      X * P * K + K * P * X - K * P * H * P * K + L := by
    change frequencyCompression R (wholeSpaceNumerator Ω .inside h hk t) = _ at hwhole
    exact hwhole.trans (congrArg₂
      (fun P L : frequencySpace (d := d) R →L[ℂ] frequencySpace (d := d) R =>
        X * P * K + K * P * X - K * P * H * P * K + L) hposition hdouble)
  have hpoly := shell_source_polynomial_eq P K X H L
    (FrozenTrial.radialX (momentum R) 0 ((d : ℝ) / 2) t)
    (edgeCoefficientMultiplier_xroot R h hk t) (edgeCoefficientMultiplier_square R h hk t)
  have hsource : FrozenTrial.sourceNumerator (coefficientRestriction Ω R)
      (shellProfileWeight (d := d) R k C 0 h hk t).operator 0 (momentum R) ((d : ℝ) / 2) t =
      frozenNumerator Ω R (shellProfileWeight R k C 0 h hk t)
        (regularizationWeight 0 R) ((d : ℝ) / 2) t :=
    (congrArg (fun G => FrozenTrial.sourceNumerator (coefficientRestriction Ω R)
      (shellProfileWeight (d := d) R k C 0 h hk t).operator G (momentum R)
        ((d : ℝ) / 2) t) (regularizationWeight_zero_operator R).symm).trans
      (source_frozenNumerator_eq Ω R (shellProfileWeight R k C 0 h hk t)
        (regularizationWeight 0 R) ((d : ℝ) / 2) t)
  exact hwhole'.trans (hpoly.trans hsource)

end HighDimensionalNeumannPolya
