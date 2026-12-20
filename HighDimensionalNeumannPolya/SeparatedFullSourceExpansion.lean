module

public import HighDimensionalNeumannPolya.SeparatedFrameSourceExpansion
public import HighDimensionalNeumannPolya.ScalarSourceTrace
public import HighDimensionalNeumannPolya.FiniteSeparatedChoices

/-!
All separated coefficient sums expand simultaneously into actual finite
source words. Scalar parameter products are retained, as is the original
kernel at every vertex. Trace class and free integrability precede the
finite trace and integral expansions.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

structure SeparatedSourceCoefficient where
  profile : SeparatedScalarProfile
  kind : RadialKernelKind

structure SeparatedSourceGroup where
  profiles : List SeparatedScalarProfile
  kind : RadialKernelKind

def SeparatedSourceGroup.terms (g : SeparatedSourceGroup) : List SeparatedSourceCoefficient :=
  g.profiles.map (fun s => ⟨s, g.kind⟩)

def separatedFullSourceChoices (gs : List SeparatedSourceGroup) :
    List (List SeparatedSourceCoefficient) :=
  separatedCoefficientChoices (gs.map SeparatedSourceGroup.terms)

def SeparatedSourceCoefficient.sourceLetter (s : SeparatedSourceCoefficient) :
    SourceFrameCompactLetter := s.profile.sourceLetter s.kind

def separatedSourceLetters (xs : List SeparatedSourceCoefficient) :
    List SourceFrameCompactLetter := xs.map SeparatedSourceCoefficient.sourceLetter

variable {d : ℕ}

def separatedSourceParameter (xs : List SeparatedSourceCoefficient) (t : ℝ) (r : Point d) : ℂ :=
  (xs.map (fun s => (s.profile.parameterValue t r : ℂ))).prod

theorem separatedFullSourceChoices_length (gs : List SeparatedSourceGroup)
    (xs : List SeparatedSourceCoefficient) (hx : xs ∈ separatedFullSourceChoices gs) :
    (separatedSourceLetters xs).length = gs.length := by
  rw [separatedSourceLetters, List.length_map,
    separatedCoefficientChoices_length _ _ hx, List.length_map]

theorem separatedFullSourceChoices_kinds (gs : List SeparatedSourceGroup)
    (xs : List SeparatedSourceCoefficient) (hx : xs ∈ separatedFullSourceChoices gs) :
    xs.map SeparatedSourceCoefficient.kind = gs.map SeparatedSourceGroup.kind := by
  apply separatedCoefficientChoices_preserves_projection gs
    SeparatedSourceGroup.terms SeparatedSourceCoefficient.kind SeparatedSourceGroup.kind _ xs hx
  intro g _ a ha
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp ha
  rfl

theorem separatedSourceWord_operator (Ω : Opens (Point d)) (ε : ℝ≥0)
    (t : ℝ) (r : Point d) (τ : ℝ≥0) (hτ : 0 < τ)
    (xs : List SeparatedSourceCoefficient) (U : OrthogonalFrame d) :
    scalarSourceWordOperator Ω τ hτ xs (fun s => s.profile.frameSymbol ε t r U)
      SeparatedSourceCoefficient.kind =
        separatedSourceParameter xs t r •
          sourceFrameCompactWordOperator Ω 0 τ hτ ε r (separatedSourceLetters xs) U := by
  induction xs with
  | nil =>
    change (1 : FreeL2 d →L[ℂ] FreeL2 d) = (1 : ℂ) • 1
    exact (one_smul ℂ _).symm
  | cons s xs ih =>
    change ((s.profile.frameSymbol ε t r U).operator volume * s.kind.operator Ω τ hτ) *
      scalarSourceWordOperator Ω τ hτ xs (fun s => s.profile.frameSymbol ε t r U)
        SeparatedSourceCoefficient.kind = _
    rw [ih, SeparatedScalarProfile.frameSymbol, boundedSymbolRealScale_operator,
      smul_mul_assoc, smul_mul_smul_comm]
    rfl

theorem separatedSourceWord_freeValue (xs : List SeparatedSourceCoefficient)
    (ε : ℝ≥0) (t : ℝ) (r : Point d) (U : OrthogonalFrame d) (ξ : Point d) :
    scalarSourceFreeValue xs (fun s => s.profile.frameSymbol ε t r U) ξ =
      separatedSourceParameter xs t r *
        scalarFrameWord ε r 0 (separatedSourceLetters xs) U ξ := by
  simp only [scalarSourceFreeValue, SeparatedScalarProfile.frameSymbol,
    boundedSymbolRealScale, separatedSourceParameter, scalarFrameWord,
    separatedSourceLetters, List.map_map, Function.comp_def,
    SeparatedSourceCoefficient.sourceLetter, SeparatedScalarProfile.sourceLetter]
  exact List.prod_map_mul

theorem separatedFullSourceChoices_operator (Ω : Opens (Point d)) (ε : ℝ≥0)
    (t : ℝ) (r : Point d) (τ : ℝ≥0) (hτ : 0 < τ)
    (gs : List SeparatedSourceGroup) (U : OrthogonalFrame d) :
    scalarSourceWordOperator Ω τ hτ gs
      (fun g => separatedFrameSumSymbol g.profiles ε t r U) SeparatedSourceGroup.kind =
        ((separatedFullSourceChoices gs).map (fun xs => separatedSourceParameter xs t r •
          sourceFrameCompactWordOperator Ω 0 τ hτ ε r (separatedSourceLetters xs) U)).sum := by
  have hg (g : SeparatedSourceGroup) :
      (separatedFrameSumSymbol g.profiles ε t r U).operator volume *
        g.kind.operator Ω τ hτ =
      (g.terms.map (fun s => (s.profile.frameSymbol ε t r U).operator volume *
        s.kind.operator Ω τ hτ)).sum := by
    rw [separatedFrameSumSymbol, boundedSymbolListSum_operator, List.map_map,
      ← List.sum_map_mul_right]
    simp only [SeparatedSourceGroup.terms, List.map_map, Function.comp_def]
  simp only [scalarSourceWordOperator]
  simp_rw [hg]
  have he := separatedCoefficientChoices_prod_sum (gs.map SeparatedSourceGroup.terms)
    (fun s : SeparatedSourceCoefficient =>
      (s.profile.frameSymbol ε t r U).operator volume * s.kind.operator Ω τ hτ)
  simp only [List.map_map, Function.comp_def] at he
  rw [← he]
  change ((separatedFullSourceChoices gs).map (fun xs =>
    scalarSourceWordOperator Ω τ hτ xs (fun s => s.profile.frameSymbol ε t r U)
      SeparatedSourceCoefficient.kind)).sum = _
  simp_rw [separatedSourceWord_operator]

theorem separatedFullSourceChoices_freeValue (gs : List SeparatedSourceGroup)
    (ε : ℝ≥0) (t : ℝ) (r : Point d) (U : OrthogonalFrame d) (ξ : Point d) :
    scalarSourceFreeValue gs (fun g => separatedFrameSumSymbol g.profiles ε t r U) ξ =
      ((separatedFullSourceChoices gs).map (fun xs => separatedSourceParameter xs t r *
        scalarFrameWord ε r 0 (separatedSourceLetters xs) U ξ)).sum := by
  have hg (g : SeparatedSourceGroup) :
      (separatedFrameSumSymbol g.profiles ε t r U).symbol ξ =
        (g.terms.map (fun s => (s.profile.frameSymbol ε t r U).symbol ξ)).sum := by
    rw [separatedFrameSumSymbol, boundedSymbolListSum_symbol, List.map_map]
    simp only [SeparatedSourceGroup.terms, List.map_map, Function.comp_def]
  simp only [scalarSourceFreeValue]
  simp_rw [hg]
  have he := separatedCoefficientChoices_prod_sum (gs.map SeparatedSourceGroup.terms)
    (fun s : SeparatedSourceCoefficient => (s.profile.frameSymbol ε t r U).symbol ξ)
  simp only [List.map_map, Function.comp_def] at he
  rw [← he]
  change ((separatedFullSourceChoices gs).map (fun xs =>
    scalarSourceFreeValue xs (fun s => s.profile.frameSymbol ε t r U) ξ)).sum = _
  simp_rw [separatedSourceWord_freeValue]

theorem separatedSourceWord_free_integrable (xs : List SeparatedSourceCoefficient)
    (hn : 2 ≤ (separatedSourceLetters xs).length) (ε : ℝ≥0)
    (t : ℝ) (r : Point d) (U : OrthogonalFrame d) :
    Integrable (fun ξ : Point d => separatedSourceParameter xs t r *
      scalarFrameWord ε r 0 (separatedSourceLetters xs) U ξ) := by
  have hne : separatedSourceLetters xs ≠ [] := by
    intro h
    rw [h, List.length_nil] at hn
    omega
  have hi := integrable_markedScalarFrameWord ε r 0 boundedSymbolOne
    (separatedSourceLetters xs) hne U
  have hs : Integrable (scalarFrameWord ε r 0 (separatedSourceLetters xs) U) := by
    simpa only [boundedSymbolOne, one_mul] using hi
  exact hs.const_mul _

theorem separatedFullSourceChoices_relativeTrace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    (t : ℝ) (r : Point d) (τ : ℝ≥0) (hτ : 0 < τ)
    (gs : List SeparatedSourceGroup) (hn : 2 ≤ gs.length) (U : OrthogonalFrame d) :
    scalarSourceRelativeTrace Ω τ hτ gs
      (fun g => separatedFrameSumSymbol g.profiles ε t r U) SeparatedSourceGroup.kind =
        ((separatedFullSourceChoices gs).map (fun xs => separatedSourceParameter xs t r *
          sourceFrameRelativeTrace Ω 0 τ hτ ε r (separatedSourceLetters xs) U)).sum := by
  let cs := separatedFullSourceChoices gs
  have hlen (xs) (hx : xs ∈ cs) : 2 ≤ (separatedSourceLetters xs).length := by
    rw [separatedFullSourceChoices_length gs xs hx]
    exact hn
  have htc (xs) (hx : xs ∈ cs) :=
    sourceFrameCompactWord_isTraceClass_of_length Ω hfinite 0 hτ ε r
      (separatedSourceLetters xs) (hlen xs hx) U
  have hi (xs) (hx : xs ∈ cs) :=
    separatedSourceWord_free_integrable xs (hlen xs hx) ε t r U
  have hfree (xs) (hx : xs ∈ cs) :
      sourceRadialFreeCoefficient Ω (sourceFrameRadialLetters (separatedSourceLetters xs)) =
        (domainVolume (Ω : Set (Point d)) : ℂ) *
          (gs.map (fun g => g.kind.freeScalar)).prod := by
    simp only [sourceRadialFreeCoefficient, sourceFrameRadialLetters, separatedSourceLetters,
      List.map_map, Function.comp_def, SourceFrameCompactLetter.radialLetter,
      SeparatedSourceCoefficient.sourceLetter, SeparatedScalarProfile.sourceLetter]
    have he := separatedFullSourceChoices_kinds gs xs hx
    have hm := congrArg (List.map RadialKernelKind.freeScalar) he
    simp only [List.map_map, Function.comp_def] at hm
    rw [hm]
  have htr :
      operatorTrace (scalarSourceWordOperator Ω τ hτ gs
        (fun g => separatedFrameSumSymbol g.profiles ε t r U) SeparatedSourceGroup.kind) =
        (cs.map (fun xs => separatedSourceParameter xs t r *
          operatorTrace (sourceFrameCompactWordOperator Ω 0 τ hτ ε r
            (separatedSourceLetters xs) U))).sum := by
    rw [separatedFullSourceChoices_operator,
      (operatorTrace_list_sum cs _ (fun xs hx => (htc xs hx).smul _)).2]
    apply congrArg List.sum
    apply List.map_congr_left
    intro xs hx
    exact operatorTrace_smul (htc xs hx) _
  have hfi :
      (∫ ξ : Point d, scalarSourceFreeValue gs
        (fun g => separatedFrameSumSymbol g.profiles ε t r U) ξ) =
        (cs.map (fun xs => separatedSourceParameter xs t r *
          ∫ ξ : Point d, scalarFrameWord ε r 0 (separatedSourceLetters xs) U ξ)).sum := by
    simp_rw [separatedFullSourceChoices_freeValue]
    rw [integral_list_map_sum volume cs _ hi]
    simp_rw [integral_const_mul]
  have he :
      (cs.map (fun xs => separatedSourceParameter xs t r *
        sourceFrameRelativeTrace Ω 0 τ hτ ε r (separatedSourceLetters xs) U)).sum =
      (cs.map (fun xs => separatedSourceParameter xs t r *
        operatorTrace (sourceFrameCompactWordOperator Ω 0 τ hτ ε r
          (separatedSourceLetters xs) U))).sum -
        ((domainVolume (Ω : Set (Point d)) : ℂ) *
          (gs.map (fun g => g.kind.freeScalar)).prod) *
        (cs.map (fun xs => separatedSourceParameter xs t r *
          ∫ ξ : Point d, scalarFrameWord ε r 0 (separatedSourceLetters xs) U ξ)).sum := by
    have hm :
        cs.map (fun xs => separatedSourceParameter xs t r *
          sourceFrameRelativeTrace Ω 0 τ hτ ε r (separatedSourceLetters xs) U) =
        cs.map (fun xs => separatedSourceParameter xs t r *
          operatorTrace (sourceFrameCompactWordOperator Ω 0 τ hτ ε r
            (separatedSourceLetters xs) U) -
          ((domainVolume (Ω : Set (Point d)) : ℂ) *
            (gs.map (fun g => g.kind.freeScalar)).prod) *
            (separatedSourceParameter xs t r *
              ∫ ξ : Point d, scalarFrameWord ε r 0 (separatedSourceLetters xs) U ξ)) := by
      apply List.map_congr_left
      intro xs hx
      unfold sourceFrameRelativeTrace
      rw [hfree xs hx]
      ring
    rw [hm, complex_list_sum_sub, List.sum_map_mul_left]
  rw [he]
  unfold scalarSourceRelativeTrace
  rw [htr, hfi]

end HighDimensionalNeumannPolya
