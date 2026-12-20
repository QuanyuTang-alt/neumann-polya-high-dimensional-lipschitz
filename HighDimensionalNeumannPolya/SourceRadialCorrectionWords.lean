module

public import HighDimensionalNeumannPolya.RadialRelativeTransportIdentity
public import HighDimensionalNeumannPolya.SourceRadialDisplacementBound

/-!
Literal radial correction words for the exact transport identity.
Only scalar weights are changed; all kernel kinds and cyclic positions
are retained. The first differentiated endpoint occurs twice.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def SourceRadialLetter.timesArgument (a : SourceRadialLetter) : SourceRadialLetter :=
  ⟨a.weight.timesArgument, a.kind⟩

def sourceRadialFirstCorrectionWord (a : SourceRadialLetter)
    (as : List SourceRadialLetter) : List SourceRadialLetter :=
  a.derivative.timesArgument :: as

def sourceRadialLeftCorrectionWord (a : SourceRadialLetter)
    (s : FirstWordDescriptor SourceRadialLetter) : List SourceRadialLetter :=
  a.timesArgument :: (s.before ++ s.edge.derivative :: s.after)

def sourceRadialRightCorrectionWord (a : SourceRadialLetter)
    (s : FirstWordDescriptor SourceRadialLetter) : List SourceRadialLetter :=
  a :: (s.before ++ s.edge.derivative.timesArgument :: s.after)

def sourceRadialCorrectionWords (a : SourceRadialLetter)
    (as : List SourceRadialLetter) : List (List SourceRadialLetter) :=
  sourceRadialFirstCorrectionWord a as :: sourceRadialFirstCorrectionWord a as ::
    ((firstWordDescriptors as).map (sourceRadialLeftCorrectionWord a) ++
      (firstWordDescriptors as).map (sourceRadialRightCorrectionWord a))

theorem sourceRadialCorrectionWords_length (a : SourceRadialLetter)
    (as w : List SourceRadialLetter) (hw : w ∈ sourceRadialCorrectionWords a as) :
    w.length = (a :: as).length := by
  simp only [sourceRadialCorrectionWords, List.mem_cons, List.mem_append,
    List.mem_map] at hw
  rcases hw with rfl | rfl | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
  · rfl
  · rfl
  · have h := congrArg List.length (firstWordDescriptors_spec as s hs)
    simp only [FirstWordDescriptor.word, List.length_append, List.length_cons] at h
    simpa only [sourceRadialLeftCorrectionWord, List.length_cons, List.length_append] using
      congrArg (fun n : ℕ => n + 1) h
  · have h := congrArg List.length (firstWordDescriptors_spec as s hs)
    simp only [FirstWordDescriptor.word, List.length_append, List.length_cons] at h
    simpa only [sourceRadialRightCorrectionWord, List.length_cons, List.length_append] using
      congrArg (fun n : ℕ => n + 1) h

theorem sourceRadialCorrectionWords_kinds (a : SourceRadialLetter)
    (as w : List SourceRadialLetter) (hw : w ∈ sourceRadialCorrectionWords a as) :
    w.map SourceRadialLetter.kind = (a :: as).map SourceRadialLetter.kind := by
  simp only [sourceRadialCorrectionWords, List.mem_cons, List.mem_append,
    List.mem_map] at hw
  rcases hw with rfl | rfl | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
  · rfl
  · rfl
  · rw [← firstWordDescriptors_spec as s hs]
    simp only [sourceRadialLeftCorrectionWord, FirstWordDescriptor.word,
      List.map_cons, List.map_append, SourceRadialLetter.timesArgument,
      SourceRadialLetter.derivative]
  · rw [← firstWordDescriptors_spec as s hs]
    simp only [sourceRadialRightCorrectionWord, FirstWordDescriptor.word,
      List.map_cons, List.map_append, SourceRadialLetter.timesArgument,
      SourceRadialLetter.derivative]

variable {d : ℕ}

theorem sourceRadialFirstCorrectionWord_operator (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (a : SourceRadialLetter) (as : List SourceRadialLetter) :
    sourceRadialFirstCorrection Ω v τ hτ a as =
      sourceRadialWordOperator Ω v τ hτ (sourceRadialFirstCorrectionWord a as) +
        sourceRadialWordOperator Ω v τ hτ (sourceRadialFirstCorrectionWord a as) := by
  simp only [sourceRadialFirstCorrection, sourceRadialFirstCorrectionWord,
    sourceRadialWordOperator, List.map_cons, List.prod_cons,
    SourceRadialLetter.operator, SourceRadialLetter.timesArgument,
    SourceRadialLetter.derivative, mul_assoc]
  module

theorem sourceRadialEndpointCorrection_words (Ω : Opens (Point d)) (v t : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (a : SourceRadialLetter)
    (s : FirstWordDescriptor SourceRadialLetter) :
    sourceRadialEndpointCorrection Ω v t τ hτ a s =
      sourceRadialWordOperator Ω v τ hτ (sourceRadialLeftCorrectionWord a s) +
        sourceRadialWordOperator Ω v τ hτ (sourceRadialRightCorrectionWord a s) +
          sourceRadialEndpointDisplacement Ω v t τ hτ a s := by
  simp only [sourceRadialEndpointCorrection, sourceRadialLeftCorrectionWord,
    sourceRadialRightCorrectionWord, sourceRadialEndpointDisplacement,
    sourceRadialEndpointMiddle, sourceRadialEndpointTail, sourceRadialWordOperator,
    List.map_cons, List.map_append, List.prod_cons, List.prod_append,
    SourceRadialLetter.operator, SourceRadialLetter.timesArgument,
    SourceRadialLetter.derivative, add_mul, mul_assoc]

theorem sourceRadialTransportCorrection_words (Ω : Opens (Point d)) (v t : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (a : SourceRadialLetter) (as : List SourceRadialLetter) :
    sourceRadialTransportCorrection Ω v t τ hτ a as =
      ((sourceRadialCorrectionWords a as).map (sourceRadialWordOperator Ω v τ hτ)).sum +
        sourceRadialDisplacementSum Ω v t τ hτ a as := by
  rw [sourceRadialTransportCorrection, sourceRadialFirstCorrectionWord_operator]
  simp only [sourceRadialCorrectionWords, List.map_cons, List.sum_cons,
    List.map_append, List.sum_append, List.map_map, Function.comp_def,
    sourceRadialDisplacementSum]
  have he :
      ((firstWordDescriptors as).map (sourceRadialEndpointCorrection Ω v t τ hτ a)).sum =
        ((firstWordDescriptors as).map (fun s =>
          sourceRadialWordOperator Ω v τ hτ (sourceRadialLeftCorrectionWord a s))).sum +
        ((firstWordDescriptors as).map (fun s =>
          sourceRadialWordOperator Ω v τ hτ (sourceRadialRightCorrectionWord a s))).sum +
        ((firstWordDescriptors as).map (sourceRadialEndpointDisplacement Ω v t τ hτ a)).sum := by
    generalize firstWordDescriptors as = ss
    induction ss with
    | nil => simp only [List.map_nil, List.sum_nil, add_zero]
    | cons s ss ih =>
      simp only [List.map_cons, List.sum_cons, sourceRadialEndpointCorrection_words, ih]
      abel
  rw [he]
  abel

theorem sourceRadialCorrectionWords_freeCoefficient (Ω : Opens (Point d))
    (a : SourceRadialLetter) (as w : List SourceRadialLetter)
    (hw : w ∈ sourceRadialCorrectionWords a as) :
    sourceRadialFreeCoefficient Ω w = sourceRadialFreeCoefficient Ω (a :: as) := by
  unfold sourceRadialFreeCoefficient
  have hk := sourceRadialCorrectionWords_kinds a as w hw
  have he := congrArg (List.map RadialKernelKind.freeScalar) hk
  simp only [List.map_map, Function.comp_def] at he
  rw [he]

end HighDimensionalNeumannPolya
