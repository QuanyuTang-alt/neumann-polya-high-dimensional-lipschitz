module

public import HighDimensionalNeumannPolya.SourceRadialCorrectionWords

/-!
The free transport correction is exactly the finite sum of free
integrals of the same radial correction words, at the same momentum.
Finite integration and preservation of the free kernel coefficients
are proved explicitly.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem CompactRadialProfile.timesArgument_symbol (u : CompactRadialProfile)
    (v : ℝ) (ξ : Point d) :
    (u.timesArgument.symbol v).symbol ξ =
      (shellX d v ξ : ℂ) * (u.symbol v).symbol ξ := by
  change (↑(shellX d v ξ * u.profile (shellX d v ξ)) : ℂ) =
    (shellX d v ξ : ℂ) * (u.profile (shellX d v ξ) : ℂ)
  exact Complex.ofReal_mul _ _

theorem scalarRadialShiftVariation_descriptors (v : ℝ)
    (as : List SourceRadialLetter) (ξ : Point d) :
    scalarRadialShiftVariation v as ξ =
      ((firstWordDescriptors as).map (FirstWordDescriptor.insertion
        (fun a => (a.weight.symbol v).symbol ξ)
        (fun a => (a.weight.derivative.symbol v).symbol ξ))).sum := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [scalarRadialShiftVariation, firstWordDescriptors,
      List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
      FirstWordDescriptor.insertion_prepend]
    rw [ih]
    congr 1
    · simp only [FirstWordDescriptor.insertion, List.map_nil, List.prod_nil, one_mul,
        scalarRadialWord]
    · simpa only [mul_one, List.map_map, Function.comp_def]
        using (finiteWord_sum_sandwich ((a.weight.symbol v).symbol ξ) 1
          ((firstWordDescriptors as).map (FirstWordDescriptor.insertion
            (fun a => (a.weight.symbol v).symbol ξ)
            (fun a => (a.weight.derivative.symbol v).symbol ξ)))).symm

theorem scalarRadialFirstCorrectionWord (v : ℝ) (a : SourceRadialLetter)
    (as : List SourceRadialLetter) (ξ : Point d) :
    scalarRadialWord v (sourceRadialFirstCorrectionWord a as) ξ =
      (shellX d v ξ : ℂ) * (a.weight.derivative.symbol v).symbol ξ *
        scalarRadialWord v as ξ := by
  simp only [sourceRadialFirstCorrectionWord, scalarRadialWord, List.map_cons,
    List.prod_cons, SourceRadialLetter.timesArgument, SourceRadialLetter.derivative,
    CompactRadialProfile.timesArgument_symbol, mul_assoc]

theorem scalarRadialLeftCorrectionWord (v : ℝ) (a : SourceRadialLetter)
    (s : FirstWordDescriptor SourceRadialLetter) (ξ : Point d) :
    scalarRadialWord v (sourceRadialLeftCorrectionWord a s) ξ =
      (shellX d v ξ : ℂ) * (a.weight.symbol v).symbol ξ *
        s.insertion (fun b => (b.weight.symbol v).symbol ξ)
          (fun b => (b.weight.derivative.symbol v).symbol ξ) := by
  simp only [sourceRadialLeftCorrectionWord, scalarRadialWord, List.map_cons,
    List.map_append, List.prod_append, List.prod_cons, SourceRadialLetter.timesArgument,
    SourceRadialLetter.derivative, CompactRadialProfile.timesArgument_symbol,
    FirstWordDescriptor.insertion, mul_assoc]

theorem scalarRadialRightCorrectionWord (v : ℝ) (a : SourceRadialLetter)
    (s : FirstWordDescriptor SourceRadialLetter) (ξ : Point d) :
    scalarRadialWord v (sourceRadialRightCorrectionWord a s) ξ =
      (shellX d v ξ : ℂ) * (a.weight.symbol v).symbol ξ *
        s.insertion (fun b => (b.weight.symbol v).symbol ξ)
          (fun b => (b.weight.derivative.symbol v).symbol ξ) := by
  simp only [sourceRadialRightCorrectionWord, scalarRadialWord, List.map_cons,
    List.map_append, List.prod_append, List.prod_cons, SourceRadialLetter.timesArgument,
    SourceRadialLetter.derivative, CompactRadialProfile.timesArgument_symbol,
    FirstWordDescriptor.insertion]
  ring

theorem scalarRadialCorrectionWords_sum (v : ℝ) (a : SourceRadialLetter)
    (as : List SourceRadialLetter) (ξ : Point d) :
    ((sourceRadialCorrectionWords a as).map (fun w => scalarRadialWord v w ξ)).sum =
      2 * (shellX d v ξ : ℂ) * scalarRadialShiftVariation v (a :: as) ξ := by
  simp only [sourceRadialCorrectionWords, List.map_cons, List.sum_cons,
    List.map_append, List.sum_append, List.map_map, Function.comp_def,
    scalarRadialFirstCorrectionWord, scalarRadialLeftCorrectionWord,
    scalarRadialRightCorrectionWord]
  have hs :
      ((firstWordDescriptors as).map (fun s =>
        (shellX d v ξ : ℂ) * (a.weight.symbol v).symbol ξ *
          s.insertion (fun b => (b.weight.symbol v).symbol ξ)
            (fun b => (b.weight.derivative.symbol v).symbol ξ))).sum =
      (shellX d v ξ : ℂ) * (a.weight.symbol v).symbol ξ *
        scalarRadialShiftVariation v as ξ := by
    rw [scalarRadialShiftVariation_descriptors]
    simpa only [mul_one, List.map_map, Function.comp_def] using
      finiteWord_sum_sandwich ((shellX d v ξ : ℂ) * (a.weight.symbol v).symbol ξ) 1
        ((firstWordDescriptors as).map (FirstWordDescriptor.insertion
          (fun b => (b.weight.symbol v).symbol ξ)
          (fun b => (b.weight.derivative.symbol v).symbol ξ)))
  rw [hs, scalarRadialShiftVariation]
  ring

theorem scalarRadialWord_integrable (v : ℝ) (as : List SourceRadialLetter)
    (hne : as ≠ []) : Integrable (scalarRadialWord (d := d) v as) volume := by
  cases as with
  | nil => exact (hne rfl).elim
  | cons a as =>
    have hc : HasCompactSupport (scalarRadialWord (d := d) v (a :: as)) := by
      change HasCompactSupport (fun ξ : Point d =>
        (a.weight.symbol v).symbol ξ * scalarRadialWord v as ξ)
      exact (a.weight.momentumFunction_compact v).mul_right
    exact (scalarRadialWord_smooth v (a :: as)).continuous.integrable_of_hasCompactSupport hc

theorem scalarRadialWords_integral_sum (v : ℝ) (ws : List (List SourceRadialLetter))
    (hne : ∀ w ∈ ws, w ≠ []) :
    Integrable (fun ξ : Point d => (ws.map (fun w => scalarRadialWord v w ξ)).sum) volume ∧
      (∫ ξ : Point d, (ws.map (fun w => scalarRadialWord v w ξ)).sum) =
        (ws.map (fun w => ∫ ξ : Point d, scalarRadialWord v w ξ)).sum := by
  induction ws with
  | nil => exact ⟨integrable_zero _ _ _, by simp⟩
  | cons w ws ih =>
    have hw := scalarRadialWord_integrable (d := d) v w (hne w List.mem_cons_self)
    have ht := ih (fun q hq => hne q (List.mem_cons_of_mem w hq))
    refine ⟨hw.add ht.1, ?_⟩
    simp only [List.map_cons, List.sum_cons]
    rw [integral_add hw ht.1, ht.2]

def sourceRadialFreeWordTrace (Ω : Opens (Point d)) (v : ℝ)
    (as : List SourceRadialLetter) : ℂ :=
  sourceRadialFreeCoefficient Ω as * ∫ ξ : Point d, scalarRadialWord v as ξ

theorem sourceRadialFreeWordTrace_cons (Ω : Opens (Point d)) (v : ℝ)
    (a : SourceRadialLetter) (as : List SourceRadialLetter) :
    sourceRadialFreeWordTrace Ω v (a :: as) = sourceRadialFreeTrace Ω v a as := rfl

theorem sourceRadialFreeTransportCorrection_words (Ω : Opens (Point d)) (v : ℝ)
    (a : SourceRadialLetter) (as : List SourceRadialLetter) :
    sourceRadialFreeTransportCorrection Ω v a as =
      ((sourceRadialCorrectionWords a as).map (sourceRadialFreeWordTrace Ω v)).sum := by
  have hn : ∀ w ∈ sourceRadialCorrectionWords a as, w ≠ [] := by
    intro w hw he
    have h := sourceRadialCorrectionWords_length a as w hw
    rw [he] at h
    simp only [List.length_nil, List.length_cons] at h
    omega
  have hi := (scalarRadialWords_integral_sum (d := d) v
    (sourceRadialCorrectionWords a as) hn).2
  simp_rw [scalarRadialCorrectionWords_sum, mul_assoc] at hi
  rw [integral_const_mul] at hi
  have he :
      ((sourceRadialCorrectionWords a as).map (sourceRadialFreeWordTrace Ω v)).sum =
        sourceRadialFreeCoefficient Ω (a :: as) *
          ((sourceRadialCorrectionWords a as).map
            (fun w => ∫ ξ : Point d, scalarRadialWord v w ξ)).sum := by
    have hm :
        (sourceRadialCorrectionWords a as).map (sourceRadialFreeWordTrace Ω v) =
          (sourceRadialCorrectionWords a as).map (fun w =>
            sourceRadialFreeCoefficient Ω (a :: as) *
              ∫ ξ : Point d, scalarRadialWord v w ξ) := by
      apply List.map_congr_left
      intro w hw
      rw [sourceRadialFreeWordTrace, sourceRadialCorrectionWords_freeCoefficient Ω a as w hw]
    rw [hm]
    simpa only [mul_one, List.map_map, Function.comp_def] using
      finiteWord_sum_sandwich (sourceRadialFreeCoefficient Ω (a :: as)) 1
        ((sourceRadialCorrectionWords a as).map
          (fun w => ∫ ξ : Point d, scalarRadialWord v w ξ))
  rw [he, ← hi]
  unfold sourceRadialFreeTransportCorrection
  ring

end HighDimensionalNeumannPolya
