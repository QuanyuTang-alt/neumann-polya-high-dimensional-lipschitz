module

public import HighDimensionalNeumannPolya.SignedSourceFiniteEstimates
public import HighDimensionalNeumannPolya.WeightedResolventCorrection

/-!
The complete source finite products control the actual uncompressed
weighted correction. Only the two required columns are extracted from
the proved finite sum; no nonreal adjoint relation is used.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem sourceFiniteProductEstimates_weighted_correction
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    {τ : ℝ≥0} (hτ : 0 < τ) {ε : ℝ≥0} {t : ℝ}
    (a x h f v : SupportedComplexSourceFactor ε t d) {B K : ℝ} (hK : 0 ≤ K)
    (he : SourceFiniteProductEstimates Ω hfinite hτ a x h f v B) (α : ℂ)
    (hT : IsUnit (1 - α • sourceThreeWeightNumerator Ω hτ a x h))
    (hν : IsUnit (1 - α • threeWeightReference (a.symbol.operator volume)
      (x.symbol.operator volume) (h.symbol.operator volume)))
    (hG : relativeResolvent (α • threeWeightReference (a.symbol.operator volume)
      (x.symbol.operator volume) (h.symbol.operator volume)) = 1 + v.symbol.operator volume)
    (hF : IsUnit (1 + f.symbol.operator volume))
    (hFi : ‖Ring.inverse (1 + f.symbol.operator volume)‖ ≤ 1)
    (hR : ‖Ring.inverse (1 + f.symbol.operator volume) *
      relativeResolvent (α • sourceThreeWeightNumerator Ω hτ a x h) *
        Ring.inverse (1 + f.symbol.operator volume)‖ ≤ K) :
    let F := 1 + f.symbol.operator volume
    let D := Ring.inverse F * (relativeResolvent (α • sourceThreeWeightNumerator Ω hτ a x h) -
      1 - positionProjection Ω * v.symbol.operator volume) * Ring.inverse F
    IsHilbertSchmidt D ∧ hilbertSchmidtNorm D ≤
      2 * ‖α‖ * K * B * Real.sqrt (relativeHeatMass Ω hfinite) := by
  let P := positionProjection Ω
  let T := sourceThreeWeightNumerator Ω hτ a x h
  let ν := threeWeightReference (a.symbol.operator volume)
    (x.symbol.operator volume) (h.symbol.operator volume)
  let F := 1 + f.symbol.operator volume
  let G := relativeResolvent (α • ν)
  let A := F * (T * P - P * ν) * G
  let C := F * T * (1 - P)
  have hone : ContinuousLinearMap.id ℂ (FreeL2 d) = (1 : FreeL2 d →L[ℂ] FreeL2 d) := by
    ext u
    rfl
  have hA : IsHilbertSchmidt A := by
    simpa only [A, F, T, P, ν, G, sourceFiniteHSProducts, hG, Matrix.cons_val] using
      he.hilbertSchmidt 0
  have hC : IsHilbertSchmidt C := by
    simpa only [C, F, T, P, sourceFiniteHSProducts, positionComplement, Matrix.cons_val, hone] using
      he.hilbertSchmidt 2
  have hi (i : Fin 4) : hilbertSchmidtNorm (sourceFiniteHSProducts Ω hτ a x h f v i) ≤
      B * Real.sqrt (relativeHeatMass Ω hfinite) :=
    (Finset.single_le_sum (fun i _ => hilbertSchmidtNorm_nonneg _)
      (Finset.mem_univ i)).trans he.hilbertSchmidt_sum
  have hAb : hilbertSchmidtNorm A ≤ B * Real.sqrt (relativeHeatMass Ω hfinite) := by
    simpa only [A, F, T, P, ν, G, sourceFiniteHSProducts, hG, Matrix.cons_val] using hi 0
  have hCb : hilbertSchmidtNorm C ≤ B * Real.sqrt (relativeHeatMass Ω hfinite) := by
    simpa only [C, F, T, P, sourceFiniteHSProducts, positionComplement, Matrix.cons_val, hone] using hi 2
  have hsum := add_le_add hAb hCb
  have hsum0 : 0 ≤ hilbertSchmidtNorm A + hilbertSchmidtNorm C :=
    add_nonneg (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _)
  obtain ⟨hD, hDb⟩ := relativeResolvent_weighted_correction_hilbertSchmidt T ν P F α
    hT hν hF hA hC
  change G = 1 + v.symbol.operator volume at hG
  have hgsub : G - 1 = v.symbol.operator volume := by rw [hG, add_sub_cancel_left]
  change IsHilbertSchmidt (Ring.inverse F *
    (relativeResolvent (α • T) - 1 - P * (G - 1)) * Ring.inverse F) at hD
  change hilbertSchmidtNorm (Ring.inverse F *
    (relativeResolvent (α • T) - 1 - P * (G - 1)) * Ring.inverse F) ≤
      ‖α‖ * ‖Ring.inverse F * relativeResolvent (α • T) * Ring.inverse F‖ *
        ‖Ring.inverse F‖ * (hilbertSchmidtNorm A + hilbertSchmidtNorm C) at hDb
  rw [hgsub] at hD hDb
  refine ⟨hD, hDb.trans ?_⟩
  calc
    _ ≤ ‖α‖ * K * 1 * (hilbertSchmidtNorm A + hilbertSchmidtNorm C) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hR (norm_nonneg α)) hFi
          (norm_nonneg _) (mul_nonneg (norm_nonneg α) hK)) hsum0
    _ ≤ ‖α‖ * K * 1 * (B * Real.sqrt (relativeHeatMass Ω hfinite) +
        B * Real.sqrt (relativeHeatMass Ω hfinite)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

end HighDimensionalNeumannPolya
