module

public import HighDimensionalNeumannPolya.WeightedResolventTrace
public import HighDimensionalNeumannPolya.OperatorNormTriangles
public import HighDimensionalNeumannPolya.HilbertSchmidtPolynomial

/-!
The uncompressed relative-resolvent correction used in the spatial
cutoff argument. Its two-sided weighted Hilbert--Schmidt bound uses
exact inverses and the two actual input columns, without an adjoint
identification for nonreal parameters.
-/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

omit [CompleteSpace H] in
theorem relativeResolvent_sub_eq (A B : H →L[ℂ] H)
    (hA : IsUnit (1 - A)) (hB : IsUnit (1 - B)) :
    relativeResolvent A - relativeResolvent B =
      relativeResolvent A * (A - B) * relativeResolvent B := by
  have hleft : relativeResolvent A * (1 - A) = 1 := Ring.inverse_mul_cancel _ hA
  have hright : (1 - B) * relativeResolvent B = 1 := Ring.mul_inverse_cancel _ hB
  calc
    _ = relativeResolvent A * ((1 - B) * relativeResolvent B) -
        (relativeResolvent A * (1 - A)) * relativeResolvent B := by
      rw [hleft, hright, mul_one, one_mul]
    _ = relativeResolvent A * ((1 - B) - (1 - A)) * relativeResolvent B := by noncomm_ring
    _ = _ := by congr 2; noncomm_ring

omit [CompleteSpace H] in
theorem relativeResolvent_interpolation_sub_eq (T U : H →L[ℂ] H) (α β : ℂ)
    (hθ : IsUnit (1 - α • (T + β • U))) (hT : IsUnit (1 - α • T)) :
    relativeResolvent (α • (T + β • U)) - relativeResolvent (α • T) =
      (α * β) • (relativeResolvent (α • (T + β • U)) * U * relativeResolvent (α • T)) := by
  rw [relativeResolvent_sub_eq _ _ hθ hT]
  simp only [smul_add, add_sub_cancel_left, smul_smul, mul_smul_comm, smul_mul_assoc]

omit [CompleteSpace H] in
theorem relativeResolvent_uncompressed_correction
    (T ν P : H →L[ℂ] H) (α : ℂ)
    (hT : IsUnit (1 - α • T)) (hν : IsUnit (1 - α • ν)) :
    let R := relativeResolvent (α • T)
    let G := relativeResolvent (α • ν)
    R - 1 - P * (G - 1) =
      α • (R * ((T * P - P * ν) * G + T * (1 - P))) := by
  let R := relativeResolvent (α • T)
  let G := relativeResolvent (α • ν)
  have hRP := relativeResolvent_left_intertwining (α • T) (α • ν) P hT hν
  simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub] at hRP
  change R * P = P * G + α • (R * (T * P - P * ν) * G) at hRP
  have hdef : R * P - P * G = α • (R * (T * P - P * ν) * G) := by
    rw [hRP]
    abel
  have hm := relativeResolvent_mul (α • T) hT
  change R * (α • T) = R - 1 at hm
  dsimp only
  calc
    _ = (R * P - P * G) + (R - 1) * (1 - P) := by noncomm_ring
    _ = α • (R * (T * P - P * ν) * G) + R * (α • T) * (1 - P) := by rw [hdef, hm]
    _ = _ := by
      simp only [mul_add, mul_assoc, smul_add, smul_mul_assoc, mul_smul_comm]
      rfl

omit [CompleteSpace H] in
theorem relativeResolvent_weighted_correction_eq
    (T ν P F : H →L[ℂ] H) (α : ℂ)
    (hT : IsUnit (1 - α • T)) (hν : IsUnit (1 - α • ν)) (hF : IsUnit F) :
    let R := relativeResolvent (α • T)
    let G := relativeResolvent (α • ν)
    Ring.inverse F * (R - 1 - P * (G - 1)) * Ring.inverse F =
      α • ((Ring.inverse F * R * Ring.inverse F) *
        ((F * (T * P - P * ν) * G + F * T * (1 - P)) * Ring.inverse F)) := by
  dsimp only
  rw [relativeResolvent_uncompressed_correction T ν P α hT hν]
  simp only [mul_smul_comm, smul_mul_assoc]
  congr 1
  calc
    _ = (Ring.inverse F * relativeResolvent (α • T)) * (Ring.inverse F * F) *
        (((T * P - P * ν) * relativeResolvent (α • ν) + T * (1 - P)) *
          Ring.inverse F) := by
      rw [Ring.inverse_mul_cancel F hF, mul_one]
      simp only [mul_assoc]
    _ = _ := by noncomm_ring

theorem relativeResolvent_weighted_correction_hilbertSchmidt
    (T ν P F : H →L[ℂ] H) (α : ℂ)
    (hT : IsUnit (1 - α • T)) (hν : IsUnit (1 - α • ν)) (hF : IsUnit F)
    (h₁ : IsHilbertSchmidt (F * (T * P - P * ν) * relativeResolvent (α • ν)))
    (h₂ : IsHilbertSchmidt (F * T * (1 - P))) :
    let R := relativeResolvent (α • T)
    let G := relativeResolvent (α • ν)
    let D := Ring.inverse F * (R - 1 - P * (G - 1)) * Ring.inverse F
    IsHilbertSchmidt D ∧ hilbertSchmidtNorm D ≤
      ‖α‖ * ‖Ring.inverse F * R * Ring.inverse F‖ * ‖Ring.inverse F‖ *
        (hilbertSchmidtNorm (F * (T * P - P * ν) * G) +
          hilbertSchmidtNorm (F * T * (1 - P))) := by
  let A := F * (T * P - P * ν) * relativeResolvent (α • ν)
  let B := F * T * (1 - P)
  let S := Ring.inverse F * relativeResolvent (α • T) * Ring.inverse F
  have hab : IsHilbertSchmidt (A + B) := h₁.add h₂
  have hc : IsHilbertSchmidt ((A + B) * Ring.inverse F) := hab.comp_right _
  have hs : IsHilbertSchmidt (S * ((A + B) * Ring.inverse F)) := hc.comp_left _
  dsimp only
  rw [relativeResolvent_weighted_correction_eq T ν P F α hT hν hF]
  refine ⟨hs.smul α, ?_⟩
  rw [hilbertSchmidtNorm_smul_finite hs]
  calc
    _ ≤ ‖α‖ * (‖S‖ * hilbertSchmidtNorm ((A + B) * Ring.inverse F)) := by
      exact mul_le_mul_of_nonneg_left (hilbertSchmidtNorm_comp_left_le hc S) (norm_nonneg _)
    _ ≤ ‖α‖ * (‖S‖ * (‖Ring.inverse F‖ * hilbertSchmidtNorm (A + B))) := by
      gcongr
      exact hilbertSchmidtNorm_comp_right_le hab _
    _ ≤ ‖α‖ * (‖S‖ * (‖Ring.inverse F‖ *
        (hilbertSchmidtNorm A + hilbertSchmidtNorm B))) := by
      gcongr
      exact hilbertSchmidtNorm_add_le h₁ h₂
    _ = _ := by ring

end HighDimensionalNeumannPolya
