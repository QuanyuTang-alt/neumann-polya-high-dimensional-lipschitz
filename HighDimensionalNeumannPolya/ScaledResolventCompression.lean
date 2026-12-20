module

public import HighDimensionalNeumannPolya.WeightedResolventTrace

/-! The exact two-compression identities before spectral normalization. -/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem relativeResolvent_scaled_projection_compression
    (T ν P : H →L[ℂ] H) (α : ℂ)
    (hT : IsUnit (1 - α • T)) (hν : IsUnit (1 - α • ν)) (hP : P * P = P) :
    let R := relativeResolvent (α • T)
    let G := relativeResolvent (α • ν)
    P * R * P - P * G * P =
      α • (G * P * (T * P - P * ν) * G * P) +
        α ^ 2 • (G * (P * T - ν * P) * R * (T * P - P * ν) * G * P) := by
  have h := relativeResolvent_projection_compression (α • T) (α • ν) P hT hν hP
  simpa only [smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_smul, ← pow_two] using h

theorem relativeResolvent_scaled_complement_compression
    (T P : H →L[ℂ] H) (α : ℂ) (hT : IsUnit (1 - α • T)) (hP : P * P = P) :
    let R := relativeResolvent (α • T)
    let Q := 1 - P
    Q * R * Q - Q =
      α • (Q * T * Q) + α ^ 2 • (Q * T * R * T * Q) := by
  have h := relativeResolvent_complement_compression (α • T) P hT hP
  simpa only [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_two] using h

end HighDimensionalNeumannPolya
