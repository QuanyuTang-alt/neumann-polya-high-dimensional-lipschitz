module

public import HighDimensionalNeumannPolya.MarkedProjectionPathReduction

/-! Exact free products of the same finite marked paths used in reduction. -/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem markedProjectionPath_left_freeProduct
    (M : ℕ → H →L[ℂ] H) (us : List (ProjectionPathFactor H)) (k : ℕ)
    (hmerge : ∀ n, (hn : n < us.length) →
      M (k + n + 1) = match us[n] with
        | .letter u => u.operator * M (k + n)
        | .projection => M (k + n)) :
    projectionPathFreeProduct us.reverse * M k = M (k + us.length) := by
  induction us generalizing k with
  | nil => simp only [List.reverse_nil, projectionPathFreeProduct, one_mul,
      List.length_nil, Nat.add_zero]
  | cons u us ih =>
    have hstep := hmerge 0 (by simp only [List.length_cons]; omega)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hstep
    have ht : ∀ n, (hn : n < us.length) →
        M (k + 1 + n + 1) = match us[n] with
          | .letter v => v.operator * M (k + 1 + n)
          | .projection => M (k + 1 + n) := by
      intro n hn
      have h := hmerge (n + 1) (by simp only [List.length_cons]; omega)
      change M (k + (n + 1) + 1) = match us[n] with
        | .letter v => v.operator * M (k + (n + 1))
        | .projection => M (k + (n + 1)) at h
      simpa only [Nat.add_right_comm k 1 n, Nat.add_assoc] using h
    have he : k + (u :: us).length = k + 1 + us.length := by
      simp only [List.length_cons]; omega
    rw [List.reverse_cons, projectionPathFreeProduct_append, he]
    cases u with
    | letter u =>
      change M (k + 1) = u.operator * M k at hstep
      simp only [projectionPathFreeProduct, mul_one, mul_assoc, ← hstep]
      exact ih (k + 1) ht
    | projection =>
      change M (k + 1) = M k at hstep
      simp only [projectionPathFreeProduct, mul_one]
      rw [← hstep]
      exact ih (k + 1) ht

theorem markedProjectionPath_right_freeProduct
    (M : ℕ → H →L[ℂ] H) (us : List (ProjectionPathFactor H)) (k : ℕ)
    (hmerge : ∀ n, (hn : n < us.length) →
      M (k + n + 1) = match us[n] with
        | .letter u => M (k + n) * u.operator
        | .projection => M (k + n)) :
    M k * projectionPathFreeProduct us = M (k + us.length) := by
  induction us generalizing k with
  | nil => simp only [projectionPathFreeProduct, mul_one, List.length_nil, Nat.add_zero]
  | cons u us ih =>
    have hstep := hmerge 0 (by simp only [List.length_cons]; omega)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hstep
    have ht : ∀ n, (hn : n < us.length) →
        M (k + 1 + n + 1) = match us[n] with
          | .letter v => M (k + 1 + n) * v.operator
          | .projection => M (k + 1 + n) := by
      intro n hn
      have h := hmerge (n + 1) (by simp only [List.length_cons]; omega)
      change M (k + (n + 1) + 1) = match us[n] with
        | .letter v => M (k + (n + 1)) * v.operator
        | .projection => M (k + (n + 1)) at h
      simpa only [Nat.add_right_comm k 1 n, Nat.add_assoc] using h
    have he : k + (u :: us).length = k + 1 + us.length := by
      simp only [List.length_cons]; omega
    rw [he]
    cases u with
    | letter u =>
      change M (k + 1) = M k * u.operator at hstep
      rw [projectionPathFreeProduct, ← mul_assoc, ← hstep]
      exact ih (k + 1) ht
    | projection =>
      change M (k + 1) = M k at hstep
      rw [projectionPathFreeProduct, ← hstep]
      exact ih (k + 1) ht

end HighDimensionalNeumannPolya
