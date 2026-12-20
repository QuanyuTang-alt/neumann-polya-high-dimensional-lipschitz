module

public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Tactic.NoncommRing

/-!
Exact two-compression identities for genuine ring inverses.
The operators and scalar symbols have already been divided by the
spectral threshold. No adjoint relation between the two defects is used.
-/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

variable {A : Type*} [Ring A]

def relativeResolvent (T : A) : A := Ring.inverse (1 - T)

theorem relativeResolvent_mul (T : A) (hT : IsUnit (1 - T)) :
    relativeResolvent T * T = relativeResolvent T - 1 := by
  have h := Ring.inverse_mul_cancel (1 - T) hT
  change relativeResolvent T * (1 - T) = 1 at h
  rw [mul_sub, mul_one] at h
  calc
    _ = relativeResolvent T - (relativeResolvent T - relativeResolvent T * T) := by abel
    _ = _ := by rw [h]

theorem mul_relativeResolvent (T : A) (hT : IsUnit (1 - T)) :
    T * relativeResolvent T = relativeResolvent T - 1 := by
  have h := Ring.mul_inverse_cancel (1 - T) hT
  change (1 - T) * relativeResolvent T = 1 at h
  rw [sub_mul, one_mul] at h
  calc
    _ = relativeResolvent T - (relativeResolvent T - T * relativeResolvent T) := by abel
    _ = _ := by rw [h]

theorem relativeResolvent_left_intertwining (T b P : A)
    (hT : IsUnit (1 - T)) (hb : IsUnit (1 - b)) :
    relativeResolvent T * P =
      P * relativeResolvent b +
        relativeResolvent T * (T * P - P * b) * relativeResolvent b := by
  calc
    _ = relativeResolvent T * P * ((1 - b) * relativeResolvent b) := by
      simp only [relativeResolvent, Ring.mul_inverse_cancel _ hb, mul_one]
    _ = (relativeResolvent T * P - relativeResolvent T * P * b) *
        relativeResolvent b := by noncomm_ring
    _ = (P + (relativeResolvent T * T) * P - relativeResolvent T * P * b) *
        relativeResolvent b := by rw [relativeResolvent_mul T hT]; noncomm_ring
    _ = _ := by noncomm_ring

theorem relativeResolvent_right_intertwining (T b P : A)
    (hT : IsUnit (1 - T)) (hb : IsUnit (1 - b)) :
    P * relativeResolvent T =
      relativeResolvent b * P +
        relativeResolvent b * (P * T - b * P) * relativeResolvent T := by
  calc
    _ = (relativeResolvent b * (1 - b)) * P * relativeResolvent T := by
      simp only [relativeResolvent, Ring.inverse_mul_cancel _ hb, one_mul]
    _ = relativeResolvent b * (P * relativeResolvent T - b * P * relativeResolvent T) :=
      by noncomm_ring
    _ = relativeResolvent b * (P + P * (T * relativeResolvent T) -
        b * P * relativeResolvent T) := by rw [mul_relativeResolvent T hT]; noncomm_ring
    _ = _ := by noncomm_ring

theorem relativeResolvent_projection_compression (T b P : A)
    (hT : IsUnit (1 - T)) (hb : IsUnit (1 - b)) (hP : P * P = P) :
    P * relativeResolvent T * P - P * relativeResolvent b * P =
      relativeResolvent b * P * (T * P - P * b) * relativeResolvent b * P +
        relativeResolvent b * (P * T - b * P) * relativeResolvent T *
          (T * P - P * b) * relativeResolvent b * P := by
  let R := relativeResolvent T
  let H := relativeResolvent b
  have hRP : R * P = P * H + R * (T * P - P * b) * H :=
    relativeResolvent_left_intertwining T b P hT hb
  have hPR : P * R = H * P + H * (P * T - b * P) * R :=
    relativeResolvent_right_intertwining T b P hT hb
  change P * R * P - P * H * P = _
  calc
    _ = P * (R * P) * P - P * H * P := by simp only [mul_assoc, hP]
    _ = P * (P * H + R * (T * P - P * b) * H) * P - P * H * P := by rw [hRP]
    _ = (P * R) * (T * P - P * b) * H * P := by
      simp only [mul_add, add_mul, sub_mul, mul_assoc, ← mul_assoc P P H, hP]
      noncomm_ring
    _ = _ := by rw [hPR]; noncomm_ring

theorem relativeResolvent_complement_compression (T P : A)
    (hT : IsUnit (1 - T)) (hP : P * P = P) :
    let Q := 1 - P
    Q * relativeResolvent T * Q - Q =
      Q * T * Q + Q * T * relativeResolvent T * T * Q := by
  let Q := 1 - P
  have hQ : Q * Q = Q := by dsimp only [Q]; noncomm_ring [hP]
  have hR : relativeResolvent T = 1 + T + T * relativeResolvent T * T := by
    calc
      _ = 1 + T * relativeResolvent T := by rw [mul_relativeResolvent T hT]; abel
      _ = 1 + T * (1 + relativeResolvent T * T) := by
        rw [relativeResolvent_mul T hT]; noncomm_ring
      _ = _ := by noncomm_ring
  change Q * relativeResolvent T * Q - Q =
    Q * T * Q + Q * T * relativeResolvent T * T * Q
  calc
    _ = Q * (1 + T + T * relativeResolvent T * T) * Q - Q := by rw [← hR]
    _ = _ := by noncomm_ring [hQ]

end HighDimensionalNeumannPolya
