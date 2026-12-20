module

public import HighDimensionalNeumannPolya.PhysicalContinuedDenominators
public import HighDimensionalNeumannPolya.SignedBisectorDirection

/-!
The literal quadratic translation polynomial of the physical
denominator, its squared multiplier, and its signed imaginary part.
This keeps the real translation parameter and imaginary strip height
separate and retains the manuscript's factor D - u^2.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

def directionalQuadraticPolynomial (D b : ℝ) (z : ℂ) : ℂ :=
  (D : ℂ) + 2 * (b : ℂ) * z + z ^ 2

def directionalSquaredMultiplier (D b eig p : ℝ) (z : ℂ) : ℂ :=
  (eig : ℂ) * directionalQuadraticPolynomial D b z ^ 2 + (p : ℂ)

theorem directionalQuadraticPolynomial_real (D b s : ℝ) :
    directionalQuadraticPolynomial D b (s : ℂ) = (D + 2 * b * s + s ^ 2 : ℝ) := by
  simp [directionalQuadraticPolynomial]

theorem directionalSquaredMultiplier_real (D b eig p s : ℝ) :
    directionalSquaredMultiplier D b eig p (s : ℂ) =
      (eig * (D + 2 * b * s + s ^ 2) ^ 2 + p : ℝ) := by
  rw [directionalSquaredMultiplier, directionalQuadraticPolynomial_real]
  push_cast
  rfl

theorem directionalSquaredMultiplier_im (D b eig p s u : ℝ) :
    (directionalSquaredMultiplier D b eig p ((s : ℂ) + Complex.I * u)).im =
      4 * eig * u * (D + 2 * b * s + s ^ 2 - u ^ 2) * (b + s) := by
  simp [directionalSquaredMultiplier, directionalQuadraticPolynomial, pow_two,
    Complex.mul_re, Complex.mul_im]
  ring

theorem analyticAt_directionalSquaredMultiplier (D b eig p : ℝ) (z : ℂ) :
    AnalyticAt ℂ (directionalSquaredMultiplier D b eig p) z := by
  have hQ : AnalyticAt ℂ (directionalQuadraticPolynomial D b) z := by
    unfold directionalQuadraticPolynomial
    exact (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).add
      (analyticAt_id.pow 2)
  unfold directionalSquaredMultiplier
  exact (analyticAt_const.mul (hQ.pow 2)).add analyticAt_const

variable {d : ℕ}

theorem physicalFrozenD_add_direction (ε : ℝ≥0) (t : ℝ) (r y e : Point d)
    (he : ‖e‖ = 1) (s : ℝ) :
    physicalFrozenD ε t (r + s • e) y =
      physicalFrozenD ε t r y + 2 * s * ⟪e, y + r⟫_ℝ + s ^ 2 := by
  unfold physicalFrozenD
  rw [inner_add_right, real_inner_smul_right, norm_add_sq_real, norm_smul,
    Real.norm_eq_abs, he]
  simp only [mul_one, sq_abs, real_inner_smul_right, inner_add_right]
  rw [real_inner_comm e y, real_inner_comm e r]
  ring

def physicalDirectionalMultiplier (ε : ℝ≥0) (t eig p : ℝ) (r y e : Point d)
    (z : ℂ) : ℂ :=
  directionalSquaredMultiplier (physicalFrozenD ε t r y) ⟪e, y + r⟫_ℝ eig p z

theorem physicalDirectionalMultiplier_real (ε : ℝ≥0) (t eig p : ℝ)
    (r y e : Point d) (he : ‖e‖ = 1) (s : ℝ) :
    physicalDirectionalMultiplier ε t eig p r y e (s : ℂ) =
      (eig * physicalFrozenD ε t (r + s • e) y ^ 2 + p : ℝ) := by
  rw [physicalDirectionalMultiplier, directionalSquaredMultiplier_real,
    physicalFrozenD_add_direction ε t r y e he s]
  congr 1
  ring

theorem physicalDirectionalMultiplier_im (ε : ℝ≥0) (t eig p : ℝ)
    (r y e : Point d) (he : ‖e‖ = 1) (s u : ℝ) :
    (physicalDirectionalMultiplier ε t eig p r y e ((s : ℂ) + Complex.I * u)).im =
      4 * eig * u * (physicalFrozenD ε t (r + s • e) y - u ^ 2) *
        ⟪e, y + (r + s • e)⟫_ℝ := by
  rw [physicalDirectionalMultiplier, directionalSquaredMultiplier_im,
    physicalFrozenD_add_direction ε t r y e he s]
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
  ring

theorem squaredMultiplier_signed_lower {D b eig eig₀ t₀ h u σ : ℝ}
    (heig₀ : 0 ≤ eig₀) (heig : eig₀ ≤ eig) (ht₀ : 0 ≤ t₀)
    (hD : t₀ ≤ D) (hu : 0 ≤ u) (hu2 : u ^ 2 ≤ t₀ / 2)
    (hh : 0 ≤ h) (hb : h ≤ σ * b) :
    (2 * eig₀ * t₀ * h) * u ≤ σ * (4 * eig * u * (D - u ^ 2) * b) := by
  have hDa : t₀ / 2 ≤ D - u ^ 2 := by linarith
  have heign : 0 ≤ eig := heig₀.trans heig
  have hfactor : 2 * eig₀ * t₀ ≤ 4 * eig * (D - u ^ 2) := by
    have hm := mul_le_mul heig hDa (by positivity : 0 ≤ t₀ / 2) heign
    nlinarith only [hm]
  have hm := mul_le_mul
    (mul_le_mul_of_nonneg_right hfactor hu) hb hh
    (mul_nonneg (mul_nonneg (by positivity) (by linarith only [hDa, ht₀])) hu)
  nlinarith only [hm]

theorem physicalDirectionalMultiplier_signed_lower (ε : ℝ≥0) (t eig p : ℝ)
    (r y e : Point d) (he : ‖e‖ = 1) (s u σ eig₀ t₀ h : ℝ)
    (heig₀ : 0 ≤ eig₀) (heig : eig₀ ≤ eig) (ht₀ : 0 ≤ t₀)
    (hD : t₀ ≤ physicalFrozenD ε t (r + s • e) y)
    (hu : 0 ≤ u) (hu2 : u ^ 2 ≤ t₀ / 2) (hh : 0 ≤ h)
    (hb : h ≤ σ * ⟪e, y + (r + s • e)⟫_ℝ) :
    (2 * eig₀ * t₀ * h) * u ≤
      σ * (physicalDirectionalMultiplier ε t eig p r y e
        ((s : ℂ) + Complex.I * u)).im := by
  rw [physicalDirectionalMultiplier_im ε t eig p r y e he s u]
  exact squaredMultiplier_signed_lower heig₀ heig ht₀ hD hu hu2 hh hb

end HighDimensionalNeumannPolya
