module

public import HighDimensionalNeumannPolya.RadialDensity
public import HighDimensionalNeumannPolya.FrozenSymbols

/-!
An exact change of variables for the Euclidean energy shell.
The integral is over the genuine Euclidean volume measure; the
physical Fourier momentum is `2π ξ`.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

theorem integral_sub_left_Ioi_zero (a : ℝ) (f : ℝ → ℝ) :
    (∫ u in Ioi (0 : ℝ), f (a - u)) = ∫ x in Iio a, f x := by
  have h := integral_sub_left_eq_self ((Iio a).indicator f) volume a
  rw [integral_indicator measurableSet_Iio] at h
  rw [← integral_indicator measurableSet_Ioi]
  calc
    _ = ∫ u, (Iio a).indicator f (a - u) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun u => by
        change (Ioi (0 : ℝ)).indicator (fun u => f (a - u)) u =
          (Iio a).indicator f (a - u)
        by_cases hu : 0 < u
        · rw [indicator_of_mem hu, indicator_of_mem (show a - u < a by linarith only [hu])]
        · rw [indicator_of_notMem hu,
            indicator_of_notMem (show ¬ a - u < a by linarith only [hu])]
    _ = _ := h

theorem radialPower_identity (hd : 0 < d) {r : ℝ} (hr : 0 < r) :
    r ^ (d - 1) = r * (r ^ 2) ^ ((d : ℝ) / 2 - 1) := by
  calc
    _ = r ^ ((d - 1 : ℕ) : ℝ) := (Real.rpow_natCast r (d - 1)).symm
    _ = r ^ (1 + 2 * ((d : ℝ) / 2 - 1)) := by
      congr 1
      rw [Nat.cast_sub hd, Nat.cast_one]
      ring
    _ = _ := by
      rw [Real.rpow_add hr, Real.rpow_one, Real.rpow_mul hr.le, Real.rpow_two]

theorem integral_radialX (hd : 0 < d) (a : ℝ) (f : ℝ → ℝ) :
    (∫ ξ : Point d, f (a - ‖ξ‖ ^ 2)) =
      ((d : ℝ) / 2 * omega d) *
        ∫ x in Iio a, (a - x) ^ ((d : ℝ) / 2 - 1) * f x := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hrad := integral_fun_norm_addHaar (volume : Measure (Point d))
    (fun r => f (a - r ^ 2))
  have hdim : Module.finrank ℝ (Point d) = d := by
    exact finrank_euclideanSpace_fin
  simp only [hdim, nsmul_eq_mul, smul_eq_mul] at hrad
  rw [← mul_assoc] at hrad
  change (∫ ξ : Point d, f (a - ‖ξ‖ ^ 2)) =
    ((d : ℝ) * omega d) * (∫ r in Ioi (0 : ℝ), r ^ (d - 1) * f (a - r ^ 2)) at hrad
  have hsub := integral_comp_rpow_Ioi_of_pos
    (g := fun u => u ^ ((d : ℝ) / 2 - 1) * f (a - u))
    (by norm_num : (0 : ℝ) < 2)
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
    smul_eq_mul, Real.rpow_two] at hsub
  have heq : (∫ r in Ioi (0 : ℝ),
      (2 * r) * ((r ^ 2) ^ ((d : ℝ) / 2 - 1) * f (a - r ^ 2))) =
      2 * ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * f (a - r ^ 2) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [radialPower_identity hd hr]
    ring
  rw [heq] at hsub
  have haff := integral_sub_left_Ioi_zero a
    (fun x => (a - x) ^ ((d : ℝ) / 2 - 1) * f x)
  simp only [sub_sub_cancel] at haff
  rw [hrad, ← haff, ← hsub]
  ring

def shellX (d : ℕ) (t : ℝ) (ξ : Point d) : ℝ :=
  (d : ℝ) / 2 + t - ‖ComplexNeumann.physicalMomentum ξ‖ ^ 2

theorem integral_shellX (hd : 0 < d) (t : ℝ) (f : ℝ → ℝ) :
    (∫ ξ : Point d, f (shellX d t ξ)) =
      ((2 * Real.pi) ^ d)⁻¹ * ((d : ℝ) / 2 * omega d) *
        ∫ x in Iio ((d : ℝ) / 2 + t),
          ((d : ℝ) / 2 + t - x) ^ ((d : ℝ) / 2 - 1) * f x := by
  have hscale := Measure.integral_comp_smul (volume : Measure (Point d))
    (fun ξ => f ((d : ℝ) / 2 + t - ‖ξ‖ ^ 2)) (2 * Real.pi)
  have hdim : Module.finrank ℝ (Point d) = d := by
    exact finrank_euclideanSpace_fin
  rw [hdim, abs_of_nonneg (by positivity), smul_eq_mul,
    integral_radialX hd] at hscale
  change (∫ ξ : Point d, f (shellX d t ξ)) = _ at hscale
  exact hscale.trans (by ring)

theorem integral_radialDensity_mul {p : ℝ} (hp : 0 < p) (t : ℝ) (f : ℝ → ℝ) :
    (∫ x, radialDensity p t x * f x) =
      (∫ x in Iio (p + t), (p + t - x) ^ (p - 1) * f x) / p ^ (p - 1) := by
  rw [← integral_div]
  have heq : (fun x => radialDensity p t x * f x) =
      (Iio (p + t)).indicator
        (fun x => ((p + t - x) ^ (p - 1) * f x) / p ^ (p - 1)) := by
    funext x
    by_cases hx : x < p + t
    · rw [radialDensity, indicator_of_mem hx, indicator_of_mem hx]
      have hb : 0 ≤ p + t - x := by linarith only [hx]
      rw [show 1 + (t - x) / p = (p + t - x) / p by field_simp; ring,
        Real.div_rpow hb hp.le]
      ring
    · rw [radialDensity, indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
  rw [heq, integral_indicator measurableSet_Iio]

theorem weyl_halfDimension (d : ℕ) :
    weyl d 1 ((d : ℝ) / 2) =
      ((2 * Real.pi) ^ d)⁻¹ * omega d * ((d : ℝ) / 2) ^ ((d : ℝ) / 2) := by
  have hden : (4 * Real.pi ^ 2) ^ ((d : ℝ) / 2) = (2 * Real.pi) ^ d := by
    rw [show 4 * Real.pi ^ 2 = (2 * Real.pi) ^ 2 by ring,
      ← Real.rpow_natCast (2 * Real.pi) 2,
      ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
      show (2 : ℝ) * ((d : ℝ) / 2) = d by ring, Real.rpow_natCast]
  rw [weyl, mul_one, Real.div_rpow (by positivity) (by positivity), hden]
  ring

theorem integral_shellX_normalized (hd : 0 < d) (t : ℝ) (f : ℝ → ℝ) :
    (∫ ξ : Point d, f (shellX d t ξ)) / weyl d 1 ((d : ℝ) / 2) =
      ∫ x, radialDensity ((d : ℝ) / 2) t x * f x := by
  have hp : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  have hw : omega d ≠ 0 := (omega_pos d).ne'
  have hpi : (2 * Real.pi) ^ d ≠ 0 := by positivity
  have hpow : ((d : ℝ) / 2) ^ ((d : ℝ) / 2 - 1) ≠ 0 :=
    (Real.rpow_pos_of_pos hp _).ne'
  have heq : ((d : ℝ) / 2) ^ ((d : ℝ) / 2) =
      ((d : ℝ) / 2) * ((d : ℝ) / 2) ^ ((d : ℝ) / 2 - 1) := by
    calc
      _ = ((d : ℝ) / 2) ^ (1 + ((d : ℝ) / 2 - 1)) := by
        congr 1
        ring
      _ = _ := by rw [Real.rpow_add hp, Real.rpow_one]
  rw [integral_shellX hd, weyl_halfDimension d,
    integral_radialDensity_mul hp, heq]
  field_simp

end HighDimensionalNeumannPolya
