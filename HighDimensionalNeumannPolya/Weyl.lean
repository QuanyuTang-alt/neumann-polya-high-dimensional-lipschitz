module

public import NeumannProduct.Geometry
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
The Euclidean unit-ball volume and the Weyl energy scale, with the
normalization used in the manuscript.
-/

@[expose] public noncomputable section

open MeasureTheory Set Real
open scoped ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct

/-- The volume of the Euclidean unit ball. -/
def omega (d : ℕ) : ℝ :=
  (volume (Metric.ball (0 : Point d) 1)).toReal

theorem omega_pos (d : ℕ) : 0 < omega d := by
  exact ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos volume
      ⟨0, Metric.mem_ball_self (by norm_num)⟩).ne'
    measure_ball_lt_top.ne

theorem omega_eq_gamma {d : ℕ} (hd : 0 < d) :
    omega d = Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [omega, EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal_eq_iff]
  positivity

/-- Finite-domain volume, in real units. Its positivity and finiteness
are hypotheses of the source-facing results. -/
def domainVolume {d : ℕ} (Ω : Set (Point d)) : ℝ :=
  (volume Ω).toReal

theorem domainVolume_pos {d : ℕ} {Ω : Set (Point d)}
    (hpos : 0 < volume Ω) (hfinite : volume Ω < ∞) :
    0 < domainVolume Ω :=
  ENNReal.toReal_pos hpos.ne' hfinite.ne

/-- The Weyl counting term in unit-ball normalization. -/
def weyl (d : ℕ) (V E : ℝ) : ℝ :=
  omega d * V * (E / (4 * Real.pi ^ 2)) ^ ((d : ℝ) / 2)

theorem weyl_eq_gamma {d : ℕ} (hd : 0 < d) {V E : ℝ} (hE : 0 < E) :
    weyl d V E =
      V * E ^ ((d : ℝ) / 2) /
        ((4 * Real.pi) ^ ((d : ℝ) / 2) * Real.Gamma (1 + (d : ℝ) / 2)) := by
  have hπ : 0 < Real.pi := Real.pi_pos
  have hΓ : Real.Gamma ((d : ℝ) / 2 + 1) ≠ 0 := by
    exact (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h4π : (4 * Real.pi) ^ ((d : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hπpow : Real.pi ^ ((d : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hπ _).ne'
  have hsqrt : Real.sqrt Real.pi ^ d = Real.pi ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hπ.le]
    congr 1
    ring
  have hden : (4 * Real.pi ^ 2) ^ ((d : ℝ) / 2) =
      (4 * Real.pi) ^ ((d : ℝ) / 2) * Real.pi ^ ((d : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) hπ.le]
    congr 1
    ring
  rw [weyl, omega_eq_gamma hd, hsqrt, Real.div_rpow hE.le (by positivity), hden]
  rw [add_comm (1 : ℝ)]
  field_simp

/-- The energy at which the Weyl term is `j`, with `j` numbered from zero. -/
def weylEnergy (d : ℕ) (V : ℝ) (j : ℕ) : ℝ :=
  4 * Real.pi ^ 2 * ((j : ℝ) / (omega d * V)) ^ (2 / (d : ℝ))

theorem weyl_pos (d : ℕ) {V E : ℝ} (hV : 0 < V) (hE : 0 < E) :
    0 < weyl d V E := by
  unfold weyl
  exact mul_pos (mul_pos (omega_pos d) hV)
    (Real.rpow_pos_of_pos (by positivity) _)

theorem weylEnergy_pos (d : ℕ) {V : ℝ} {j : ℕ}
    (hV : 0 < V) (hj : 0 < j) : 0 < weylEnergy d V j := by
  unfold weylEnergy
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  exact mul_pos (by positivity)
    (Real.rpow_pos_of_pos (div_pos hj' (mul_pos (omega_pos d) hV)) _)

theorem weyl_at_weylEnergy {d : ℕ} (hd : 0 < d)
    {V : ℝ} (hV : 0 < V) (j : ℕ) :
    weyl d V (weylEnergy d V j) = j := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hπ : 4 * Real.pi ^ 2 ≠ 0 := by positivity
  have hω : omega d * V ≠ 0 := (mul_pos (omega_pos d) hV).ne'
  have hb : 0 ≤ (j : ℝ) / (omega d * V) :=
    div_nonneg (Nat.cast_nonneg _) (mul_pos (omega_pos d) hV).le
  unfold weyl weylEnergy
  rw [mul_div_cancel_left₀ _ hπ, ← Real.rpow_mul hb]
  have hexp : (2 / (d : ℝ)) * ((d : ℝ) / 2) = 1 := by
    field_simp
  rw [hexp, Real.rpow_one, mul_div_cancel₀ _ hω]

end HighDimensionalNeumannPolya
