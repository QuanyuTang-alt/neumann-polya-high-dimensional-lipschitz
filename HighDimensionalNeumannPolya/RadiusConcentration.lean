module

public import HighDimensionalNeumannPolya.GaussianFourthMoment
public import HighDimensionalNeumannPolya.SphereExponential

/-!
The actual Gaussian norm law has squared-radius variance d/2.
Consequently its mean distance from sqrt(d/2) is at most one.
These estimates include integrability and do not assume a gamma law.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

theorem memLp_stdGaussian_norm_sq :
    MemLp (fun x : Point d => ‖x‖ ^ 2) 2 (stdGaussian (Point d)) := by
  rw [← map_pi_eq_stdGaussian, memLp_map_measure_iff (by fun_prop) (by fun_prop)]
  change MemLp (fun x : Fin d → ℝ => ‖WithLp.toLp 2 x‖ ^ 2) 2
    (Measure.pi (fun _ : Fin d => gaussianReal 0 1))
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  exact memLp_finsetSum Finset.univ (fun i _ =>
    memLp_gaussianReal_square.comp_measurePreserving (measurePreserving_eval _ i))

theorem variance_stdGaussian_norm_sq :
    variance (fun x : Point d => ‖x‖ ^ 2) (stdGaussian (Point d)) = 2 * d := by
  rw [← map_pi_eq_stdGaussian, variance_map (by fun_prop) (by fun_prop)]
  change variance (fun x : Fin d → ℝ => ‖WithLp.toLp 2 x‖ ^ 2)
    (Measure.pi (fun _ : Fin d => gaussianReal 0 1)) = 2 * d
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  have h := variance_sum_pi (ι := Fin d)
    (fun _ => memLp_gaussianReal_square)
  have he : (∑ i : Fin d, fun x : Fin d → ℝ => x i ^ 2) =
      fun x : Fin d → ℝ => ∑ i : Fin d, x i ^ 2 := by
    funext x
    exact Finset.sum_apply x Finset.univ _
  rw [he] at h
  change variance (fun x : Fin d → ℝ => ∑ i : Fin d, x i ^ 2) _ = 2 * d
  calc
    _ = ∑ i : Fin d, variance (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
      exact h
    _ = 2 * d := by
      simp only [variance_gaussianReal_square, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring

theorem memLp_relativeGaussian_norm_sq :
    MemLp (fun x : Point d => ‖x‖ ^ 2) 2 (relativeGaussian d) := by
  rw [relativeGaussian, memLp_map_measure_iff (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact memLp_stdGaussian_norm_sq.const_mul (1 / 2)

theorem variance_relativeGaussian_norm_sq :
    variance (fun x : Point d => ‖x‖ ^ 2) (relativeGaussian d) = d / 2 := by
  rw [relativeGaussian, variance_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [variance_const_mul, variance_stdGaussian_norm_sq]
  ring

theorem memLp_gaussianRadius_sq :
    MemLp (fun r : ℝ => r ^ 2) 2 (gaussianRadius d) := by
  rw [gaussianRadius, memLp_map_measure_iff (by fun_prop) (by fun_prop)]
  exact memLp_relativeGaussian_norm_sq

theorem integral_gaussianRadius_centered_sq :
    (∫ r : ℝ, (r ^ 2 - (d : ℝ) / 2) ^ 2 ∂gaussianRadius d) = (d : ℝ) / 2 := by
  have h := variance_relativeGaussian_norm_sq (d := d)
  rw [variance_eq_integral (by fun_prop), integral_relativeGaussian_norm_sq] at h
  rw [gaussianRadius, integral_map (by fun_prop) (by fun_prop)]
  exact h

theorem integral_abs_sq_le_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, |f x| ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  have hm : MemLp (fun x => |f x|) 2 μ :=
    (memLp_two_iff_integrable_sq (by
      simpa only [Real.norm_eq_abs] using hf.aestronglyMeasurable.norm)).mpr
      (by simpa only [sq_abs] using hf.integrable_sq)
  have h := variance_nonneg (X := fun x => |f x|) (μ := μ)
  rw [variance_eq_sub hm] at h
  simp only [Pi.pow_apply, sq_abs] at h
  exact sub_nonneg.mp h

theorem integral_gaussianRadius_centered_abs_le :
    (∫ r : ℝ, |r ^ 2 - (d : ℝ) / 2| ∂gaussianRadius d) ≤ Real.sqrt (d / 2) := by
  have h := integral_abs_sq_le_integral_sq
    ((memLp_gaussianRadius_sq (d := d)).sub (memLp_const ((d : ℝ) / 2)))
  change (∫ r : ℝ, |r ^ 2 - (d : ℝ) / 2| ∂gaussianRadius d) ^ 2 ≤
    ∫ r : ℝ, (r ^ 2 - (d : ℝ) / 2) ^ 2 ∂gaussianRadius d at h
  rw [integral_gaussianRadius_centered_sq] at h
  have hr := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ d / 2)
  have hm : 0 ≤ ∫ r : ℝ, |r ^ 2 - (d : ℝ) / 2| ∂gaussianRadius d :=
    integral_nonneg fun _ => abs_nonneg _
  nlinarith only [h, hr, hm, Real.sqrt_nonneg ((d : ℝ) / 2)]

theorem gaussianRadius_nonneg :
    ∀ᵐ r : ℝ ∂gaussianRadius d, 0 ≤ r := by
  rw [gaussianRadius]
  exact (ae_map_iff (by fun_prop) measurableSet_Ici).mpr
    (Filter.Eventually.of_forall fun x => norm_nonneg x)

theorem integrable_gaussianRadius_id :
    Integrable (fun r : ℝ => r) (gaussianRadius d) :=
  ((memLp_two_iff_integrable_sq (by fun_prop)).mpr integrable_gaussianRadius_sq).integrable
    (by norm_num)

theorem integrable_gaussianRadius_distance (ρ : ℝ) :
    Integrable (fun r : ℝ => |r - ρ|) (gaussianRadius d) := by
  simpa only [Real.norm_eq_abs, Pi.sub_apply] using
    (integrable_gaussianRadius_id.sub (integrable_const ρ)).norm

theorem integral_gaussianRadius_distance_le_one (hd : 0 < d) :
    (∫ r : ℝ, |r - Real.sqrt ((d : ℝ) / 2)| ∂gaussianRadius d) ≤ 1 := by
  have hp : (0 : ℝ) < d / 2 := div_pos (by exact_mod_cast hd) (by norm_num)
  have hs := Real.sqrt_pos.mpr hp
  have hs2 := Real.sq_sqrt hp.le
  have hi := ((memLp_gaussianRadius_sq (d := d)).sub
    (memLp_const ((d : ℝ) / 2))).integrable
    (by norm_num)
  have hi' : Integrable (fun r : ℝ => |r ^ 2 - (d : ℝ) / 2|) (gaussianRadius d) := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using hi.norm
  have hm : (∫ r : ℝ, |r - Real.sqrt ((d : ℝ) / 2)| ∂gaussianRadius d) ≤
      ∫ r : ℝ, |r ^ 2 - (d : ℝ) / 2| / Real.sqrt (d / 2) ∂gaussianRadius d := by
    apply integral_mono_ae (integrable_gaussianRadius_distance _)
      (hi'.div_const _)
    filter_upwards [gaussianRadius_nonneg (d := d)] with r hr
    apply (le_div_iff₀ hs).mpr
    have he : |r ^ 2 - (d : ℝ) / 2| =
        |r - Real.sqrt ((d : ℝ) / 2)| * (r + Real.sqrt ((d : ℝ) / 2)) := by
      have he' : r ^ 2 - (d : ℝ) / 2 =
          (r - Real.sqrt ((d : ℝ) / 2)) * (r + Real.sqrt ((d : ℝ) / 2)) := by
        nlinarith only [hs2]
      rw [he', abs_mul,
        abs_of_pos (show 0 < r + Real.sqrt ((d : ℝ) / 2) by linarith only [hr, hs])]
    rw [he]
    exact mul_le_mul_of_nonneg_left (by linarith only [hr]) (abs_nonneg _)
  rw [integral_div] at hm
  exact hm.trans ((div_le_one hs).mpr integral_gaussianRadius_centered_abs_le)

theorem integral_gaussianRadius_distance_le (hd : 0 < d) (ρ : ℝ) :
    (∫ r : ℝ, |r - ρ| ∂gaussianRadius d) ≤
      1 + |Real.sqrt ((d : ℝ) / 2) - ρ| := by
  have h := integral_mono (integrable_gaussianRadius_distance (d := d) ρ)
    ((integrable_gaussianRadius_distance _).add (integrable_const _))
    (fun r => abs_sub_le r (Real.sqrt ((d : ℝ) / 2)) ρ)
  change (∫ r : ℝ, |r - ρ| ∂gaussianRadius d) ≤ ∫ r : ℝ,
    |r - Real.sqrt ((d : ℝ) / 2)| + |Real.sqrt ((d : ℝ) / 2) - ρ| ∂gaussianRadius d at h
  rw [integral_add (integrable_gaussianRadius_distance _) (integrable_const _),
    integral_const, probReal_univ, one_smul] at h
  exact h.trans (add_le_add (integral_gaussianRadius_distance_le_one hd) (le_refl _))

end HighDimensionalNeumannPolya
