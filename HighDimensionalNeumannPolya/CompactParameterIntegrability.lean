module

public import HighDimensionalNeumannPolya.CompactScalarTraceLog

/-! Integrability of parameter integrals with one fixed compact support. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

theorem compactParameter_integral_intervalIntegrable {F : ℝ × Point d → ℂ}
    {K : Set (Point d)} (hF : Continuous F) (hK : IsCompact K)
    (hsupp : ∀ s ξ, ξ ∉ K → F (s, ξ) = 0) :
    IntervalIntegrable (fun s : ℝ => ∫ ξ, F (s, ξ)) volume 0 1 := by
  have hi : Integrable F
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict K)) := by
    rw [Measure.prod_restrict]
    exact hF.continuousOn.integrableOn_compact (isCompact_Icc.prod hK)
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mpr
  have he (s : ℝ) : (∫ ξ in K, F (s, ξ)) = ∫ ξ, F (s, ξ) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (hsupp s)
  change Integrable (fun s : ℝ => ∫ ξ, F (s, ξ)) (volume.restrict (Icc 0 1))
  simpa only [he] using hi.integral_prod_left

theorem compactScalar_resolventFrequency_intervalIntegrable
    {ν : Point d → ℂ} {K : Set (Point d)} (hν : Continuous ν) (hK : IsCompact K)
    (hsupp : ∀ ξ, ξ ∉ K → ν ξ = 0) (hpos : ∀ ξ, NoPositiveRealValue (ν ξ)) :
    IntervalIntegrable
      (fun s : ℝ => ∫ ξ, ν ξ * (1 - (s : ℂ) * ν ξ)⁻¹) volume 0 1 := by
  let F : ℝ × Point d → ℂ := fun p =>
    ν p.2 * (1 - (max 0 p.1 : ℝ) * ν p.2)⁻¹
  have hm : Continuous (fun p : ℝ × Point d => ((max 0 p.1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.max continuous_fst)
  have hden : Continuous
      (fun p : ℝ × Point d => 1 - (max 0 p.1 : ℝ) * ν p.2) :=
    continuous_const.sub (hm.mul (hν.comp continuous_snd))
  have hF : Continuous F :=
    (hν.comp continuous_snd).mul (hden.inv₀ (fun p =>
      Complex.slitPlane_ne_zero (one_sub_scalar_mem_slitPlane (hpos p.2) (le_max_left _ _))))
  have hi := compactParameter_integral_intervalIntegrable hF hK
    (fun _ ξ hξ => by simp only [F, hsupp ξ hξ, zero_mul])
  apply hi.congr
  intro s hs
  have hs' : s ∈ Ioc (0 : ℝ) 1 := (uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)) ▸ hs
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ξ => by
    dsimp only [F]
    rw [max_eq_right hs'.1.le]

end HighDimensionalNeumannPolya
