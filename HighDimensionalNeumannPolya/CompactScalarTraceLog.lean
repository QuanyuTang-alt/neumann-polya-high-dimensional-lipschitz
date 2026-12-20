module

public import HighDimensionalNeumannPolya.OriginalSignedTraceLog
public import Mathlib.MeasureTheory.Integral.Prod

/-!
Compact support and continuity justify scalar principal-log integration
and the exchange of its resolvent and frequency integrals. All
integrability assertions are proved from the actual function data.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

theorem compactScalar_principalLog_integrable {ν : Point d → ℂ} {K : Set (Point d)}
    (hν : Continuous ν) (hK : IsCompact K) (hsupp : ∀ ξ, ξ ∉ K → ν ξ = 0)
    (hpos : ∀ ξ, NoPositiveRealValue (ν ξ)) :
    Integrable (fun ξ => Complex.log (1 - ν ξ)) := by
  have hc : Continuous (fun ξ => Complex.log (1 - ν ξ)) :=
    (continuous_const.sub hν).clog (fun ξ => by
      change 1 - ν ξ ∈ Complex.slitPlane
      simpa only [Complex.ofReal_one, one_mul] using
        one_sub_scalar_mem_slitPlane (hpos ξ) (by norm_num : (0 : ℝ) ≤ 1))
  exact (hc.continuousOn.integrableOn_compact hK).integrable_of_forall_notMem_eq_zero
    (fun ξ hξ => by simp only [hsupp ξ hξ, sub_zero, Complex.log_one])

set_option maxHeartbeats 800000 in
theorem compactScalar_principalLog_integral_eq {ν : Point d → ℂ} {K : Set (Point d)}
    (hν : Continuous ν) (hK : IsCompact K) (hsupp : ∀ ξ, ξ ∉ K → ν ξ = 0)
    (hpos : ∀ ξ, NoPositiveRealValue (ν ξ)) :
    (∫ ξ, Complex.log (1 - ν ξ)) =
      -∫ s : ℝ in 0..1, ∫ ξ, ν ξ * (1 - (s : ℂ) * ν ξ)⁻¹ := by
  let F : ℝ × Point d → ℂ := fun p =>
    ν p.2 * (1 - (max 0 p.1 : ℝ) * ν p.2)⁻¹
  have hF : Continuous F := by
    have hm : Continuous (fun p : ℝ × Point d => ((max 0 p.1 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.max continuous_fst)
    have hden : Continuous
        (fun p : ℝ × Point d => 1 - (max 0 p.1 : ℝ) * ν p.2) :=
      continuous_const.sub (hm.mul (hν.comp continuous_snd))
    exact (hν.comp continuous_snd).mul (hden.inv₀ (fun p =>
      Complex.slitPlane_ne_zero (one_sub_scalar_mem_slitPlane (hpos p.2) (le_max_left _ _))))
  have hi : Integrable F
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict K)) := by
    rw [Measure.prod_restrict]
    exact hF.continuousOn.integrableOn_compact (isCompact_Icc.prod hK)
  have hswap := integral_integral_swap (f := fun s ξ => F (s, ξ)) hi
  have eK (s : ℝ) : (∫ ξ in K, F (s, ξ)) = ∫ ξ, F (s, ξ) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun ξ hξ => by
      simp only [F, hsupp ξ hξ, zero_mul])
  have eL : (∫ ξ in K, Complex.log (1 - ν ξ)) = ∫ ξ, Complex.log (1 - ν ξ) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun ξ hξ => by
      simp only [hsupp ξ hξ, sub_zero, Complex.log_one])
  have eS (ξ : Point d) : (∫ s in Icc (0 : ℝ) 1, F (s, ξ)) =
      ∫ s : ℝ in 0..1, ν ξ * (1 - (s : ℂ) * ν ξ)⁻¹ := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)) ▸ hs
    dsimp only [F]
    rw [max_eq_right hs'.1]
  have eouter : (∫ s in Icc (0 : ℝ) 1, ∫ ξ in K, F (s, ξ)) =
      ∫ s : ℝ in 0..1, ∫ ξ, ν ξ * (1 - (s : ℂ) * ν ξ)⁻¹ := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)) ▸ hs
    change (∫ ξ in K, F (s, ξ)) = ∫ ξ, ν ξ * (1 - (s : ℂ) * ν ξ)⁻¹
    rw [eK]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ξ => by
      dsimp only [F]
      rw [max_eq_right hs'.1]
  calc
    _ = ∫ ξ in K, Complex.log (1 - ν ξ) := eL.symm
    _ = -∫ ξ in K, ∫ s in Icc (0 : ℝ) 1, F (s, ξ) := by
      rw [← integral_neg]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ξ => by
        change Complex.log (1 - ν ξ) = -∫ s in Icc (0 : ℝ) 1, F (s, ξ)
        rw [eS, ← scalarPrincipalLog_eq_resolvent_integral (hpos ξ)]
    _ = -∫ s in Icc (0 : ℝ) 1, ∫ ξ in K, F (s, ξ) := congrArg Neg.neg hswap.symm
    _ = _ := congrArg Neg.neg eouter

end HighDimensionalNeumannPolya
