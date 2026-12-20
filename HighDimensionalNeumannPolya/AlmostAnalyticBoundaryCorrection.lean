module

public import HighDimensionalNeumannPolya.AlmostAnalyticCauchyGreen
public import HighDimensionalNeumannPolya.LogarithmicBoundaryIntegration

/-!
The actual density extension differs from its real boundary test by
height times a finite sum of density derivatives. This correction has
zero integral limit against a function with uniform logarithmic growth.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HighDimensionalNeumannPolya

def almostAnalyticDerivativeMajorant (f : ℝ → ℂ) (N : ℕ) (s : ℝ) : ℝ :=
  ∑ a ∈ Finset.range N, ((a + 1).factorial : ℝ)⁻¹ * ‖iteratedDeriv (a + 1) f s‖

theorem almostAnalyticDerivativeMajorant_nonneg (f : ℝ → ℂ) (N : ℕ) (s : ℝ) :
    0 ≤ almostAnalyticDerivativeMajorant f N s :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (norm_nonneg _)

theorem almostAnalyticDerivativeMajorant_continuous {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (N : ℕ) :
    Continuous (almostAnalyticDerivativeMajorant f N) :=
  continuous_finsetSum _ fun a _ => continuous_const.mul
    ((smooth_iteratedDeriv hf (a + 1)).continuous.norm)

theorem almostAnalyticTaylor_sub_boundary (f : ℝ → ℂ) (N : ℕ) (z : ℂ) :
    almostAnalyticTaylor f N z - f z.re =
      ∑ a ∈ Finset.range N, almostAnalyticTaylorTerm f (a + 1) z := by
  rw [almostAnalyticTaylor, Finset.sum_range_succ']
  simp only [almostAnalyticTaylorTerm, Nat.factorial_zero, Nat.cast_one,
    inv_one, pow_zero, mul_one, one_mul, iteratedDeriv_zero, add_sub_cancel_right]

theorem norm_almostAnalyticTaylor_sub_boundary_le (f : ℝ → ℂ) (N : ℕ)
    {z : ℂ} (hu : 0 ≤ z.im) (hu₁ : z.im ≤ 1) :
    ‖almostAnalyticTaylor f N z - f z.re‖ ≤
      z.im * almostAnalyticDerivativeMajorant f N z.re := by
  rw [almostAnalyticTaylor_sub_boundary, almostAnalyticDerivativeMajorant,
    Finset.mul_sum]
  apply (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_almostAnalyticTaylorTerm, abs_of_nonneg hu]
  have hp : z.im ^ (a + 1) ≤ z.im := by
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hu hu₁) hu).trans_eq (one_mul _)
  have h := mul_le_mul_of_nonneg_left hp
    (inv_nonneg.mpr (Nat.cast_nonneg (a + 1).factorial))
  exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_eq (by ring)

theorem tendsto_almostAnalyticExtension_boundary_correction
    {f : ℝ → ℂ} {χ : ℝ → ℝ} {L : ℂ → ℂ} {K : Set ℝ}
    {U r C : ℝ} (hf : ContDiff ℝ ∞ f) (hK : IsCompact K)
    (hU : 0 < U) (hr : 0 < r) (N : ℕ)
    (hχ : ∀ v ∈ Icc (0 : ℝ) r, χ v = 1)
    (hbound : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ s ∈ K,
      ‖L ((s : ℂ) + Complex.I * u)‖ ≤ C * (1 + |Real.log u|)) :
    Tendsto (fun u : ℝ => ∫ s in K,
      (almostAnalyticExtension f χ N U ((s : ℂ) + Complex.I * u) - f s) *
        L ((s : ℂ) + Complex.I * u)) (𝓝[>] 0) (𝓝 0) := by
  have hg : IntegrableOn (fun s => C * almostAnalyticDerivativeMajorant f N s) K :=
    (continuous_const.mul (almostAnalyticDerivativeMajorant_continuous hf N)).continuousOn
      |>.integrableOn_compact hK
  apply tendsto_integral_of_height_log_majorant hg
  have hsmall : ∀ᶠ u : ℝ in 𝓝[>] 0, u ≤ r * U ∧ u ≤ 1 := by
    have ht : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    exact (ht.eventually (Iio_mem_nhds (mul_pos hr hU))).and
      (ht.eventually (Iio_mem_nhds zero_lt_one)) |>.mono fun _ h => ⟨h.1.le, h.2.le⟩
  have hmem : ∀ᵐ s : ℝ ∂volume.restrict K, s ∈ K :=
    self_mem_ae_restrict hK.isClosed.measurableSet
  filter_upwards [hbound, hsmall, self_mem_nhdsWithin] with u hb hu hup
  filter_upwards [hmem] with s hs
  have hcut : χ (u / U) = 1 := hχ _ ⟨(div_pos hup hU).le,
    (div_le_iff₀ hU).mpr hu.1⟩
  have he : almostAnalyticExtension f χ N U ((s : ℂ) + Complex.I * u) =
      almostAnalyticTaylor f N ((s : ℂ) + Complex.I * u) := by
    simp [almostAnalyticExtension, hcut]
  rw [he, norm_mul]
  have hpoly : ‖almostAnalyticTaylor f N ((s : ℂ) + Complex.I * u) - f s‖ ≤
      u * almostAnalyticDerivativeMajorant f N s := by
    simpa using norm_almostAnalyticTaylor_sub_boundary_le f N
      (z := (s : ℂ) + Complex.I * u) (by simpa using hup.le) (by simpa using hu.2)
  exact (mul_le_mul hpoly (hb s hs) (norm_nonneg _)
    (mul_nonneg hup.le (almostAnalyticDerivativeMajorant_nonneg _ _ _))).trans_eq (by ring)

end HighDimensionalNeumannPolya
