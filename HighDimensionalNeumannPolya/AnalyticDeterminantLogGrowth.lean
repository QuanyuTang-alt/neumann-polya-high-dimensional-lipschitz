module

public import HighDimensionalNeumannPolya.FixedFiniteBlockDeterminant
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
An analytic scalar determinant that is not locally identically zero
has at most logarithmic growth in the upper half plane near a real
point. The bound is uniform in the real coordinate of the approaching
parameter; it follows from the actual analytic zero factorization.
-/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace HighDimensionalNeumannPolya

theorem analytic_logNorm_upper_growth {f : ℂ → ℂ} {s : ℝ}
    (hf : AnalyticAt ℂ f (s : ℂ))
    (hzero : ¬ ∀ᶠ z in 𝓝 (s : ℂ), f z = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 (s : ℂ), 0 < z.im →
      |Real.log ‖f z‖| ≤ C * (1 + |Real.log z.im|) := by
  obtain ⟨n, g, hg, hgzero, hfactor⟩ :=
    hf.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hzero
  have hgpos : 0 < ‖g (s : ℂ)‖ := norm_pos_iff.mpr hgzero
  have hgnonzero : ∀ᶠ z in 𝓝 (s : ℂ), g z ≠ 0 := by
    have hh := hg.continuousAt.norm.tendsto.eventually (Ioi_mem_nhds hgpos)
    exact hh.mono fun _ h => norm_pos_iff.mp h
  have hlogcont : ContinuousAt (fun z => |Real.log ‖g z‖|) (s : ℂ) :=
    ((Real.continuousAt_log hgpos.ne').comp (f := fun z : ℂ => ‖g z‖)
      hg.continuousAt.norm).abs
  have hlogbound : ∀ᶠ z in 𝓝 (s : ℂ),
      |Real.log ‖g z‖| ≤ |Real.log ‖g (s : ℂ)‖| + 1 :=
    (hlogcont.tendsto.eventually (Iio_mem_nhds (lt_add_one _))).mono fun _ h => h.le
  have hdistcont : Continuous (fun z : ℂ => ‖z - (s : ℂ)‖) := by fun_prop
  have hdist : ∀ᶠ z in 𝓝 (s : ℂ), ‖z - (s : ℂ)‖ ≤ 1 := by
    have hh := (hdistcont.tendsto (s : ℂ)).eventually
      (Iio_mem_nhds (by simp : ‖(s : ℂ) - (s : ℂ)‖ < (1 : ℝ)))
    exact hh.mono fun _ h => h.le
  let B := |Real.log ‖g (s : ℂ)‖| + 1
  let C := B + n + 1
  have hB : 0 < B := by dsimp only [B]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [hfactor, hgnonzero, hlogbound, hdist] with z hfac hgn hgb hdz
  intro him
  have hi : z.im ≤ ‖z - (s : ℂ)‖ := by
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
      Complex.im_le_norm (z - (s : ℂ))
  have hnormpos : 0 < ‖z - (s : ℂ)‖ := him.trans_le hi
  have hlog : |Real.log ‖z - (s : ℂ)‖| ≤ |Real.log z.im| := by
    rw [abs_of_nonpos (Real.log_nonpos (norm_nonneg _) hdz),
      abs_of_nonpos (Real.log_nonpos him.le (hi.trans hdz))]
    exact neg_le_neg (Real.log_le_log him hi)
  have hgnpos : 0 < ‖g z‖ := norm_pos_iff.mpr hgn
  have hlogfactor : Real.log ‖f z‖ =
      (n : ℝ) * Real.log ‖z - (s : ℂ)‖ + Real.log ‖g z‖ := by
    rw [hfac, smul_eq_mul, norm_mul, norm_pow,
      Real.log_mul (pow_pos hnormpos n).ne' hgnpos.ne', Real.log_pow]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hmain : |Real.log ‖f z‖| ≤ (n : ℝ) * |Real.log z.im| + B := by
    rw [hlogfactor]
    calc
      _ ≤ |(n : ℝ) * Real.log ‖z - (s : ℂ)‖| + |Real.log ‖g z‖| :=
        abs_add_le _ _
      _ = (n : ℝ) * |Real.log ‖z - (s : ℂ)‖| + |Real.log ‖g z‖| := by
        rw [abs_mul, abs_of_nonneg hn]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hlog hn) hgb
  exact hmain.trans (by
    dsimp only [C]
    nlinarith only [hB, hn, abs_nonneg (Real.log z.im),
      mul_nonneg hB.le (abs_nonneg (Real.log z.im))])

theorem not_eventually_zero_of_tendsto_nonzero {f : ℂ → ℂ} {z : ℂ}
    {ι : Type*} {l : Filter ι} [l.NeBot] {γ : ι → ℂ}
    (hγ : Tendsto γ l (𝓝 z)) (hf : ∀ᶠ i in l, f (γ i) ≠ 0) :
    ¬ ∀ᶠ w in 𝓝 z, f w = 0 := by
  intro hzero
  have hfalse : ∀ᶠ _i in l, False := by
    filter_upwards [hγ.eventually hzero, hf] with i hi hn
    exact hn hi
  exact hfalse.exists.choose_spec

end HighDimensionalNeumannPolya
