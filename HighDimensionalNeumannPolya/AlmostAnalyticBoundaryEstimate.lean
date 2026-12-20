module

public import HighDimensionalNeumannPolya.AlmostAnalyticSupport
public import HighDimensionalNeumannPolya.CompactRectangleArea

/-!
The compactly supported density removes both vertical sides and the
top cutoff from Cauchy--Green. The integrated imaginary boundary limit
then satisfies the actual area estimate, with constants chosen before
the strip height and logarithmic factor.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HighDimensionalNeumannPolya

theorem almostAnalytic_bottom_eq_area
    {f : ℝ → ℂ} {χ : ℝ → ℝ} {L : ℂ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hχ : ContDiff ℝ ∞ χ) (hχtop : χ 1 = 0)
    (N : ℕ) {a b η U : ℝ} (hab : a ≤ b) (hη : 0 < η) (hηU : η ≤ U)
    (hleft : a ∉ tsupport f) (hright : b ∉ tsupport f)
    (hL : ∀ s ∈ Icc a b, ∀ u ∈ Icc η U,
      DifferentiableAt ℂ L ((s : ℂ) + u * Complex.I)) :
    (∫ s : ℝ in a..b, almostAnalyticExtension f χ N U
      ((s : ℂ) + η * Complex.I) * L ((s : ℂ) + η * Complex.I)) =
      ∫ s : ℝ in a..b, ∫ u : ℝ in η..U,
        antiHolomorphicDerivative (almostAnalyticExtension f χ N U)
          ((s : ℂ) + u * Complex.I) * L ((s : ℂ) + u * Complex.I) := by
  have hU : 0 < U := hη.trans_le hηU
  have hg := integral_boundary_rect_smooth_mul_holomorphic
    (almostAnalyticExtension_contDiff hf hχ N U)
      ((a : ℂ) + η * Complex.I) ((b : ℂ) + U * Complex.I) (by
        intro z hz
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero,
          Complex.add_im, Complex.mul_im, zero_add, mul_one,
          uIcc_of_le hab, uIcc_of_le hηU] at hz
        simpa only [Complex.re_add_im] using hL z.re hz.1 z.im hz.2)
  have ht (s : ℝ) : almostAnalyticExtension f χ N U ((s : ℂ) + U * Complex.I) = 0 :=
    almostAnalyticExtension_top_eq_zero f hχtop N hU.ne' s
  have hl (u : ℝ) : almostAnalyticExtension f χ N U ((a : ℂ) + u * Complex.I) = 0 :=
    almostAnalyticExtension_eq_zero_of_notMem_tsupport χ N U (by simpa using hleft)
  have hr (u : ℝ) : almostAnalyticExtension f χ N U ((b : ℂ) + u * Complex.I) = 0 :=
    almostAnalyticExtension_eq_zero_of_notMem_tsupport χ N U (by simpa using hright)
  simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero,
    Complex.add_im, Complex.mul_im, zero_add, mul_one, ht, hl, hr,
    intervalIntegral.integral_zero] using hg

theorem exists_almostAnalytic_bottom_bound
    {f : ℝ → ℂ} {χ : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hχ : ContDiff ℝ ∞ χ)
    {r : ℝ} (hr : 0 < r) (hcut : ∀ v ∈ Icc (0 : ℝ) r, χ v = 1)
    (hχtop : χ 1 = 0) (N q : ℕ) (hq : q ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ U ∈ Ioc (0 : ℝ) 1, ∀ η ∈ Ioc (0 : ℝ) U,
      ∀ a b : ℝ, a ≤ b → a ∉ tsupport f → b ∉ tsupport f →
        ∀ B : ℝ, 0 ≤ B → ∀ L : ℂ → ℂ,
          (∀ s ∈ Icc a b, ∀ u ∈ Icc η U,
            DifferentiableAt ℂ L ((s : ℂ) + u * Complex.I)) →
          (∀ u ∈ Ioc η U, ∀ s ∈ Icc a b,
            ‖L ((s : ℂ) + u * Complex.I)‖ ≤ B * u⁻¹ ^ q) →
          ‖∫ s : ℝ in a..b, almostAnalyticExtension f χ N U
            ((s : ℂ) + η * Complex.I) * L ((s : ℂ) + η * Complex.I)‖ ≤
            B * C * (U ^ (N + 1))⁻¹ *
              (U ^ (N - q + 1) / ((N - q : ℕ) + 1 : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_almostAnalytic_rectangle_area_bound hf hc hχ hr hcut N q hq
  refine ⟨C, hC, ?_⟩
  intro U hU η hη a b hab hleft hright B hB L hL hnorm
  rw [almostAnalytic_bottom_eq_area hf hχ hχtop N hab hη.1 hη.2 hleft hright hL]
  exact hbound U hU η hη a b hab B hB L hL hnorm

theorem exists_almostAnalytic_density_boundary_bound
    {ρ χ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (hχ : ContDiff ℝ ∞ χ)
    {r : ℝ} (hr : 0 < r) (hcut : ∀ v ∈ Icc (0 : ℝ) r, χ v = 1)
    (hχtop : χ 1 = 0) (N q : ℕ) (hq : q ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ U ∈ Ioc (0 : ℝ) 1,
      ∀ a b : ℝ, a ≤ b → a ∉ tsupport ρ → b ∉ tsupport ρ →
        ∀ B : ℝ, 0 ≤ B → ∀ L : ℂ → ℂ,
          (∀ s ∈ Icc a b, ∀ u ∈ Ioc (0 : ℝ) U,
            DifferentiableAt ℂ L ((s : ℂ) + u * Complex.I)) →
          (∀ u ∈ Ioc (0 : ℝ) U, ∀ s ∈ Icc a b,
            ‖L ((s : ℂ) + u * Complex.I)‖ ≤ B * u⁻¹ ^ q) →
          ∀ A : ℝ,
            Tendsto (fun u : ℝ => ∫ s in Icc a b,
              (realDensityAlmostAnalyticExtension ρ χ N U
                ((s : ℂ) + Complex.I * u) * L ((s : ℂ) + Complex.I * u)).im)
                  (𝓝[>] 0) (𝓝 A) →
            |A| ≤ B * C * (U ^ (N + 1))⁻¹ *
              (U ^ (N - q + 1) / ((N - q : ℕ) + 1 : ℝ)) := by
  have hf : ContDiff ℝ ∞ (fun s => (ρ s : ℂ)) := Complex.ofRealCLM.contDiff.comp hρ
  obtain ⟨C, hC, hbound⟩ := exists_almostAnalytic_bottom_bound hf
    (compactSupport_real_to_complex hc) hχ hr hcut hχtop N q hq
  refine ⟨C, hC, ?_⟩
  intro U hU a b hab hleft hright B hB L hL hnorm A hlim
  apply le_of_tendsto hlim.abs
  have hsmall : ∀ᶠ η : ℝ in 𝓝[>] 0, η ≤ U :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds hU.1)).mono fun _ h => h.le
  filter_upwards [hsmall, self_mem_nhdsWithin] with η hηU hη
  have hd : ∀ s ∈ Icc a b, ∀ u ∈ Icc η U,
      DifferentiableAt ℂ L ((s : ℂ) + u * Complex.I) :=
    fun s hs u hu => hL s hs u ⟨hη.trans_le hu.1, hu.2⟩
  have hi : IntegrableOn (fun s : ℝ =>
      realDensityAlmostAnalyticExtension ρ χ N U ((s : ℂ) + Complex.I * η) *
        L ((s : ℂ) + Complex.I * η)) (Icc a b) := by
    have hmap : Continuous (fun s : ℝ => (s : ℂ) + Complex.I * η) := by fun_prop
    have hLc : ContinuousOn (fun s : ℝ => L ((s : ℂ) + Complex.I * η)) (Icc a b) := by
      intro s hs
      have hd' : DifferentiableAt ℂ L ((s : ℂ) + Complex.I * η) := by
        simpa only [mul_comm Complex.I] using hL s hs η ⟨hη, hηU⟩
      exact (hd'.continuousAt.comp (f := fun s : ℝ => (s : ℂ) + Complex.I * η)
        hmap.continuousAt).continuousWithinAt
    exact (((almostAnalyticExtension_contDiff hf hχ N U).continuous.comp hmap).continuousOn.mul
      hLc).integrableOn_compact isCompact_Icc
  have he : (∫ s in Icc a b,
      (realDensityAlmostAnalyticExtension ρ χ N U ((s : ℂ) + Complex.I * η) *
        L ((s : ℂ) + Complex.I * η)).im) =
      (∫ s : ℝ in a..b, almostAnalyticExtension (fun s => (ρ s : ℂ)) χ N U
        ((s : ℂ) + η * Complex.I) * L ((s : ℂ) + η * Complex.I)).im := by
    have him : (∫ s in Icc a b,
        realDensityAlmostAnalyticExtension ρ χ N U ((s : ℂ) + Complex.I * η) *
          L ((s : ℂ) + Complex.I * η)).im =
        ∫ s in Icc a b,
          (realDensityAlmostAnalyticExtension ρ χ N U ((s : ℂ) + Complex.I * η) *
            L ((s : ℂ) + Complex.I * η)).im := (integral_im hi).symm
    rw [← him]
    simp only [realDensityAlmostAnalyticExtension, integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le hab, mul_comm Complex.I]
  rw [he]
  exact (Complex.abs_im_le_norm _).trans
    (hbound U hU η ⟨hη, hηU⟩ a b hab
      (by rwa [tsupport_real_to_complex]) (by rwa [tsupport_real_to_complex])
      B hB L hd (fun u hu s hs => hnorm u ⟨hη.trans hu.1, hu.2⟩ s hs))

end HighDimensionalNeumannPolya
