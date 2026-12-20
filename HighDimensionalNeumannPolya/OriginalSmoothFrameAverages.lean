module

public import HighDimensionalNeumannPolya.OriginalSmoothFrameIntegrability

/-!
The actual squared-position smooth frame trace is measurable by a
sequence of positive damping parameters. The threshold is chosen before
the whole sequence. The pointwise physical cutoff and damping estimates
then give comparisons of genuine Haar integrals.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff Topology

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem norm_frameAverage_integral_sub_le {F G : OrthogonalFrame d → ℂ}
    (hF : Integrable F (frameAverage d)) (hG : Integrable G (frameAverage d))
    {C : ℝ} (hC : ∀ U, ‖F U - G U‖ ≤ C) :
    ‖(∫ U, F U ∂frameAverage d) - (∫ U, G U ∂frameAverage d)‖ ≤ C := by
  rw [← integral_sub hF hG]
  apply (norm_integral_le_integral_norm _).trans
  have h := integral_mono (hF.sub hG).norm (integrable_const C) hC
  simpa only [Pi.sub_apply, integral_const, probReal_univ, one_smul] using h

theorem uniform_originalSquareSmoothFrame_aestronglyMeasurable {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf₁ : deriv f 0 = 0)
    (ε : ℝ≥0) {a δ T : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδT : δ ≤ T) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ _hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞),
      0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
          ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
            AEStronglyMeasurable (originalSquareSmoothFrameRelativeTrace Ω ε ha
              (hδ.trans_le hδt) hl r hr f) (frameAverage d) := by
  have hF := contDiff_complexifiedRealTest hf
  have hcF := hasCompactSupport_deriv_complexifiedRealTest
    (contDiff_infty_iff_deriv.mp hf).1 hcomp
  have hz₀ : complexifiedRealTest f 0 = 0 := by
    simp only [complexifiedRealTest, hf₀, Complex.ofReal_zero]
  have hz₁ : deriv (complexifiedRealTest f) 0 = 0 := by
    rw [deriv_complexifiedRealTest (contDiff_infty_iff_deriv.mp hf).1]
    simp only [complexifiedRealTest, hf₁, Complex.ofReal_zero]
  obtain ⟨K, hK, D, hD⟩ := uniform_fixedSmoothTrace_damping_replacement
    hF hcF hz₀ hz₁ ε ha hδ hδT
  refine ⟨D, ?_⟩
  intro d hd Ω hfinite hpos t hδt htT l hl hl2 r hr
  let τ (n : ℕ) : ℝ≥0 := ⟨1 / ((n : ℝ) + 1), by positivity⟩
  have hτ (n : ℕ) : 0 < τ n := by
    change 0 < 1 / ((n : ℝ) + 1)
    positivity
  have hτ1 (n : ℕ) : τ n ≤ 1 := by
    change 1 / ((n : ℝ) + 1) ≤ 1
    exact (div_le_one₀ (by positivity)).mpr (by
      linarith only [Nat.cast_nonneg (α := ℝ) n])
  have hrot (n : ℕ) (U : OrthogonalFrame d) :=
    hD d hd (orthogonalDomain (frameIsometry U).symm Ω)
      (by rw [orthogonalDomain_volume]; exact hfinite)
      (by rw [orthogonalDomain_volume]; exact hpos)
      t hδt htT l hl hl2 r hr (τ n) (hτ n) (hτ1 n)
  have hm (n : ℕ) : AEStronglyMeasurable (originalUntruncatedSmoothFrameRelativeTrace
      Ω ε ha (hδ.trans_le hδt) hl r hr (τ n) (hτ n) f) (frameAverage d) := by
    apply originalUntruncatedSmoothFrameRelativeTrace_aestronglyMeasurable
      Ω ε ha (hδ.trans_le hδt) hl r hr (τ n) (hτ n) hf.continuous
    intro U
    simpa only [complexifiedRealTest, rescaledRealTest, one_pow, div_one] using
      (hrot n U).1
  have hn (n : ℕ) (U : OrthogonalFrame d) :
      ‖originalUntruncatedSmoothFrameRelativeTrace Ω ε ha (hδ.trans_le hδt) hl
          r hr (τ n) (hτ n) f U -
        originalSquareSmoothFrameRelativeTrace Ω ε ha (hδ.trans_le hδt) hl r hr f U‖ ≤
        (1 / ((n : ℝ) + 1)) * K * relativeHeatMass Ω hfinite := by
    rw [norm_sub_rev, originalSquareSmoothFrameRelativeTrace_eq_fixed,
      originalUntruncatedSmoothFrameRelativeTrace_eq_fixed]
    have h := (hrot n U).2.2
    simp only [fixedSquareRelativeSmoothTrace, fixedRelativeSmoothTrace,
      sub_sub_sub_cancel_right]
    rw [relativeHeatMass_orthogonalDomain (frameIsometry U).symm Ω hfinite] at h
    exact h
  apply aestronglyMeasurable_of_tendsto_ae (Filter.atTop : Filter ℕ) hm
  apply Filter.Eventually.of_forall
  intro U
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have htend : Filter.Tendsto
      (fun n : ℕ => (1 / ((n : ℝ) + 1)) * K * relativeHeatMass Ω hfinite)
      Filter.atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const K).mul_const
        (relativeHeatMass Ω hfinite)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
    (fun n => norm_nonneg _) (fun n => hn n U)

theorem uniform_originalSquareSmoothFrame_integrable {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf₁ : deriv f 0 = 0) (hf₂ : deriv (deriv f) 0 = 0)
    (ε : ℝ≥0) {a δ T : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδT : δ ≤ T) :
    ∃ K : ℝ, ∃ d₀ : ℕ, 0 ≤ K ∧ ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞),
      0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
          ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
            let square := originalSquareSmoothFrameRelativeTrace Ω ε ha
              (hδ.trans_le hδt) hl r hr f
            Integrable square (frameAverage d) ∧
              ∀ U : OrthogonalFrame d, ‖square U‖ ≤ K * relativeHeatMass Ω hfinite := by
  obtain ⟨DM, hDM⟩ := uniform_originalSquareSmoothFrame_aestronglyMeasurable
    hf hcomp hf₀ hf₁ ε ha hδ hδT
  have hF := contDiff_complexifiedRealTest hf
  have hcF := hasCompactSupport_deriv_complexifiedRealTest
    (contDiff_infty_iff_deriv.mp hf).1 hcomp
  have hz := complexifiedRealTest_zero_jets hf hf₀ hf₁ hf₂
  obtain ⟨K, hK, DB, hDB⟩ := uniform_fixedSquareNumerator_relative_trace
    hF hcF hz.1 hz.2.1 hz.2.2 ε ha hδ hδT
  refine ⟨K, max DM DB, hK, ?_⟩
  intro d hd Ω hfinite hpos t hδt htT l hl hl2 r hr
  have hm := hDM d ((le_max_left _ _).trans hd) Ω hfinite hpos
    t hδt htT l hl hl2 r hr
  have hn (U : OrthogonalFrame d) :
      ‖originalSquareSmoothFrameRelativeTrace Ω ε ha (hδ.trans_le hδt) hl r hr f U‖ ≤
        K * relativeHeatMass Ω hfinite := by
    rw [originalSquareSmoothFrameRelativeTrace_eq_fixed]
    have h := (hDB d ((le_max_right _ _).trans hd)
      (orthogonalDomain (frameIsometry U).symm Ω)
      (by rw [orthogonalDomain_volume]; exact hfinite)
      (by rw [orthogonalDomain_volume]; exact hpos)
      t hδt htT l hl hl2 r hr).2
    rw [relativeHeatMass_orthogonalDomain (frameIsometry U).symm Ω hfinite] at h
    exact h
  exact ⟨(integrable_const (K * relativeHeatMass Ω hfinite)).mono' hm
    (Filter.Eventually.of_forall hn), hn⟩

theorem uniform_originalSmoothFrame_average_damping_replacement {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf₁ : deriv f 0 = 0) (hf₂ : deriv (deriv f) 0 = 0)
    (ε : ℝ≥0) {a δ T : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδT : δ ≤ T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞),
      0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
          ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
            ∀ τ : ℝ≥0, ∀ hτ : 0 < τ, τ ≤ 1 →
              let square := originalSquareSmoothFrameRelativeTrace Ω ε ha
                (hδ.trans_le hδt) hl r hr f
              let damped := originalUntruncatedSmoothFrameRelativeTrace Ω ε ha
                (hδ.trans_le hδt) hl r hr τ hτ f
              Integrable square (frameAverage d) ∧ Integrable damped (frameAverage d) ∧
                ‖(∫ U, square U ∂frameAverage d) - (∫ U, damped U ∂frameAverage d)‖ ≤
                  (τ : ℝ) * K * relativeHeatMass Ω hfinite := by
  obtain ⟨K, hK, DP, hDP⟩ := uniform_originalSmoothFrame_damping_replacement
    hf hcomp hf₀ hf₁ ε ha hδ hδT
  obtain ⟨_, DS, _, hDS⟩ := uniform_originalSquareSmoothFrame_integrable
    hf hcomp hf₀ hf₁ hf₂ ε ha hδ hδT
  have hF := contDiff_complexifiedRealTest hf
  have hcF := hasCompactSupport_deriv_complexifiedRealTest
    (contDiff_infty_iff_deriv.mp hf).1 hcomp
  have hz := complexifiedRealTest_zero_jets hf hf₀ hf₁ hf₂
  obtain ⟨_, _, DT, hDT⟩ := uniform_fixedSmoothTrace_damping_replacement
    hF hcF hz.1 hz.2.1 ε ha hδ hδT
  refine ⟨K, hK, max DP (max DS DT), ?_⟩
  intro d hd Ω hfinite hpos t hδt htT l hl hl2 r hr τ hτ hτ1
  have hiS := (hDS d ((le_max_left _ _).trans ((le_max_right _ _).trans hd))
    Ω hfinite hpos t hδt htT l hl hl2 r hr).1
  have hn := hDP d ((le_max_left _ _).trans hd) Ω hfinite hpos
    t hδt htT l hl hl2 r hr τ hτ hτ1
  have hm : AEStronglyMeasurable (originalUntruncatedSmoothFrameRelativeTrace Ω ε ha
      (hδ.trans_le hδt) hl r hr τ hτ f) (frameAverage d) := by
    apply originalUntruncatedSmoothFrameRelativeTrace_aestronglyMeasurable
      Ω ε ha (hδ.trans_le hδt) hl r hr τ hτ hf.continuous
    intro U
    have h := hDT d ((le_max_right _ _).trans ((le_max_right _ _).trans hd))
      (orthogonalDomain (frameIsometry U).symm Ω)
      (by rw [orthogonalDomain_volume]; exact hfinite)
      (by rw [orthogonalDomain_volume]; exact hpos)
      t hδt htT l hl hl2 r hr τ hτ hτ1
    simpa only [complexifiedRealTest, rescaledRealTest, one_pow, div_one] using h.1
  have hiE := (integrable_const ((τ : ℝ) * K * relativeHeatMass Ω hfinite)).mono'
    (hiS.aestronglyMeasurable.sub hm) (Filter.Eventually.of_forall hn)
  have hiD := (hiS.sub hiE).congr (Filter.Eventually.of_forall fun U => by
    change originalSquareSmoothFrameRelativeTrace Ω ε ha (hδ.trans_le hδt) hl r hr f U -
      (originalSquareSmoothFrameRelativeTrace Ω ε ha (hδ.trans_le hδt) hl r hr f U -
        originalUntruncatedSmoothFrameRelativeTrace Ω ε ha (hδ.trans_le hδt) hl
          r hr τ hτ f U) =
      originalUntruncatedSmoothFrameRelativeTrace Ω ε ha (hδ.trans_le hδt) hl r hr τ hτ f U
    ring)
  exact ⟨hiS, hiD, norm_frameAverage_integral_sub_le hiS hiD hn⟩

theorem uniform_originalSmoothFrame_average_radial_tail {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf₁ : deriv f 0 = 0) (hf₂ : deriv (deriv f) 0 = 0)
    (ε : ℝ≥0) {a δ T : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hδT : δ ≤ T) (τ : ℝ≥0) (hτ : 0 < τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 1 ≤ R, a ≤ R →
      ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞),
        0 < volume (Ω : Set (Point d)) →
          ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T → ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 →
            ∀ r : Point d, ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
              let full := originalUntruncatedSmoothFrameRelativeTrace Ω ε ha
                (hδ.trans_le hδt) hl r hr τ hτ f
              let retained := originalSmoothFrameRelativeTrace Ω ε ha hδ hδt hl
                (zero_le_one.trans hR) r hr τ hτ f 1
              Integrable full (frameAverage d) ∧ Integrable retained (frameAverage d) ∧
                ‖(∫ U, full U ∂frameAverage d) - (∫ U, retained U ∂frameAverage d)‖ ≤
                  C * Real.exp (-(fullWeightExponent ε / 32) * R) *
                    relativeHeatMass Ω hfinite := by
  obtain ⟨C, DP, hC, hDP⟩ := uniform_originalSmoothFrame_radial_tail
    hf hcomp hf₀ hf₁ hf₂ ε ha hδ τ hτ (T := T)
  obtain ⟨_, DI, _, hDI⟩ := uniform_originalUntruncatedSmoothFrame_integrable
    hf hcomp hf₀ hf₁ hf₂ ε ha hδ hδT τ hτ
  refine ⟨C, hC, ?_⟩
  intro R hR haR
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  obtain ⟨DM, hDM⟩ := uniform_originalSmoothFrame_aestronglyMeasurable
    hf hf₀ hf₁ ε ha hδ (hδ.le.trans hδT) hR0 τ hτ
  refine ⟨max DP (max DI DM), ?_⟩
  intro d hd Ω hfinite hpos t hδt htT l hl hl2 r hr
  have hiF := (hDI d ((le_max_left _ _).trans ((le_max_right _ _).trans hd))
    Ω hfinite hpos t hδt htT l hl hl2 r hr).1
  have hm := hDM d ((le_max_right _ _).trans ((le_max_right _ _).trans hd))
    Ω hfinite hpos 1 hδ₁ t hδt htT l hl hl2 r hr
  have hn := hDP d ((le_max_left _ _).trans hd) Ω hfinite hpos
    t hδt htT l hl hl2 R hR haR r hr
  have hiE := (integrable_const (C * Real.exp (-(fullWeightExponent ε / 32) * R) *
    relativeHeatMass Ω hfinite)).mono' (hiF.aestronglyMeasurable.sub hm)
      (Filter.Eventually.of_forall hn)
  have hiR := (hiF.sub hiE).congr (Filter.Eventually.of_forall fun U => by
    change originalUntruncatedSmoothFrameRelativeTrace Ω ε ha (hδ.trans_le hδt) hl
      r hr τ hτ f U -
      (originalUntruncatedSmoothFrameRelativeTrace Ω ε ha (hδ.trans_le hδt) hl r hr τ hτ f U -
        originalSmoothFrameRelativeTrace Ω ε ha hδ hδt hl hR0 r hr τ hτ f 1 U) =
      originalSmoothFrameRelativeTrace Ω ε ha hδ hδt hl hR0 r hr τ hτ f 1 U
    ring)
  exact ⟨hiF, hiR, norm_frameAverage_integral_sub_le hiF hiR hn⟩

end HighDimensionalNeumannPolya
