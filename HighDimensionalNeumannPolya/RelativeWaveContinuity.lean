module

public import HighDimensionalNeumannPolya.BlockGeneratorDifference
public import HighDimensionalNeumannPolya.WaveCorrectionDifference

/-!
Relative estimates for the two nonlinear trace terms. The common
modulus is a polynomial in a positive scale and tends to zero.
The actual smooth-test Fourier weight has the required first moment.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped FourierTransform Topology

namespace HighDimensionalNeumannPolya

theorem angularFourierWeight_norm_mul_abs_integrable (g : SchwartzMap ℝ ℂ) :
    Integrable (fun u => ‖angularFourierWeight g u‖ * |u|) := by
  have hi : Integrable (fun u : ℝ => ‖u‖ ^ 1 * ‖(𝓕 (angularFourierInput g)) u‖) :=
    (𝓕 (angularFourierInput g)).integrable_pow_mul (volume : Measure ℝ) 1
  simpa only [angularFourierWeight, pow_one, Real.norm_eq_abs, mul_comm] using
    hi

def relativeWaveModulus (I₀ I₁ M s : ℝ) : ℝ :=
  I₀ * (Real.sqrt M * s + s ^ 2 / 2) + I₁ * M * s ^ 2 / 2

theorem exists_small_relativeWaveModulus (I₀ I₁ M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ relativeWaveModulus I₀ I₁ M s < ε := by
  have hc : Continuous (relativeWaveModulus I₀ I₁ M) := by
    unfold relativeWaveModulus
    fun_prop
  have ht : Tendsto (relativeWaveModulus I₀ I₁ M) (𝓝[>] 0) (𝓝 0) := by
    simpa only [relativeWaveModulus, mul_zero, zero_pow (by decide : 2 ≠ 0),
      zero_div, add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have he := ht.eventually (eventually_lt_nhds hε)
  have hall : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ relativeWaveModulus I₀ I₁ M s < ε := by
    filter_upwards [self_mem_nhdsWithin, he] with s hs hse
    exact ⟨hs, hse⟩
  exact hall.exists

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

omit [CompleteSpace H] [SeparableSpace H] in
theorem hilbertSchmidtNorm_le_sqrt_product {A : H →L[ℂ] H} {M V : ℝ}
    (hM : 0 ≤ M) (hA : hilbertSchmidtNorm A ^ 2 ≤ M * V) :
    hilbertSchmidtNorm A ≤ Real.sqrt M * Real.sqrt V := by
  rw [← Real.sqrt_mul hM]
  exact Real.le_sqrt_of_sq_le hA

omit [CompleteSpace H] [SeparableSpace H] in
theorem hilbertSchmidtNorm_le_scale_sqrt {A : H →L[ℂ] H} {s V : ℝ}
    (hs : 0 ≤ s) (hA : hilbertSchmidtNorm A ^ 2 ≤ s ^ 2 * V) :
    hilbertSchmidtNorm A ≤ s * Real.sqrt V := by
  simpa only [Real.sqrt_sq hs] using hilbertSchmidtNorm_le_sqrt_product (sq_nonneg s) hA

theorem weightedWaveRemainder_relative_difference_le {w : ℝ → ℂ} (hw : Integrable w)
    (huw : Integrable (fun u => ‖w u‖ * |u|))
    {A B E E' : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hSAE : IsSelfAdjoint E) (hSAE' : IsSelfAdjoint E')
    (hE : IsHilbertSchmidt E) (hE' : IsHilbertSchmidt E')
    {M V s : ℝ} (hM : 0 ≤ M) (hV : 0 ≤ V) (hs : 0 ≤ s)
    (hbE : hilbertSchmidtNorm E ^ 2 ≤ M * V)
    (hbΔ : hilbertSchmidtNorm (E' - E) ^ 2 ≤ s ^ 2 * V)
    (hbA : ‖B - A‖ ≤ s ^ 2) :
    ‖weightedWaveRemainder w B E' hE' - weightedWaveRemainder w A E hE‖ ≤
      relativeWaveModulus (∫ u, ‖w u‖) (∫ u, ‖w u‖ * |u|) M s * V := by
  have hEbound := hilbertSchmidtNorm_le_sqrt_product hM hbE
  have hΔbound := hilbertSchmidtNorm_le_scale_sqrt hs hbΔ
  have hI₀ : 0 ≤ ∫ u, ‖w u‖ := integral_nonneg fun _ => norm_nonneg _
  have hI₁ : 0 ≤ ∫ u, ‖w u‖ * |u| :=
    integral_nonneg fun u => mul_nonneg (norm_nonneg _) (abs_nonneg u)
  have ht : ‖weightedWaveRemainder w B E' hE' - weightedWaveRemainder w A E hE‖ ≤
      ‖weightedWaveRemainder w B E' hE' - weightedWaveRemainder w B E hE‖ +
        ‖weightedWaveRemainder w B E hE - weightedWaveRemainder w A E hE‖ := by
    have he : weightedWaveRemainder w B E' hE' - weightedWaveRemainder w A E hE =
        (weightedWaveRemainder w B E' hE' - weightedWaveRemainder w B E hE) +
          (weightedWaveRemainder w B E hE - weightedWaveRemainder w A E hE) := by abel
    rw [he]
    exact norm_add_le _ _
  apply ht.trans
  apply (add_le_add
    (weightedWaveRemainder_sub_perturbations_norm_le hw hB hSAE hSAE' hE hE')
    (weightedWaveRemainder_sub_generators_norm_le hw huw hA hB hSAE hE)).trans
  calc
    _ ≤ (∫ u, ‖w u‖) *
          ((Real.sqrt M * Real.sqrt V) * (s * Real.sqrt V) + s ^ 2 * V / 2) +
        (∫ u, ‖w u‖ * |u|) * s ^ 2 * (M * V) / 2 := by
      gcongr
      exact hilbertSchmidtNorm_nonneg _
    _ = _ := by
      dsimp only [relativeWaveModulus]
      ring_nf
      rw [Real.sq_sqrt hV]
      ring

theorem weightedWaveCorrection_relative_difference_le {w : ℝ → ℂ} (hw : Integrable w)
    (huw : Integrable (fun u => ‖w u‖ * |u|)) {A B E E' J : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hC : IsHilbertSchmidt (A * J - J * A)) (hE : IsHilbertSchmidt E)
    (hC' : IsHilbertSchmidt (B * J - J * B)) (hE' : IsHilbertSchmidt E')
    {M V s : ℝ} (hM : 0 ≤ M) (hV : 0 ≤ V) (hs : 0 ≤ s)
    (hbC : hilbertSchmidtNorm (A * J - J * A) ^ 2 ≤ M * V)
    (hbE : hilbertSchmidtNorm E ^ 2 ≤ M * V)
    (hbE' : hilbertSchmidtNorm E' ^ 2 ≤ M * V)
    (hbΔC : hilbertSchmidtNorm ((B * J - J * B) - (A * J - J * A)) ^ 2 ≤ s ^ 2 * V)
    (hbΔE : hilbertSchmidtNorm (E' - E) ^ 2 ≤ s ^ 2 * V)
    (hbA : ‖B - A‖ ≤ s ^ 2) :
    ‖weightedWaveCorrection w B E' J hC' hE' - weightedWaveCorrection w A E J hC hE‖ ≤
      relativeWaveModulus (∫ u, ‖w u‖) (∫ u, ‖w u‖ * |u|) M s * V := by
  have hCbound := hilbertSchmidtNorm_le_sqrt_product hM hbC
  have hEbound := hilbertSchmidtNorm_le_sqrt_product hM hbE
  have hE'bound := hilbertSchmidtNorm_le_sqrt_product hM hbE'
  have hΔCbound := hilbertSchmidtNorm_le_scale_sqrt hs hbΔC
  have hΔEbound := hilbertSchmidtNorm_le_scale_sqrt hs hbΔE
  have hI₀ : 0 ≤ ∫ u, ‖w u‖ := integral_nonneg fun _ => norm_nonneg _
  have hI₁ : 0 ≤ ∫ u, ‖w u‖ * |u| :=
    integral_nonneg fun u => mul_nonneg (norm_nonneg _) (abs_nonneg u)
  apply (weightedWaveCorrection_sub_norm_le hw huw hA hB hC hE hC' hE').trans
  calc
    _ ≤ (∫ u, ‖w u‖) *
          ((s * Real.sqrt V) * (Real.sqrt M * Real.sqrt V) +
            (Real.sqrt M * Real.sqrt V) * (s * Real.sqrt V)) / 2 +
        (∫ u, ‖w u‖ * |u|) * s ^ 2 *
          (Real.sqrt M * Real.sqrt V) * (Real.sqrt M * Real.sqrt V) / 2 := by
      gcongr <;> exact hilbertSchmidtNorm_nonneg _
    _ = ((∫ u, ‖w u‖) * (Real.sqrt M * s) +
        (∫ u, ‖w u‖ * |u|) * M * s ^ 2 / 2) * V := by
      ring_nf
      rw [Real.sq_sqrt hV, Real.sq_sqrt hM]
      ring
    _ ≤ _ := by
      dsimp only [relativeWaveModulus]
      gcongr
      exact le_add_of_nonneg_right (div_nonneg (sq_nonneg s) (by norm_num))

end HighDimensionalNeumannPolya
