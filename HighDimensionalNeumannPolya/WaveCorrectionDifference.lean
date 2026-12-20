module

public import HighDimensionalNeumannPolya.WaveGeneratorDifference

/-!
Joint continuity of the actual nuclear commutator correction.
Two Hilbert--Schmidt factors are varied directly. All remaining
differences are unitary telescopes of the free generator.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

def nuclearPair (C E : H →L[ℂ] H) (hC : IsHilbertSchmidt C) (hE : IsHilbertSchmidt E)
    (L W : H →L[ℂ] H) : TraceOperator H H :=
  TraceOperator.compLeft L (hilbertSchmidtSandwich hC hE W)

theorem nuclearPair_norm_le (C E : H →L[ℂ] H)
    (hC : IsHilbertSchmidt C) (hE : IsHilbertSchmidt E) (L W : H →L[ℂ] H) :
    ‖nuclearPair C E hC hE L W‖ ≤
      ‖L‖ * ‖W‖ * hilbertSchmidtNorm C * hilbertSchmidtNorm E := by
  apply (traceNorm_comp_left_le (hilbertSchmidtSandwich hC hE W).traceClass L).trans
  change ‖L‖ * ‖hilbertSchmidtSandwich hC hE W‖ ≤ _
  exact (mul_le_mul_of_nonneg_left (norm_hilbertSchmidtSandwich_le hC hE W)
    (norm_nonneg _)).trans_eq (by ring)

theorem nuclearPair_sub (C E C' E' : H →L[ℂ] H)
    (hC : IsHilbertSchmidt C) (hE : IsHilbertSchmidt E)
    (hC' : IsHilbertSchmidt C') (hE' : IsHilbertSchmidt E')
    (L W L' W' : H →L[ℂ] H) :
    nuclearPair C' E' hC' hE' L' W' - nuclearPair C E hC hE L W =
      nuclearPair (C' - C) E' (hC'.sub hC) hE' L' W' +
        nuclearPair C (E' - E) hC (hE'.sub hE) L' W' +
        nuclearPair C E hC hE (L' - L) W' +
        nuclearPair C E hC hE L (W' - W) := by
  apply TraceOperator.ext
  simp only [nuclearPair, TraceOperator.operator_sub, TraceOperator.operator_add,
    TraceOperator.compLeft_operator, hilbertSchmidtSandwich_operator,
    ← ContinuousLinearMap.mul_def]
  noncomm_ring

theorem nuclearPair_sub_norm_le (C E C' E' : H →L[ℂ] H)
    (hC : IsHilbertSchmidt C) (hE : IsHilbertSchmidt E)
    (hC' : IsHilbertSchmidt C') (hE' : IsHilbertSchmidt E')
    {L W L' W' : H →L[ℂ] H}
    (hL : ‖L‖ ≤ 1) (hL' : ‖L'‖ ≤ 1) (hW' : ‖W'‖ ≤ 1) :
    ‖nuclearPair C' E' hC' hE' L' W' - nuclearPair C E hC hE L W‖ ≤
      hilbertSchmidtNorm (C' - C) * hilbertSchmidtNorm E' +
        hilbertSchmidtNorm C * hilbertSchmidtNorm (E' - E) +
        (‖L' - L‖ + ‖W' - W‖) * hilbertSchmidtNorm C * hilbertSchmidtNorm E := by
  rw [nuclearPair_sub]
  let T₁ := nuclearPair (C' - C) E' (hC'.sub hC) hE' L' W'
  let T₂ := nuclearPair C (E' - E) hC (hE'.sub hE) L' W'
  let T₃ := nuclearPair C E hC hE (L' - L) W'
  let T₄ := nuclearPair C E hC hE L (W' - W)
  change ‖T₁ + T₂ + T₃ + T₄‖ ≤ _
  have hn : ‖T₁ + T₂ + T₃ + T₄‖ ≤ ‖T₁‖ + ‖T₂‖ + ‖T₃‖ + ‖T₄‖ := by
    apply (norm_add_le (T₁ + T₂ + T₃) T₄).trans
    apply (add_le_add ((norm_add_le (T₁ + T₂) T₃).trans
      (add_le_add (norm_add_le T₁ T₂) le_rfl)) le_rfl)
  apply hn.trans
  apply (add_le_add (add_le_add (add_le_add
    (nuclearPair_norm_le _ _ (hC'.sub hC) hE' L' W')
    (nuclearPair_norm_le _ _ hC (hE'.sub hE) L' W'))
    (nuclearPair_norm_le _ _ hC hE (L' - L) W'))
    (nuclearPair_norm_le _ _ hC hE L (W' - W))).trans
  calc
    _ ≤ 1 * 1 * hilbertSchmidtNorm (C' - C) * hilbertSchmidtNorm E' +
        1 * 1 * hilbertSchmidtNorm C * hilbertSchmidtNorm (E' - E) +
        ‖L' - L‖ * 1 * hilbertSchmidtNorm C * hilbertSchmidtNorm E +
        1 * ‖W' - W‖ * hilbertSchmidtNorm C * hilbertSchmidtNorm E := by
      gcongr <;> exact hilbertSchmidtNorm_nonneg _
    _ = _ := by ring

omit [SeparableSpace H] in
theorem norm_unitary_product_sub_le {L W L' W' : H →L[ℂ] H}
    (hL : ‖L‖ ≤ 1) (hW' : ‖W'‖ ≤ 1) :
    ‖L' * W' - L * W‖ ≤ ‖L' - L‖ + ‖W' - W‖ := by
  have he : L' * W' - L * W = (L' - L) * W' + L * (W' - W) := by noncomm_ring
  rw [he]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans
  calc
    _ ≤ ‖L' - L‖ * 1 + 1 * ‖W' - W‖ := by gcongr
    _ = _ := by ring

theorem waveCorrectionIntegrand_sub_norm_le {A B E E' J : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hC : IsHilbertSchmidt (A * J - J * A)) (hE : IsHilbertSchmidt E)
    (hC' : IsHilbertSchmidt (B * J - J * B)) (hE' : IsHilbertSchmidt E')
    (u : ℝ) {r s : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (hs : s ∈ Ioc (0 : ℝ) 1) :
    ‖waveCorrectionIntegrand B E' J hC' hE' u r s -
      waveCorrectionIntegrand A E J hC hE u r s‖ ≤
      hilbertSchmidtNorm ((B * J - J * B) - (A * J - J * A)) * hilbertSchmidtNorm E' +
        hilbertSchmidtNorm (A * J - J * A) * hilbertSchmidtNorm (E' - E) +
        |u| * ‖B - A‖ * hilbertSchmidtNorm (A * J - J * A) * hilbertSchmidtNorm E := by
  have htime₁ : |(1 - s) * r * u| = (1 - s) * r * |u| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_nonneg hr.1.le]
  have htime₂ : |s * r * u| = s * r * |u| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hs.1.le, abs_of_nonneg hr.1.le]
  have htime₃ : |(1 - r) * u| = (1 - r) * |u| := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hr.2)]
  have h₁ := norm_operatorWave_sub_le hA hB ((1 - s) * r * u)
  rw [htime₁] at h₁
  have h₂ := norm_operatorWave_sub_le hA hB (s * r * u)
  rw [htime₂] at h₂
  have h₃ := norm_operatorWave_sub_le hA hB ((1 - r) * u)
  rw [htime₃] at h₃
  have hW' : ‖operatorWave B (s * r * u) * operatorWave B ((1 - r) * u)‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_mul (norm_operatorWave_le hB _)
      (norm_operatorWave_le hB _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hW := (norm_unitary_product_sub_le (norm_operatorWave_le hA (s * r * u))
    (norm_operatorWave_le hB ((1 - r) * u))).trans (add_le_add h₂ h₃)
  change ‖nuclearPair (B * J - J * B) E' hC' hE' (operatorWave B ((1 - s) * r * u))
      (operatorWave B (s * r * u) * operatorWave B ((1 - r) * u)) -
    nuclearPair (A * J - J * A) E hC hE (operatorWave A ((1 - s) * r * u))
      (operatorWave A (s * r * u) * operatorWave A ((1 - r) * u))‖ ≤ _
  apply (nuclearPair_sub_norm_le _ _ _ _ hC hE hC' hE'
    (norm_operatorWave_le hA _) (norm_operatorWave_le hB _) hW').trans
  calc
    _ ≤ hilbertSchmidtNorm ((B * J - J * B) - (A * J - J * A)) * hilbertSchmidtNorm E' +
        hilbertSchmidtNorm (A * J - J * A) * hilbertSchmidtNorm (E' - E) +
        ((1 - s) * r * |u| * ‖B - A‖ +
          (s * r * |u| * ‖B - A‖ + (1 - r) * |u| * ‖B - A‖)) *
            hilbertSchmidtNorm (A * J - J * A) * hilbertSchmidtNorm E := by
      gcongr <;> exact hilbertSchmidtNorm_nonneg _
    _ = _ := by ring

theorem waveCorrectionInner_sub_norm_le {A B E E' J : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hC : IsHilbertSchmidt (A * J - J * A)) (hE : IsHilbertSchmidt E)
    (hC' : IsHilbertSchmidt (B * J - J * B)) (hE' : IsHilbertSchmidt E')
    (u : ℝ) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    ‖waveCorrectionInner B E' J hC' hE' u r -
      waveCorrectionInner A E J hC hE u r‖ ≤
      hilbertSchmidtNorm ((B * J - J * B) - (A * J - J * A)) * hilbertSchmidtNorm E' +
        hilbertSchmidtNorm (A * J - J * A) * hilbertSchmidtNorm (E' - E) +
        |u| * ‖B - A‖ * hilbertSchmidtNorm (A * J - J * A) * hilbertSchmidtNorm E := by
  have hmap : Continuous (fun s : ℝ => ((u, r), s)) :=
    continuous_const.prodMk continuous_id
  have hc (D F : H →L[ℂ] H) (hD : IsHilbertSchmidt (D * J - J * D))
      (hF : IsHilbertSchmidt F) :
      Continuous (fun s : ℝ => waveCorrectionIntegrand D F J hD hF u r s) := by
    convert (waveCorrectionIntegrand_continuous (H := H) D F J hD hF).comp hmap using 1
    rfl
  rw [waveCorrectionInner, waveCorrectionInner,
    ← intervalIntegral.integral_sub
      (f := fun s : ℝ => waveCorrectionIntegrand B E' J hC' hE' u r s)
      (g := fun s : ℝ => waveCorrectionIntegrand A E J hC hE u r s)
      ((hc B E' hC' hE').intervalIntegrable 0 1)
      ((hc A E hC hE).intervalIntegrable 0 1)]
  simpa only [sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (fun s hs => waveCorrectionIntegrand_sub_norm_le hA hB hC hE hC' hE' u hr
        (by simpa only [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hs))

theorem waveCorrectionNormalized_sub_norm_le {A B E E' J : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hC : IsHilbertSchmidt (A * J - J * A)) (hE : IsHilbertSchmidt E)
    (hC' : IsHilbertSchmidt (B * J - J * B)) (hE' : IsHilbertSchmidt E')
    (u : ℝ) :
    ‖waveCorrectionNormalized B E' J hC' hE' u -
      waveCorrectionNormalized A E J hC hE u‖ ≤
      (hilbertSchmidtNorm ((B * J - J * B) - (A * J - J * A)) * hilbertSchmidtNorm E' +
        hilbertSchmidtNorm (A * J - J * A) * hilbertSchmidtNorm (E' - E) +
        |u| * ‖B - A‖ * hilbertSchmidtNorm (A * J - J * A) * hilbertSchmidtNorm E) / 2 := by
  have hmap : Continuous (fun r : ℝ => (u, r)) :=
    continuous_const.prodMk continuous_id
  have hc (D F : H →L[ℂ] H) (hD : IsHilbertSchmidt (D * J - J * D))
      (hF : IsHilbertSchmidt F) :
      Continuous (fun r : ℝ => (r : ℂ) • waveCorrectionInner D F J hD hF u r) := by
    have hi : Continuous (fun r : ℝ => waveCorrectionInner D F J hD hF u r) := by
      convert (waveCorrectionInner_continuous (H := H) D F J hD hF).comp hmap using 1
      rfl
    exact Complex.continuous_ofReal.smul hi
  rw [waveCorrectionNormalized, waveCorrectionNormalized,
    ← intervalIntegral.integral_sub
      (f := fun r : ℝ => (r : ℂ) • waveCorrectionInner B E' J hC' hE' u r)
      (g := fun r : ℝ => (r : ℂ) • waveCorrectionInner A E J hC hE u r)
      ((hc B E' hC' hE').intervalIntegrable 0 1) ((hc A E hC hE).intervalIntegrable 0 1)]
  simp_rw [← smul_sub]
  have hi := intervalIntegral.norm_integral_le_of_norm_le
    (a := 0) (b := 1) (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    (f := fun r : ℝ => (r : ℂ) •
      (waveCorrectionInner B E' J hC' hE' u r - waveCorrectionInner A E J hC hE u r))
    (g := fun r : ℝ => r *
      (hilbertSchmidtNorm ((B * J - J * B) - (A * J - J * A)) * hilbertSchmidtNorm E' +
        hilbertSchmidtNorm (A * J - J * A) * hilbertSchmidtNorm (E' - E) +
        |u| * ‖B - A‖ * hilbertSchmidtNorm (A * J - J * A) * hilbertSchmidtNorm E))
    (Filter.Eventually.of_forall (fun r hr => by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1.le]
      exact mul_le_mul_of_nonneg_left (waveCorrectionInner_sub_norm_le hA hB hC hE hC' hE' u hr)
        hr.1.le))
    ((continuous_id.mul continuous_const).intervalIntegrable 0 1)
  convert hi using 1
  rw [intervalIntegral.integral_mul_const, integral_id]
  norm_num
  ring

theorem weightedWaveCorrection_sub_norm_le {w : ℝ → ℂ} (hw : Integrable w)
    (huw : Integrable (fun u => ‖w u‖ * |u|)) {A B E E' J : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hC : IsHilbertSchmidt (A * J - J * A)) (hE : IsHilbertSchmidt E)
    (hC' : IsHilbertSchmidt (B * J - J * B)) (hE' : IsHilbertSchmidt E') :
    ‖weightedWaveCorrection w B E' J hC' hE' - weightedWaveCorrection w A E J hC hE‖ ≤
      (∫ u, ‖w u‖) *
        (hilbertSchmidtNorm ((B * J - J * B) - (A * J - J * A)) * hilbertSchmidtNorm E' +
          hilbertSchmidtNorm (A * J - J * A) * hilbertSchmidtNorm (E' - E)) / 2 +
      (∫ u, ‖w u‖ * |u|) * ‖B - A‖ *
        hilbertSchmidtNorm (A * J - J * A) * hilbertSchmidtNorm E / 2 := by
  let K := hilbertSchmidtNorm ((B * J - J * B) - (A * J - J * A)) * hilbertSchmidtNorm E' +
    hilbertSchmidtNorm (A * J - J * A) * hilbertSchmidtNorm (E' - E)
  let L := ‖B - A‖ * hilbertSchmidtNorm (A * J - J * A) * hilbertSchmidtNorm E
  have hi₁ : Integrable (fun u => ‖w u‖ * (K / 2)) := hw.norm.mul_const _
  have hi₂ : Integrable (fun u => (‖w u‖ * |u|) * (L / 2)) := huw.mul_const _
  rw [weightedWaveCorrection, weightedWaveCorrection,
    ← integral_sub (weightedWaveCorrection_integrable hw hB hC' hE')
      (weightedWaveCorrection_integrable hw hA hC hE)]
  simp_rw [← smul_sub]
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ u, ‖w u‖ * (K / 2) + (‖w u‖ * |u|) * (L / 2) := by
      apply integral_mono
        (by simpa only [Pi.sub_apply, ← smul_sub] using
          ((weightedWaveCorrection_integrable hw hB hC' hE').sub
            (weightedWaveCorrection_integrable hw hA hC hE)).norm)
        (hi₁.add hi₂)
      intro u
      dsimp only
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left
        (waveCorrectionNormalized_sub_norm_le hA hB hC hE hC' hE' u)
        (norm_nonneg _)).trans_eq (by dsimp only [K, L, Pi.add_apply]; ring)
    _ = _ := by
      rw [integral_add hi₁ hi₂, integral_mul_const, integral_mul_const]
      dsimp only [K, L]
      ring

end HighDimensionalNeumannPolya
