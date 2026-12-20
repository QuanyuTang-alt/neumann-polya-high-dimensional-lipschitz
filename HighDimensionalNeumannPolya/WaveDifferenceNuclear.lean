module

public import HighDimensionalNeumannPolya.WaveDifference

/-!
One Duhamel difference multiplied by a second Hilbert--Schmidt
factor. These are nuclear integrals with a bound independent of
the norms of the self-adjoint generators and the wave frequency.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

theorem norm_nuclear_hilbertSchmidt_sandwich_le {F D : H →L[ℂ] H}
    (hF : IsHilbertSchmidt F) (hD : IsHilbertSchmidt D)
    {L W R : H →L[ℂ] H} (hL : ‖L‖ ≤ 1) (hW : ‖W‖ ≤ 1) (hR : ‖R‖ ≤ 1) :
    ‖TraceOperator.compRight R (TraceOperator.compLeft L
      (hilbertSchmidtSandwich hF hD W))‖ ≤ hilbertSchmidtNorm F * hilbertSchmidtNorm D := by
  have hnF := hilbertSchmidtNorm_nonneg F
  have hnD := hilbertSchmidtNorm_nonneg D
  have hmid : ‖hilbertSchmidtSandwich hF hD W‖ ≤
      hilbertSchmidtNorm F * hilbertSchmidtNorm D := by
    apply (norm_hilbertSchmidtSandwich_le hF hD W).trans
    calc
      _ ≤ 1 * hilbertSchmidtNorm F * hilbertSchmidtNorm D := by
        gcongr
      _ = _ := by ring
  have hleft : ‖TraceOperator.compLeft L (hilbertSchmidtSandwich hF hD W)‖ ≤
      hilbertSchmidtNorm F * hilbertSchmidtNorm D := by
    apply (traceNorm_comp_left_le (hilbertSchmidtSandwich hF hD W).traceClass L).trans
    change ‖L‖ * ‖hilbertSchmidtSandwich hF hD W‖ ≤ _
    calc
      _ ≤ 1 * (hilbertSchmidtNorm F * hilbertSchmidtNorm D) := by gcongr
      _ = _ := one_mul _
  apply (traceNorm_comp_right_le
    (TraceOperator.compLeft L (hilbertSchmidtSandwich hF hD W)).traceClass R).trans
  change ‖R‖ * ‖TraceOperator.compLeft L (hilbertSchmidtSandwich hF hD W)‖ ≤ _
  calc
    _ ≤ 1 * (hilbertSchmidtNorm F * hilbertSchmidtNorm D) := by gcongr
    _ = _ := one_mul _

def waveDifferenceLeftIntegrand (A B D : H →L[ℂ] H)
    (hF : IsHilbertSchmidt (B - A)) (hD : IsHilbertSchmidt D) (u s : ℝ) :
    TraceOperator H H :=
  TraceOperator.compLeft (operatorWave B ((1 - s) * u))
    (hilbertSchmidtSandwich hF hD (operatorWave A (s * u)))

def waveDifferenceRightIntegrand (A B D : H →L[ℂ] H)
    (hF : IsHilbertSchmidt (B - A)) (hD : IsHilbertSchmidt D) (u s : ℝ) :
    TraceOperator H H :=
  TraceOperator.compRight (operatorWave A (s * u))
    (hilbertSchmidtSandwich hD hF (operatorWave B ((1 - s) * u)))

@[simp] theorem waveDifferenceLeftIntegrand_operator (A B D : H →L[ℂ] H)
    (hF : IsHilbertSchmidt (B - A)) (hD : IsHilbertSchmidt D) (u s : ℝ) :
    (waveDifferenceLeftIntegrand A B D hF hD u s).operator =
      operatorWave B ((1 - s) * u) * (B - A) * operatorWave A (s * u) * D := by
  simp only [waveDifferenceLeftIntegrand, TraceOperator.compLeft_operator,
    hilbertSchmidtSandwich_operator, ← ContinuousLinearMap.mul_def, mul_assoc]

@[simp] theorem waveDifferenceRightIntegrand_operator (A B D : H →L[ℂ] H)
    (hF : IsHilbertSchmidt (B - A)) (hD : IsHilbertSchmidt D) (u s : ℝ) :
    (waveDifferenceRightIntegrand A B D hF hD u s).operator =
      D * operatorWave B ((1 - s) * u) * (B - A) * operatorWave A (s * u) := by
  simp only [waveDifferenceRightIntegrand, TraceOperator.compRight_operator,
    hilbertSchmidtSandwich_operator, ← ContinuousLinearMap.mul_def, mul_assoc]

theorem waveDifferenceLeftIntegrand_continuous (A B D : H →L[ℂ] H)
    (hF : IsHilbertSchmidt (B - A)) (hD : IsHilbertSchmidt D) :
    Continuous (fun p : ℝ × ℝ => waveDifferenceLeftIntegrand A B D hF hD p.1 p.2) := by
  unfold waveDifferenceLeftIntegrand
  apply TraceOperator.continuous_compLeft
  · exact (operatorWave_continuous B).comp
      ((continuous_const.sub continuous_snd).mul continuous_fst)
  exact (hilbertSchmidtSandwich hF hD).continuous.comp
    ((operatorWave_continuous A).comp (continuous_snd.mul continuous_fst))

theorem waveDifferenceRightIntegrand_continuous (A B D : H →L[ℂ] H)
    (hF : IsHilbertSchmidt (B - A)) (hD : IsHilbertSchmidt D) :
    Continuous (fun p : ℝ × ℝ => waveDifferenceRightIntegrand A B D hF hD p.1 p.2) := by
  unfold waveDifferenceRightIntegrand
  apply TraceOperator.continuous_compRight
  · exact (operatorWave_continuous A).comp (continuous_snd.mul continuous_fst)
  exact (hilbertSchmidtSandwich hD hF).continuous.comp
    ((operatorWave_continuous B).comp
      ((continuous_const.sub continuous_snd).mul continuous_fst))

theorem waveDifferenceLeftIntegrand_norm_le {A B D : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hF : IsHilbertSchmidt (B - A)) (hD : IsHilbertSchmidt D) (u s : ℝ) :
    ‖waveDifferenceLeftIntegrand A B D hF hD u s‖ ≤
      hilbertSchmidtNorm (B - A) * hilbertSchmidtNorm D := by
  unfold waveDifferenceLeftIntegrand
  have hmid := (norm_hilbertSchmidtSandwich_le hF hD (operatorWave A (s * u))).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (norm_operatorWave_le hA _)
        (hilbertSchmidtNorm_nonneg _)) (hilbertSchmidtNorm_nonneg _))
  simp only [one_mul] at hmid
  apply (traceNorm_comp_left_le (hilbertSchmidtSandwich hF hD _).traceClass _).trans
  change ‖operatorWave B _‖ * ‖hilbertSchmidtSandwich hF hD _‖ ≤ _
  calc
    _ ≤ 1 * (hilbertSchmidtNorm (B - A) * hilbertSchmidtNorm D) := by
      gcongr
      exact norm_operatorWave_le hB _
    _ = _ := one_mul _

theorem waveDifferenceRightIntegrand_norm_le {A B D : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hF : IsHilbertSchmidt (B - A)) (hD : IsHilbertSchmidt D) (u s : ℝ) :
    ‖waveDifferenceRightIntegrand A B D hF hD u s‖ ≤
      hilbertSchmidtNorm (B - A) * hilbertSchmidtNorm D := by
  unfold waveDifferenceRightIntegrand
  have hmid := (norm_hilbertSchmidtSandwich_le hD hF (operatorWave B ((1 - s) * u))).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (norm_operatorWave_le hB _)
        (hilbertSchmidtNorm_nonneg _)) (hilbertSchmidtNorm_nonneg _))
  simp only [one_mul] at hmid
  apply (traceNorm_comp_right_le (hilbertSchmidtSandwich hD hF _).traceClass _).trans
  change ‖operatorWave A _‖ * ‖hilbertSchmidtSandwich hD hF _‖ ≤ _
  calc
    _ ≤ 1 * (hilbertSchmidtNorm D * hilbertSchmidtNorm (B - A)) := by
      gcongr
      exact norm_operatorWave_le hA _
    _ = _ := by ring

def waveDifferenceLeft (A B D : H →L[ℂ] H)
    (hF : IsHilbertSchmidt (B - A)) (hD : IsHilbertSchmidt D) (u : ℝ) :
    TraceOperator H H :=
  ∫ s in (0 : ℝ)..1, waveDifferenceLeftIntegrand A B D hF hD u s

def waveDifferenceRight (A B D : H →L[ℂ] H)
    (hF : IsHilbertSchmidt (B - A)) (hD : IsHilbertSchmidt D) (u : ℝ) :
    TraceOperator H H :=
  ∫ s in (0 : ℝ)..1, waveDifferenceRightIntegrand A B D hF hD u s

theorem waveDifferenceLeft_continuous (A B D : H →L[ℂ] H)
    (hF : IsHilbertSchmidt (B - A)) (hD : IsHilbertSchmidt D) :
    Continuous (waveDifferenceLeft A B D hF hD) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (waveDifferenceLeftIntegrand_continuous A B D hF hD) 0 1

theorem waveDifferenceRight_continuous (A B D : H →L[ℂ] H)
    (hF : IsHilbertSchmidt (B - A)) (hD : IsHilbertSchmidt D) :
    Continuous (waveDifferenceRight A B D hF hD) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (waveDifferenceRightIntegrand_continuous A B D hF hD) 0 1

theorem waveDifferenceLeft_norm_le {A B D : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hF : IsHilbertSchmidt (B - A)) (hD : IsHilbertSchmidt D) (u : ℝ) :
    ‖waveDifferenceLeft A B D hF hD u‖ ≤
      hilbertSchmidtNorm (B - A) * hilbertSchmidtNorm D := by
  simpa only [waveDifferenceLeft, sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (fun s _ => waveDifferenceLeftIntegrand_norm_le hA hB hF hD u s)

theorem waveDifferenceRight_norm_le {A B D : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hF : IsHilbertSchmidt (B - A)) (hD : IsHilbertSchmidt D) (u : ℝ) :
    ‖waveDifferenceRight A B D hF hD u‖ ≤
      hilbertSchmidtNorm (B - A) * hilbertSchmidtNorm D := by
  simpa only [waveDifferenceRight, sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (fun s _ => waveDifferenceRightIntegrand_norm_le hA hB hF hD u s)

theorem waveDifferenceLeft_operator_identity (A B D : H →L[ℂ] H)
    (hF : IsHilbertSchmidt (B - A)) (hD : IsHilbertSchmidt D) (u : ℝ) :
    ((u : ℂ) * Complex.I) • (waveDifferenceLeft A B D hF hD u).operator =
      (operatorWave B u - operatorWave A u) * D := by
  have hc : Continuous (fun s : ℝ =>
      operatorWave B ((1 - s) * u) * (B - A) * operatorWave A (s * u)) :=
    (((operatorWave_continuous B).comp
      ((continuous_const.sub continuous_id).mul continuous_const)).mul continuous_const).mul
        ((operatorWave_continuous A).comp (continuous_id.mul continuous_const))
  have ht : Continuous (fun s : ℝ => waveDifferenceLeftIntegrand A B D hF hD u s) :=
    (waveDifferenceLeftIntegrand_continuous A B D hF hD).comp
    (continuous_const.prodMk continuous_id : Continuous (fun s : ℝ => (u, s)))
  rw [waveDifferenceLeft, traceOperator_intervalIntegral (ht.intervalIntegrable 0 1)]
  simp_rw [waveDifferenceLeftIntegrand_operator]
  rw [← operator_intervalIntegral_mul_right (hc.intervalIntegrable 0 1) D,
    ← Algebra.smul_mul_assoc, ← operatorWave_duhamel]

theorem waveDifferenceRight_operator_identity (A B D : H →L[ℂ] H)
    (hF : IsHilbertSchmidt (B - A)) (hD : IsHilbertSchmidt D) (u : ℝ) :
    ((u : ℂ) * Complex.I) • (waveDifferenceRight A B D hF hD u).operator =
      D * (operatorWave B u - operatorWave A u) := by
  have hc : Continuous (fun s : ℝ =>
      operatorWave B ((1 - s) * u) * (B - A) * operatorWave A (s * u)) :=
    (((operatorWave_continuous B).comp
      ((continuous_const.sub continuous_id).mul continuous_const)).mul continuous_const).mul
        ((operatorWave_continuous A).comp (continuous_id.mul continuous_const))
  have hmap : Continuous (fun s : ℝ => (u, s)) := continuous_const.prodMk continuous_id
  have ht : Continuous (fun s : ℝ => waveDifferenceRightIntegrand A B D hF hD u s) := by
    convert (waveDifferenceRightIntegrand_continuous (H := H) A B D hF hD).comp hmap using 1
    rfl
  rw [waveDifferenceRight, traceOperator_intervalIntegral (ht.intervalIntegrable 0 1)]
  simp_rw [waveDifferenceRightIntegrand_operator]
  have hfactor : (∫ s in (0 : ℝ)..1,
      D * operatorWave B ((1 - s) * u) * (B - A) * operatorWave A (s * u)) =
      D * (∫ s in (0 : ℝ)..1,
        operatorWave B ((1 - s) * u) * (B - A) * operatorWave A (s * u)) := by
    simpa only [mul_assoc] using
      (operator_intervalIntegral_mul_left (hc.intervalIntegrable 0 1) D).symm
  rw [hfactor, ← Algebra.mul_smul_comm, ← operatorWave_duhamel]

end HighDimensionalNeumannPolya
