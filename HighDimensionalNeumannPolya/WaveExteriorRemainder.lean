module

public import HighDimensionalNeumannPolya.WaveCompressedLinear
public import HighDimensionalNeumannPolya.WaveIntertwiner

/-!
The nuclear double Duhamel integral for an arbitrary exterior
intertwiner. The two generators are distinct. Its bound involves only
the Hilbert--Schmidt defect, not the norms of the generators.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

def waveExteriorIntegrand (A b C : H →L[ℂ] H) (hC : IsHilbertSchmidt C)
    (u r s : ℝ) : TraceOperator H H :=
  TraceOperator.compRight (operatorWave b (r * u))
    (TraceOperator.compLeft (operatorWave b ((1 - s) * (1 - r) * u))
      (hilbertSchmidtSandwich hC.adjoint hC
        (operatorWave A (s * (1 - r) * u))))

@[simp] theorem waveExteriorIntegrand_operator
    (A b C : H →L[ℂ] H) (hC : IsHilbertSchmidt C) (u r s : ℝ) :
    (waveExteriorIntegrand A b C hC u r s).operator =
      operatorWave b ((1 - s) * (1 - r) * u) * C.adjoint *
        operatorWave A (s * (1 - r) * u) * C * operatorWave b (r * u) := by
  simp only [waveExteriorIntegrand, TraceOperator.compRight_operator,
    TraceOperator.compLeft_operator, hilbertSchmidtSandwich_operator,
    ← ContinuousLinearMap.mul_def, mul_assoc]

theorem waveExteriorIntegrand_continuous
    (A b C : H →L[ℂ] H) (hC : IsHilbertSchmidt C) :
    Continuous (fun p : (ℝ × ℝ) × ℝ =>
      waveExteriorIntegrand A b C hC p.1.1 p.1.2 p.2) := by
  unfold waveExteriorIntegrand
  apply TraceOperator.continuous_compRight
  · exact (operatorWave_continuous b).comp
      ((continuous_fst.snd).mul (continuous_fst.fst))
  apply TraceOperator.continuous_compLeft
  · exact (operatorWave_continuous b).comp
      (((continuous_const.sub continuous_snd).mul
        (continuous_const.sub (continuous_fst.snd))).mul (continuous_fst.fst))
  exact (hilbertSchmidtSandwich hC.adjoint hC).continuous.comp
    ((operatorWave_continuous A).comp
      ((continuous_snd.mul (continuous_const.sub (continuous_fst.snd))).mul
        (continuous_fst.fst)))

theorem waveExteriorIntegrand_norm_le {A b C : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hb : IsSelfAdjoint b) (hC : IsHilbertSchmidt C)
    (u r s : ℝ) :
    ‖waveExteriorIntegrand A b C hC u r s‖ ≤ hilbertSchmidtNorm C ^ 2 := by
  let T := hilbertSchmidtSandwich hC.adjoint hC (operatorWave A (s * (1 - r) * u))
  have hT : ‖T‖ ≤ hilbertSchmidtNorm C ^ 2 := by
    apply (norm_hilbertSchmidtSandwich_le hC.adjoint hC _).trans
    rw [hilbertSchmidtNorm_adjoint]
    calc
      _ ≤ 1 * hilbertSchmidtNorm C * hilbertSchmidtNorm C := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (norm_operatorWave_le hA _)
            (hilbertSchmidtNorm_nonneg C)) (hilbertSchmidtNorm_nonneg C)
      _ = _ := by ring
  have hL : ‖TraceOperator.compLeft
      (operatorWave b ((1 - s) * (1 - r) * u)) T‖ ≤ hilbertSchmidtNorm C ^ 2 := by
    apply (traceNorm_comp_left_le T.traceClass _).trans
    change ‖operatorWave b _‖ * ‖T‖ ≤ _
    calc
      _ ≤ 1 * (hilbertSchmidtNorm C ^ 2) := by
        gcongr
        exact norm_operatorWave_le hb _
      _ = _ := one_mul _
  apply (traceNorm_comp_right_le
    (TraceOperator.compLeft (operatorWave b _) T).traceClass _).trans
  change ‖operatorWave b (r * u)‖ *
    ‖TraceOperator.compLeft (operatorWave b _) T‖ ≤ _
  calc
    _ ≤ 1 * (hilbertSchmidtNorm C ^ 2) := by
      gcongr
      exact norm_operatorWave_le hb _
    _ = _ := one_mul _

def waveExteriorInner (A b C : H →L[ℂ] H) (hC : IsHilbertSchmidt C)
    (u r : ℝ) : TraceOperator H H :=
  ∫ s in (0 : ℝ)..1, waveExteriorIntegrand A b C hC u r s

theorem waveExteriorInner_continuous
    (A b C : H →L[ℂ] H) (hC : IsHilbertSchmidt C) :
    Continuous (fun p : ℝ × ℝ => waveExteriorInner A b C hC p.1 p.2) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (waveExteriorIntegrand_continuous A b C hC) 0 1

theorem waveExteriorInner_norm_le {A b C : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hb : IsSelfAdjoint b) (hC : IsHilbertSchmidt C)
    (u r : ℝ) :
    ‖waveExteriorInner A b C hC u r‖ ≤ hilbertSchmidtNorm C ^ 2 := by
  simpa only [waveExteriorInner, sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := 1) (fun s _ => waveExteriorIntegrand_norm_le hA hb hC u r s)

theorem waveExteriorInner_operator (A b C : H →L[ℂ] H)
    (hC : IsHilbertSchmidt C) (u r : ℝ) :
    (waveExteriorInner A b C hC u r).operator =
      ∫ s in (0 : ℝ)..1,
        operatorWave b ((1 - s) * (1 - r) * u) * C.adjoint *
          operatorWave A (s * (1 - r) * u) * C * operatorWave b (r * u) := by
  rw [waveExteriorInner, traceOperator_intervalIntegral]
  · simp only [waveExteriorIntegrand_operator]
  · have hm : Continuous (fun s : ℝ => ((u, r), s)) :=
      continuous_const.prodMk continuous_id
    exact ((waveExteriorIntegrand_continuous A b C hC).comp hm).intervalIntegrable _ _

theorem waveExteriorInner_duhamel {A b : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hb : IsSelfAdjoint b)
    (J : H →L[ℂ] H) (hC : IsHilbertSchmidt (A * J - J * b)) (u r : ℝ) :
    (J.adjoint * operatorWave A ((1 - r) * u) -
        operatorWave b ((1 - r) * u) * J.adjoint) *
        (A * J - J * b) * operatorWave b (r * u) =
      (((((1 - r) * u : ℝ) : ℂ) * Complex.I)) •
        (waveExteriorInner A b (A * J - J * b) hC u r).operator := by
  have he : b * J.adjoint - J.adjoint * A = -(A * J - J * b).adjoint := by
    change b.comp J.adjoint - J.adjoint.comp A = -(A.comp J - J.comp b).adjoint
    rw [map_sub, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      hA.adjoint_eq, hb.adjoint_eq]
    abel
  have h := operatorWave_intertwiner_duhamel b A J.adjoint ((1 - r) * u)
  rw [he] at h
  have hrev : J.adjoint * operatorWave A ((1 - r) * u) -
      operatorWave b ((1 - r) * u) * J.adjoint =
      ((((1 - r) * u : ℝ) : ℂ) * Complex.I) •
        ∫ s in (0 : ℝ)..1,
          operatorWave b ((1 - s) * ((1 - r) * u)) *
            (A * J - J * b).adjoint * operatorWave A (s * ((1 - r) * u)) := by
    simp only [mul_neg, neg_mul, intervalIntegral.integral_neg, smul_neg] at h
    simpa only [neg_sub, neg_neg] using congrArg Neg.neg h
  have hc : Continuous (fun s : ℝ =>
      operatorWave b ((1 - s) * ((1 - r) * u)) *
        (A * J - J * b).adjoint * operatorWave A (s * ((1 - r) * u))) :=
    (((operatorWave_continuous b).comp
      ((continuous_const.sub continuous_id).mul continuous_const)).mul continuous_const).mul
        ((operatorWave_continuous A).comp (continuous_id.mul continuous_const))
  rw [hrev, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
    operator_intervalIntegral_mul_right (hc.intervalIntegrable 0 1),
    operator_intervalIntegral_mul_right
      (f := fun s : ℝ =>
        operatorWave b ((1 - s) * ((1 - r) * u)) *
          (A * J - J * b).adjoint * operatorWave A (s * ((1 - r) * u)) * (A * J - J * b))
      ((hc.mul (continuous_const (y := A * J - J * b))).intervalIntegrable 0 1),
    waveExteriorInner_operator]
  simp only [mul_assoc]

def waveExteriorNormalized (A b C : H →L[ℂ] H) (hC : IsHilbertSchmidt C)
    (u : ℝ) : TraceOperator H H :=
  ∫ r in (0 : ℝ)..1, ((1 - r : ℝ) : ℂ) • waveExteriorInner A b C hC u r

theorem waveExteriorNormalized_continuous
    (A b C : H →L[ℂ] H) (hC : IsHilbertSchmidt C) :
    Continuous (waveExteriorNormalized A b C hC) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_snd)).smul
      (waveExteriorInner_continuous A b C hC)) 0 1

theorem waveExteriorNormalized_norm_le {A b C : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hb : IsSelfAdjoint b) (hC : IsHilbertSchmidt C) (u : ℝ) :
    ‖waveExteriorNormalized A b C hC u‖ ≤ hilbertSchmidtNorm C ^ 2 / 2 := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le
    (a := 0) (b := 1) (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    (f := fun r : ℝ => ((1 - r : ℝ) : ℂ) • waveExteriorInner A b C hC u r)
    (g := fun r : ℝ => (1 - r) * hilbertSchmidtNorm C ^ 2)
    (Filter.Eventually.of_forall (fun r hr => by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hr.2)]
      exact mul_le_mul_of_nonneg_left (waveExteriorInner_norm_le hA hb hC u r)
        (sub_nonneg.mpr hr.2)))
    (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1)
  change ‖∫ r in (0 : ℝ)..1,
    ((1 - r : ℝ) : ℂ) • waveExteriorInner A b C hC u r‖ ≤ _
  convert hi using 1
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ))
      (g := fun x : ℝ => x) intervalIntegrable_const
      (continuous_id.intervalIntegrable 0 1),
    intervalIntegral.integral_const, integral_id]
  norm_num
  ring

end HighDimensionalNeumannPolya
