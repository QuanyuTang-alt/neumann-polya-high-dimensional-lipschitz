module

public import HighDimensionalNeumannPolya.OperatorWave
public import HighDimensionalNeumannPolya.HilbertSchmidtNorm
public import HighDimensionalNeumannPolya.TraceBilinear
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
The twice-Duhamel triangle is an actual nuclear Banach-space integral.
Its bound is quadratic in the Hilbert--Schmidt perturbation norm and
independent of the operator norms of the self-adjoint generators.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

def waveSecondIntegrand (A E : H →L[ℂ] H) (hE : IsHilbertSchmidt E)
    (u r s : ℝ) : TraceOperator H H :=
  TraceOperator.compRight (operatorWave A (r * u))
    (TraceOperator.compLeft (operatorWave (A + E) ((1 - s) * (1 - r) * u))
      (hilbertSchmidtSandwich hE hE (operatorWave A (s * (1 - r) * u))))

@[simp] theorem waveSecondIntegrand_operator (A E : H →L[ℂ] H)
    (hE : IsHilbertSchmidt E) (u r s : ℝ) :
    (waveSecondIntegrand A E hE u r s).operator =
      operatorWave (A + E) ((1 - s) * (1 - r) * u) * E *
        operatorWave A (s * (1 - r) * u) * E * operatorWave A (r * u) := by
  simp only [waveSecondIntegrand, TraceOperator.compRight_operator,
    TraceOperator.compLeft_operator, hilbertSchmidtSandwich_operator,
    ← ContinuousLinearMap.mul_def, mul_assoc]

theorem waveSecondIntegrand_continuous (A E : H →L[ℂ] H)
    (hE : IsHilbertSchmidt E) (u : ℝ) :
    Continuous (fun p : ℝ × ℝ => waveSecondIntegrand A E hE u p.1 p.2) := by
  unfold waveSecondIntegrand
  apply TraceOperator.continuous_compRight
  · exact (operatorWave_continuous A).comp (continuous_fst.mul continuous_const)
  apply TraceOperator.continuous_compLeft
  · exact (operatorWave_continuous (A + E)).comp
      (((continuous_const.sub continuous_snd).mul
        (continuous_const.sub continuous_fst)).mul continuous_const)
  exact (hilbertSchmidtSandwich hE hE).continuous.comp
    ((operatorWave_continuous A).comp
      ((continuous_snd.mul (continuous_const.sub continuous_fst)).mul continuous_const))

theorem waveSecondIntegrand_norm_le {A E : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hSAE : IsSelfAdjoint E) (hE : IsHilbertSchmidt E)
    (u r s : ℝ) :
    ‖waveSecondIntegrand A E hE u r s‖ ≤ hilbertSchmidtNorm E ^ 2 := by
  have hn := hilbertSchmidtNorm_nonneg E
  let T := hilbertSchmidtSandwich hE hE (operatorWave A (s * (1 - r) * u))
  have hT : ‖T‖ ≤ hilbertSchmidtNorm E ^ 2 := by
    apply (norm_hilbertSchmidtSandwich_le hE hE _).trans
    calc
      _ ≤ 1 * hilbertSchmidtNorm E * hilbertSchmidtNorm E := by
        gcongr
        exact norm_operatorWave_le hA _
      _ = _ := by ring
  have hL : ‖TraceOperator.compLeft
      (operatorWave (A + E) ((1 - s) * (1 - r) * u)) T‖ ≤ hilbertSchmidtNorm E ^ 2 := by
    apply (traceNorm_comp_left_le T.traceClass _).trans
    change ‖operatorWave (A + E) _‖ * ‖T‖ ≤ _
    calc
      _ ≤ 1 * (hilbertSchmidtNorm E ^ 2) := by
        gcongr
        exact norm_operatorWave_le (hA.add hSAE) _
      _ = _ := one_mul _
  apply (traceNorm_comp_right_le
    (TraceOperator.compLeft (operatorWave (A + E) _) T).traceClass _).trans
  change ‖operatorWave A (r * u)‖ *
    ‖TraceOperator.compLeft (operatorWave (A + E) _) T‖ ≤ _
  calc
    _ ≤ 1 * (hilbertSchmidtNorm E ^ 2) := by
      gcongr
      exact norm_operatorWave_le hA _
    _ = _ := one_mul _

def waveSecondInner (A E : H →L[ℂ] H) (hE : IsHilbertSchmidt E)
    (u r : ℝ) : TraceOperator H H :=
  ∫ s in (0 : ℝ)..1, waveSecondIntegrand A E hE u r s

theorem waveSecondInner_continuous (A E : H →L[ℂ] H)
    (hE : IsHilbertSchmidt E) (u : ℝ) :
    Continuous (waveSecondInner A E hE u) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (waveSecondIntegrand_continuous A E hE u) 0 1

theorem waveSecondInner_norm_le {A E : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hSAE : IsSelfAdjoint E) (hE : IsHilbertSchmidt E)
    (u r : ℝ) :
    ‖waveSecondInner A E hE u r‖ ≤ hilbertSchmidtNorm E ^ 2 := by
  simpa only [waveSecondInner, sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := 1) (fun s _ => waveSecondIntegrand_norm_le hA hSAE hE u r s)

def waveSecondRemainder (A E : H →L[ℂ] H) (hE : IsHilbertSchmidt E)
    (u : ℝ) : TraceOperator H H :=
  (((u : ℂ) * Complex.I) ^ 2) •
    ∫ r in (0 : ℝ)..1, ((1 - r : ℝ) : ℂ) • waveSecondInner A E hE u r

theorem waveSecondRemainder_norm_le {A E : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hSAE : IsSelfAdjoint E) (hE : IsHilbertSchmidt E)
    (u : ℝ) :
    ‖waveSecondRemainder A E hE u‖ ≤
      (u ^ 2 / 2) * (hilbertSchmidtSq E).toReal := by
  have hb : ‖∫ r in (0 : ℝ)..1,
      ((1 - r : ℝ) : ℂ) • waveSecondInner A E hE u r‖ ≤
      hilbertSchmidtNorm E ^ 2 / 2 := by
    have hg : IntervalIntegrable
        (fun r : ℝ => (1 - r) * hilbertSchmidtNorm E ^ 2) volume 0 1 :=
      ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable _ _
    have hi := intervalIntegral.norm_integral_le_of_norm_le
      (a := 0) (b := 1) (by norm_num : (0 : ℝ) ≤ 1)
      (f := fun r : ℝ => ((1 - r : ℝ) : ℂ) • waveSecondInner A E hE u r)
      (Filter.Eventually.of_forall (fun r hr => by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hr.2)]
        exact mul_le_mul_of_nonneg_left (waveSecondInner_norm_le hA hSAE hE u r)
          (sub_nonneg.mpr hr.2))) hg
    convert hi using 1
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ))
        (g := fun x : ℝ => x) intervalIntegrable_const
        (continuous_id.intervalIntegrable 0 1),
      intervalIntegral.integral_const, integral_id]
    norm_num
    ring
  have hz : ‖((u : ℂ) * Complex.I) ^ 2‖ = u ^ 2 := by
    rw [norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [waveSecondRemainder, norm_smul, hz]
  calc
    _ ≤ u ^ 2 * (hilbertSchmidtNorm E ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ = _ := by rw [hilbertSchmidtNorm_sq]; ring

omit [SeparableSpace H] in
theorem traceOperator_intervalIntegral {T : ℝ → TraceOperator H H} {a b : ℝ}
    (hT : IntervalIntegrable T volume a b) :
    (∫ r in a..b, T r).operator = ∫ r in a..b, (T r).operator :=
  (TraceOperator.inclusion.intervalIntegral_comp_comm hT).symm

theorem waveSecondInner_operator (A E : H →L[ℂ] H)
    (hE : IsHilbertSchmidt E) (u r : ℝ) :
    (waveSecondInner A E hE u r).operator =
      ∫ s in (0 : ℝ)..1,
        operatorWave (A + E) ((1 - s) * (1 - r) * u) * E *
          operatorWave A (s * (1 - r) * u) * E * operatorWave A (r * u) := by
  rw [waveSecondInner, traceOperator_intervalIntegral]
  · simp only [waveSecondIntegrand_operator]
  · exact ((waveSecondIntegrand_continuous A E hE u).comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable _ _

omit [SeparableSpace H] in
theorem operator_intervalIntegral_mul_right {f : ℝ → H →L[ℂ] H} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (C : H →L[ℂ] H) :
    (∫ s in a..b, f s) * C = ∫ s in a..b, f s * C := by
  simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] using
    (((ContinuousLinearMap.mul ℂ (H →L[ℂ] H)).flip C).intervalIntegral_comp_comm hf).symm

theorem waveSecondInner_duhamel (A E : H →L[ℂ] H)
    (hE : IsHilbertSchmidt E) (u r : ℝ) :
    (operatorWave (A + E) ((1 - r) * u) - operatorWave A ((1 - r) * u)) *
        E * operatorWave A (r * u) =
      (((((1 - r) * u : ℝ) : ℂ) * Complex.I)) •
        (waveSecondInner A E hE u r).operator := by
  have he : A + E - A = E := by abel
  have h := operatorWave_duhamel (A + E) A ((1 - r) * u)
  rw [he] at h
  have hc : Continuous (fun s : ℝ =>
      operatorWave (A + E) ((1 - s) * ((1 - r) * u)) *
        E * operatorWave A (s * ((1 - r) * u))) :=
    (((operatorWave_continuous (A + E)).comp
      ((continuous_const.sub continuous_id).mul continuous_const)).mul continuous_const).mul
        ((operatorWave_continuous A).comp (continuous_id.mul continuous_const))
  rw [h, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, mul_assoc,
    operator_intervalIntegral_mul_right (hc.intervalIntegrable 0 1),
    waveSecondInner_operator]
  simp only [mul_assoc]

theorem waveSecondRemainder_integral_operator (A E : H →L[ℂ] H)
    (hE : IsHilbertSchmidt E) (u : ℝ) :
    (waveSecondRemainder A E hE u).operator =
      (((u : ℂ) * Complex.I) ^ 2) • ∫ r in (0 : ℝ)..1,
        ((1 - r : ℝ) : ℂ) • (waveSecondInner A E hE u r).operator := by
  have hc : Continuous (fun r : ℝ =>
      ((1 - r : ℝ) : ℂ) • waveSecondInner A E hE u r) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul
      (waveSecondInner_continuous A E hE u)
  rw [waveSecondRemainder, TraceOperator.operator_smul,
    traceOperator_intervalIntegral (hc.intervalIntegrable 0 1)]
  simp only [TraceOperator.operator_smul]

def waveLinearTerm (A E : H →L[ℂ] H) (u : ℝ) : H →L[ℂ] H :=
  ((u : ℂ) * Complex.I) • ∫ r in (0 : ℝ)..1,
    operatorWave A ((1 - r) * u) * E * operatorWave A (r * u)

theorem waveSecondRemainder_operator (A E : H →L[ℂ] H)
    (hE : IsHilbertSchmidt E) (u : ℝ) :
    (waveSecondRemainder A E hE u).operator =
      operatorWave (A + E) u - operatorWave A u - waveLinearTerm A E u := by
  let z : ℂ := (u : ℂ) * Complex.I
  let F : ℝ → H →L[ℂ] H :=
    fun r => operatorWave (A + E) ((1 - r) * u) * E * operatorWave A (r * u)
  let D : ℝ → H →L[ℂ] H :=
    fun r => operatorWave A ((1 - r) * u) * E * operatorWave A (r * u)
  have hF : Continuous F :=
    (((operatorWave_continuous (A + E)).comp
      ((continuous_const.sub continuous_id).mul continuous_const)).mul continuous_const).mul
        ((operatorWave_continuous A).comp (continuous_id.mul continuous_const))
  have hD : Continuous D :=
    (((operatorWave_continuous A).comp
      ((continuous_const.sub continuous_id).mul continuous_const)).mul continuous_const).mul
        ((operatorWave_continuous A).comp (continuous_id.mul continuous_const))
  have hduh : operatorWave (A + E) u - operatorWave A u = z • ∫ r in (0 : ℝ)..1, F r := by
    have he : A + E - A = E := by abel
    simpa only [he] using operatorWave_duhamel (A + E) A u
  have hp (r : ℝ) : F r - D r =
      z • (((1 - r : ℝ) : ℂ) • (waveSecondInner A E hE u r).operator) := by
    change operatorWave (A + E) _ * E * operatorWave A _ -
      operatorWave A _ * E * operatorWave A _ = _
    rw [← sub_mul, ← sub_mul, waveSecondInner_duhamel A E hE u r, smul_smul]
    congr 1
    dsimp only [z]
    rw [Complex.ofReal_mul]
    ring
  rw [waveSecondRemainder_integral_operator, hduh]
  change z ^ 2 • (∫ r in (0 : ℝ)..1,
    ((1 - r : ℝ) : ℂ) • (waveSecondInner A E hE u r).operator) =
      z • (∫ r in (0 : ℝ)..1, F r) - z • (∫ r in (0 : ℝ)..1, D r)
  rw [← smul_sub, ← intervalIntegral.integral_sub (hF.intervalIntegrable 0 1)
    (hD.intervalIntegrable 0 1)]
  simp_rw [hp]
  rw [intervalIntegral.integral_smul, smul_smul, pow_two]

theorem wave_remainder_isTraceClass (A E : H →L[ℂ] H)
    (hE : IsHilbertSchmidt E) (u : ℝ) :
    IsTraceClass (operatorWave (A + E) u - operatorWave A u - waveLinearTerm A E u) := by
  rw [← waveSecondRemainder_operator A E hE u]
  exact (waveSecondRemainder A E hE u).traceClass

theorem wave_remainder_traceNorm_le {A E : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hSAE : IsSelfAdjoint E) (hE : IsHilbertSchmidt E)
    (u : ℝ) :
    traceNorm (operatorWave (A + E) u - operatorWave A u - waveLinearTerm A E u) ≤
      (u ^ 2 / 2) * (hilbertSchmidtSq E).toReal := by
  rw [← waveSecondRemainder_operator A E hE u]
  exact waveSecondRemainder_norm_le hA hSAE hE u

end HighDimensionalNeumannPolya
