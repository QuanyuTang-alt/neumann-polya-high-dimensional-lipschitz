module

public import HighDimensionalNeumannPolya.SmoothHilbertSchmidtTrace
public import HighDimensionalNeumannPolya.HilbertSchmidtPolynomial

/-!
Differentiation of the literal smooth spectral trace. A quadratic
Hilbert--Schmidt remainder suffices; no continuity of the operator trace
on all bounded operators is asserted or used.
-/

@[expose] public noncomputable section

open MeasureTheory TopologicalSpace Filter
open scoped Topology ContDiff

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

omit [SeparableSpace H] in
theorem smoothHilbertSchmidt_derivative_isHilbertSchmidt {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf' : deriv f 0 = 0)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hHS : IsHilbertSchmidt A) :
    IsHilbertSchmidt (cfc (fun z : ℂ => deriv f z.re) A) := by
  have hg := (contDiff_infty_iff_deriv.mp hf).2
  have h := (smoothCfc_intertwiner_control hg hcomp.deriv hf' hA
    (IsSelfAdjoint.zero (R := H →L[ℂ] H)) (1 : H →L[ℂ] H)
    (by simpa only [mul_one, mul_zero, sub_zero] using hHS)).1
  simpa only [mul_one, one_mul, cfc_apply_zero, Complex.zero_re, hf',
    map_zero, sub_zero] using h

theorem hasDerivAt_smoothHilbertSchmidt_trace {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0)
    {A : ℝ → H →L[ℂ] H} {D : H →L[ℂ] H} {s L Q : ℝ}
    (hA : IsSelfAdjoint (A s)) (hHS : IsHilbertSchmidt (A s))
    (hD : IsHilbertSchmidt D)
    (_hL : 0 ≤ L)
    (hpath : ∀ᶠ x in 𝓝 s, IsSelfAdjoint (A x) ∧ IsHilbertSchmidt (A x) ∧
      hilbertSchmidtNorm (A x - A s) ≤ L * ‖x - s‖ ∧
      hilbertSchmidtNorm (A x - A s - ((x - s : ℝ) : ℂ) • D) ≤ Q * ‖x - s‖ ^ 2) :
    HasDerivAt (fun x => operatorTrace (cfc (fun z : ℂ => f z.re) (A x)))
      (operatorTrace (cfc (fun z : ℂ => deriv f z.re) (A s) * D)) s := by
  let F := cfc (fun z : ℂ => deriv f z.re) (A s)
  have hF : IsHilbertSchmidt F :=
    smoothHilbertSchmidt_derivative_isHilbertSchmidt hf hcomp hf' hA hHS
  have hFD := hilbertSchmidt_mul_isTraceClass hF hD
  have hC : 0 ≤ smoothTraceFourierConstant f := by
    unfold smoothTraceFourierConstant
    positivity
  apply hasDerivAt_of_quadratic_remainder
    (C := smoothTraceFourierConstant f * L ^ 2 / 2 + hilbertSchmidtNorm F * Q)
  filter_upwards [hpath] with x hx
  let Δ := A x - A s
  let Z := Δ - ((x - s : ℝ) : ℂ) • D
  have hΔ : IsHilbertSchmidt Δ := hx.2.1.sub hHS
  have hZ : IsHilbertSchmidt Z := hΔ.sub (hD.smul _)
  have ht := smoothHilbertSchmidt_trace_taylor_bound hf hcomp hf₀ hf' hA
    (hx.1.sub hA) hHS hΔ
  have he : A s + Δ = A x := by dsimp only [Δ]; abel
  rw [he] at ht
  have hz := (norm_operatorTrace_le_traceNorm (hilbertSchmidt_mul_isTraceClass hF hZ)).trans
    (traceNorm_hilbertSchmidt_mul_le hF hZ)
  have hzTrace : operatorTrace (F * Z) = operatorTrace (F * Δ) -
      ((x - s : ℝ) : ℂ) * operatorTrace (F * D) := by
    rw [show F * Z = F * Δ - ((x - s : ℝ) : ℂ) • (F * D) from by
      dsimp only [Z]; rw [mul_sub, Algebra.mul_smul_comm]]
    rw [operatorTrace_sub_traceClass (hilbertSchmidt_mul_isTraceClass hF hΔ)
      (hFD.smul _), operatorTrace_smul hFD]
  rw [hzTrace] at hz
  change ‖operatorTrace (cfc (fun z : ℂ => f z.re) (A x)) -
    operatorTrace (cfc (fun z : ℂ => f z.re) (A s)) -
      (x - s) • operatorTrace (F * D)‖ ≤ _
  rw [Complex.real_smul]
  calc
    _ = ‖(operatorTrace (cfc (fun z : ℂ => f z.re) (A x)) -
          operatorTrace (cfc (fun z : ℂ => f z.re) (A s)) - operatorTrace (F * Δ)) +
        (operatorTrace (F * Δ) - ((x - s : ℝ) : ℂ) * operatorTrace (F * D))‖ := by
      congr 1; abel
    _ ≤ ‖operatorTrace (cfc (fun z : ℂ => f z.re) (A x)) -
          operatorTrace (cfc (fun z : ℂ => f z.re) (A s)) - operatorTrace (F * Δ)‖ +
        ‖operatorTrace (F * Δ) - ((x - s : ℝ) : ℂ) * operatorTrace (F * D)‖ :=
      norm_add_le _ _
    _ ≤ smoothTraceFourierConstant f * hilbertSchmidtNorm Δ ^ 2 / 2 +
        hilbertSchmidtNorm F * hilbertSchmidtNorm Z := add_le_add ht hz
    _ ≤ smoothTraceFourierConstant f * (L * ‖x - s‖) ^ 2 / 2 +
        hilbertSchmidtNorm F * (Q * ‖x - s‖ ^ 2) := by
      gcongr
      · exact hilbertSchmidtNorm_nonneg Δ
      · exact hx.2.2.1
      · exact hilbertSchmidtNorm_nonneg F
      · exact hx.2.2.2
    _ = _ := by ring

end HighDimensionalNeumannPolya
