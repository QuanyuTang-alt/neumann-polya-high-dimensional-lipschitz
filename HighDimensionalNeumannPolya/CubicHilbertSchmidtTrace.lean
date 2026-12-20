module

public import HighDimensionalNeumannPolya.SmoothHilbertSchmidtDerivative
public import Mathlib.Tactic.Module

/-!
A cubic operator path whose four interpolation values are
Hilbert--Schmidt has a genuine differentiable smooth spectral trace.
The interpolation nodes all lie in the closed unit interval.
-/

@[expose] public noncomputable section

open TopologicalSpace Filter
open scoped Topology ContDiff

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

def operatorCubic (B₀ B₁ B₂ B₃ : H →L[ℂ] H) (x : ℝ) : H →L[ℂ] H :=
  B₀ + (x : ℂ) • B₁ + ((x : ℂ) ^ 2) • B₂ + ((x : ℂ) ^ 3) • B₃

def operatorCubicDerivative (B₁ B₂ B₃ : H →L[ℂ] H) (s : ℝ) : H →L[ℂ] H :=
  B₁ + (2 * (s : ℂ)) • B₂ + (3 * (s : ℂ) ^ 2) • B₃

omit [CompleteSpace H] [SeparableSpace H] in
theorem operatorCubic_interpolation_coefficients (B₀ B₁ B₂ B₃ : H →L[ℂ] H) :
    B₀ = operatorCubic B₀ B₁ B₂ B₃ 0 ∧
    B₁ = (-11 / 2 : ℂ) • operatorCubic B₀ B₁ B₂ B₃ 0 +
      (9 : ℂ) • operatorCubic B₀ B₁ B₂ B₃ (1 / 3) -
      (9 / 2 : ℂ) • operatorCubic B₀ B₁ B₂ B₃ (2 / 3) +
      operatorCubic B₀ B₁ B₂ B₃ 1 ∧
    B₂ = (9 : ℂ) • operatorCubic B₀ B₁ B₂ B₃ 0 -
      (45 / 2 : ℂ) • operatorCubic B₀ B₁ B₂ B₃ (1 / 3) +
      (18 : ℂ) • operatorCubic B₀ B₁ B₂ B₃ (2 / 3) -
      (9 / 2 : ℂ) • operatorCubic B₀ B₁ B₂ B₃ 1 ∧
    B₃ = (-9 / 2 : ℂ) • operatorCubic B₀ B₁ B₂ B₃ 0 +
      (27 / 2 : ℂ) • operatorCubic B₀ B₁ B₂ B₃ (1 / 3) -
      (27 / 2 : ℂ) • operatorCubic B₀ B₁ B₂ B₃ (2 / 3) +
      (9 / 2 : ℂ) • operatorCubic B₀ B₁ B₂ B₃ 1 := by
  simp only [operatorCubic]
  push_cast
  constructor
  · module
  constructor
  · module
  constructor <;> module

omit [SeparableSpace H] in
theorem operatorCubic_coefficients_isHilbertSchmidt
    {B₀ B₁ B₂ B₃ : H →L[ℂ] H}
    (h₀ : IsHilbertSchmidt (operatorCubic B₀ B₁ B₂ B₃ 0))
    (h₁ : IsHilbertSchmidt (operatorCubic B₀ B₁ B₂ B₃ (1 / 3)))
    (h₂ : IsHilbertSchmidt (operatorCubic B₀ B₁ B₂ B₃ (2 / 3)))
    (h₃ : IsHilbertSchmidt (operatorCubic B₀ B₁ B₂ B₃ 1)) :
    IsHilbertSchmidt B₀ ∧ IsHilbertSchmidt B₁ ∧
      IsHilbertSchmidt B₂ ∧ IsHilbertSchmidt B₃ := by
  rcases operatorCubic_interpolation_coefficients B₀ B₁ B₂ B₃ with ⟨e₀, e₁, e₂, e₃⟩
  refine ⟨e₀ ▸ h₀, ?_, ?_, ?_⟩
  · rw [e₁]; exact (((h₀.smul _).add (h₁.smul _)).sub (h₂.smul _)).add h₃
  · rw [e₂]; exact (((h₀.smul _).sub (h₁.smul _)).add (h₂.smul _)).sub (h₃.smul _)
  · rw [e₃]; exact (((h₀.smul _).add (h₁.smul _)).sub (h₂.smul _)).add (h₃.smul _)

omit [CompleteSpace H] [SeparableSpace H] in
theorem hasDerivAt_operatorCubic (B₀ B₁ B₂ B₃ : H →L[ℂ] H) (s : ℝ) :
    HasDerivAt (operatorCubic B₀ B₁ B₂ B₃)
      (operatorCubicDerivative B₁ B₂ B₃ s) s := by
  have h := (((hasDerivAt_const s B₀).add
    (((hasDerivAt_id s).ofReal_comp).smul_const B₁)).add
      ((((hasDerivAt_id s).ofReal_comp).pow 2).smul_const B₂)).add
        ((((hasDerivAt_id s).ofReal_comp).pow 3).smul_const B₃)
  change HasDerivAt (operatorCubic B₀ B₁ B₂ B₃) _ s at h
  simpa only [operatorCubicDerivative, zero_add, one_smul,
    Nat.reduceSub, Nat.cast_ofNat, mul_one, pow_one, id_eq,
    Complex.ofReal_one, Pi.add_apply, Pi.pow_apply] using h

omit [CompleteSpace H] [SeparableSpace H] in
theorem operatorCubic_centered (B₀ B₁ B₂ B₃ : H →L[ℂ] H) (s x : ℝ) :
    operatorCubic B₀ B₁ B₂ B₃ x = operatorCubic B₀ B₁ B₂ B₃ s +
      ((x - s : ℝ) : ℂ) • operatorCubicDerivative B₁ B₂ B₃ s +
      (((x - s : ℝ) : ℂ) ^ 2) •
        (B₂ + (3 * (s : ℂ)) • B₃ + ((x - s : ℝ) : ℂ) • B₃) := by
  simp only [operatorCubic, operatorCubicDerivative, Complex.ofReal_sub]
  module

omit [SeparableSpace H] in
theorem operatorCubic_local_hilbertSchmidt_bounds
    {B₀ B₁ B₂ B₃ : H →L[ℂ] H}
    (h₀ : IsHilbertSchmidt B₀) (h₁ : IsHilbertSchmidt B₁)
    (h₂ : IsHilbertSchmidt B₂) (h₃ : IsHilbertSchmidt B₃) (s : ℝ) :
    ∃ L Q : ℝ, 0 ≤ L ∧
      ∀ᶠ x in 𝓝 s, IsHilbertSchmidt (operatorCubic B₀ B₁ B₂ B₃ x) ∧
        hilbertSchmidtNorm (operatorCubic B₀ B₁ B₂ B₃ x -
          operatorCubic B₀ B₁ B₂ B₃ s) ≤ L * ‖x - s‖ ∧
        hilbertSchmidtNorm (operatorCubic B₀ B₁ B₂ B₃ x -
          operatorCubic B₀ B₁ B₂ B₃ s -
          ((x - s : ℝ) : ℂ) • operatorCubicDerivative B₁ B₂ B₃ s) ≤
            Q * ‖x - s‖ ^ 2 := by
  let D := operatorCubicDerivative B₁ B₂ B₃ s
  let C := B₂ + (3 * (s : ℂ)) • B₃
  let Q := 2 * (hilbertSchmidtNorm C + hilbertSchmidtNorm B₃)
  let L := 2 * (hilbertSchmidtNorm D + Q)
  have hD : IsHilbertSchmidt D := (h₁.add (h₂.smul _)).add (h₃.smul _)
  have hC : IsHilbertSchmidt C := h₂.add (h₃.smul _)
  have hQ : 0 ≤ Q := mul_nonneg (by norm_num)
    (add_nonneg (hilbertSchmidtNorm_nonneg C) (hilbertSchmidtNorm_nonneg B₃))
  refine ⟨L, Q, mul_nonneg (by norm_num) (add_nonneg (hilbertSchmidtNorm_nonneg D) hQ), ?_⟩
  have hev : ∀ᶠ x in 𝓝 s, ‖x - s‖ < 1 := by
    filter_upwards [Metric.ball_mem_nhds s (by norm_num : (0 : ℝ) < 1)] with x hx
    simpa only [Metric.mem_ball, dist_eq_norm] using hx
  filter_upwards [hev] with x hx
  have hn : ‖x - s‖ ≤ 1 := hx.le
  have hpoly : IsHilbertSchmidt (operatorCubic B₀ B₁ B₂ B₃ x) :=
    ((h₀.add (h₁.smul _)).add (h₂.smul _)).add (h₃.smul _)
  have hZ : IsHilbertSchmidt (C + ((x - s : ℝ) : ℂ) • B₃) := hC.add (h₃.smul _)
  have hz : hilbertSchmidtNorm (C + ((x - s : ℝ) : ℂ) • B₃) ≤ Q := by
    apply (hilbertSchmidtNorm_add_le_twice hC (h₃.smul _)).trans
    rw [hilbertSchmidtNorm_smul_finite h₃, Complex.norm_real]
    dsimp only [Q]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (le_refl _) ((mul_le_mul_of_nonneg_right hn
        (hilbertSchmidtNorm_nonneg B₃)).trans_eq (one_mul _)))
      (by norm_num)
  have hrem : operatorCubic B₀ B₁ B₂ B₃ x - operatorCubic B₀ B₁ B₂ B₃ s -
      ((x - s : ℝ) : ℂ) • D =
        (((x - s : ℝ) : ℂ) ^ 2) • (C + ((x - s : ℝ) : ℂ) • B₃) := by
    rw [operatorCubic_centered B₀ B₁ B₂ B₃ s x]
    dsimp only [D, C]; abel
  have hr : hilbertSchmidtNorm (operatorCubic B₀ B₁ B₂ B₃ x -
      operatorCubic B₀ B₁ B₂ B₃ s - ((x - s : ℝ) : ℂ) • D) ≤
        Q * ‖x - s‖ ^ 2 := by
    rw [hrem, hilbertSchmidtNorm_smul_finite hZ, norm_pow, Complex.norm_real]
    exact (mul_le_mul_of_nonneg_left hz (sq_nonneg _)).trans_eq (mul_comm _ _)
  refine ⟨hpoly, ?_, hr⟩
  have hdiff : operatorCubic B₀ B₁ B₂ B₃ x - operatorCubic B₀ B₁ B₂ B₃ s =
      ((x - s : ℝ) : ℂ) • D +
        (((x - s : ℝ) : ℂ) ^ 2) • (C + ((x - s : ℝ) : ℂ) • B₃) := by
    rw [operatorCubic_centered B₀ B₁ B₂ B₃ s x]; dsimp only [D, C]; abel
  rw [hdiff]
  calc
    _ ≤ 2 * (hilbertSchmidtNorm (((x - s : ℝ) : ℂ) • D) +
        hilbertSchmidtNorm ((((x - s : ℝ) : ℂ) ^ 2) •
          (C + ((x - s : ℝ) : ℂ) • B₃))) :=
      hilbertSchmidtNorm_add_le_twice (hD.smul _) (hZ.smul _)
    _ ≤ 2 * (‖x - s‖ * hilbertSchmidtNorm D + Q * ‖x - s‖ ^ 2) := by
      rw [hilbertSchmidtNorm_smul_finite hD, Complex.norm_real]
      gcongr
      rwa [← hrem]
    _ ≤ L * ‖x - s‖ := by
      dsimp only [L]
      nlinarith [mul_nonneg hQ (mul_nonneg (norm_nonneg (x - s))
        (sub_nonneg.mpr hn))]

theorem hasDerivAt_operatorCubic_smooth_trace {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0)
    {B₀ B₁ B₂ B₃ : H →L[ℂ] H}
    (h₀ : IsHilbertSchmidt (operatorCubic B₀ B₁ B₂ B₃ 0))
    (h₁ : IsHilbertSchmidt (operatorCubic B₀ B₁ B₂ B₃ (1 / 3)))
    (h₂ : IsHilbertSchmidt (operatorCubic B₀ B₁ B₂ B₃ (2 / 3)))
    (h₃ : IsHilbertSchmidt (operatorCubic B₀ B₁ B₂ B₃ 1))
    (hSA : ∀ x, IsSelfAdjoint (operatorCubic B₀ B₁ B₂ B₃ x)) (s : ℝ) :
    HasDerivAt (fun x => operatorTrace (cfc (fun z : ℂ => f z.re)
      (operatorCubic B₀ B₁ B₂ B₃ x)))
      (operatorTrace (cfc (fun z : ℂ => deriv f z.re) (operatorCubic B₀ B₁ B₂ B₃ s) *
        operatorCubicDerivative B₁ B₂ B₃ s)) s := by
  rcases operatorCubic_coefficients_isHilbertSchmidt h₀ h₁ h₂ h₃ with ⟨a₀, a₁, a₂, a₃⟩
  rcases operatorCubic_local_hilbertSchmidt_bounds a₀ a₁ a₂ a₃ s with ⟨L, Q, hL, hb⟩
  have hHS : IsHilbertSchmidt (operatorCubic B₀ B₁ B₂ B₃ s) :=
    ((a₀.add (a₁.smul _)).add (a₂.smul _)).add (a₃.smul _)
  have hD : IsHilbertSchmidt (operatorCubicDerivative B₁ B₂ B₃ s) :=
    (a₁.add (a₂.smul _)).add (a₃.smul _)
  apply hasDerivAt_smoothHilbertSchmidt_trace hf hcomp hf₀ hf' (hSA s) hHS hD hL
  filter_upwards [hb] with x hx
  exact ⟨hSA x, hx⟩

end HighDimensionalNeumannPolya
