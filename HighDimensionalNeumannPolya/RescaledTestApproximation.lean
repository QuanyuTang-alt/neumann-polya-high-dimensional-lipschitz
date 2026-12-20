module

public import HighDimensionalNeumannPolya.PolynomialTestApproximation
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
One polynomial approximates every scalar rescaling of the test.
The parameter only enters the finite polynomial coefficients, and
the three approximation bounds are uniform above its fixed lower
bound. These are the tests on the Gaussian side of source mixing.
-/

@[expose] public noncomputable section

open Set
open scoped Polynomial ContDiff

namespace HighDimensionalNeumannPolya

def rescaledRealTest (f : ℝ → ℝ) (κ : ℝ) (x : ℝ) : ℝ :=
  f (x / κ ^ 2)

theorem deriv_rescaledRealTest {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (κ x : ℝ) :
    deriv (rescaledRealTest f κ) x = deriv f (x / κ ^ 2) / κ ^ 2 := by
  have h := (hf (x / κ ^ 2)).hasDerivAt.comp x
    ((hasDerivAt_id x).div_const (κ ^ 2))
  change HasDerivAt (rescaledRealTest f κ) _ x at h
  rw [h.deriv]
  ring

theorem deriv_deriv_rescaledRealTest {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (κ x : ℝ) :
    deriv (deriv (rescaledRealTest f κ)) x =
      deriv (deriv f) (x / κ ^ 2) / κ ^ 4 := by
  have hdf := (contDiff_infty_iff_deriv.mp hf).2
  have he : deriv (rescaledRealTest f κ) =
      fun y => rescaledRealTest (deriv f) κ y / κ ^ 2 := by
    funext y
    exact deriv_rescaledRealTest (hf.differentiable (by norm_num)) κ y
  rw [he, deriv_div_const, deriv_rescaledRealTest (hdf.differentiable (by norm_num))]
  simp only [div_div, ← pow_add]

theorem rescaledRealTest_C2_error_bounds {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {M η δ : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η)
    (happrox : ∀ x ∈ Icc (-M) M,
      |g x - f x| ≤ η ∧ |deriv g x - deriv f x| ≤ η ∧
        |deriv (deriv g) x - deriv (deriv f) x| ≤ η)
    {κ x : ℝ} (hκ : δ ≤ κ) (hx : x / κ ^ 2 ∈ Icc (-M) M) :
    |rescaledRealTest g κ x - rescaledRealTest f κ x| ≤ η ∧
      |deriv (rescaledRealTest g κ) x - deriv (rescaledRealTest f κ) x| ≤ η / δ ^ 2 ∧
      |deriv (deriv (rescaledRealTest g κ)) x -
        deriv (deriv (rescaledRealTest f κ)) x| ≤ η / δ ^ 4 := by
  obtain ⟨hv, hd, hdd⟩ := happrox _ hx
  have hκ0 := hδ.trans_le hκ
  refine ⟨hv, ?_, ?_⟩
  · rw [deriv_rescaledRealTest (hg.differentiable (by norm_num)),
      deriv_rescaledRealTest (hf.differentiable (by norm_num)),
      ← sub_div, abs_div, abs_of_pos (sq_pos_of_pos hκ0)]
    exact (div_le_div_of_nonneg_right hd (sq_nonneg κ)).trans
      (div_le_div_of_nonneg_left hη (sq_pos_of_pos hδ)
        (pow_le_pow_left₀ hδ.le hκ 2))
  · rw [deriv_deriv_rescaledRealTest hg, deriv_deriv_rescaledRealTest hf,
      ← sub_div, abs_div, abs_of_pos (pow_pos hκ0 4)]
    exact (div_le_div_of_nonneg_right hdd (pow_nonneg hκ0.le 4)).trans
      (div_le_div_of_nonneg_left hη (pow_pos hδ 4)
        (pow_le_pow_left₀ hδ.le hκ 4))

theorem exists_polynomial_C2_rescaled_approximation_zero {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf₀ : f 0 = 0) (hf'₀ : deriv f 0 = 0)
    {M δ ε : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ q : ℝ[X], q.eval 0 = 0 ∧ q.derivative.eval 0 = 0 ∧
      ∀ κ : ℝ, δ ≤ κ → ∀ x : ℝ, x / κ ^ 2 ∈ Icc (-M) M →
        |rescaledRealTest (fun y => q.eval y) κ x - rescaledRealTest f κ x| ≤ ε ∧
        |deriv (rescaledRealTest (fun y => q.eval y) κ) x -
          deriv (rescaledRealTest f κ) x| ≤ ε ∧
        |deriv (deriv (rescaledRealTest (fun y => q.eval y) κ)) x -
          deriv (deriv (rescaledRealTest f κ)) x| ≤ ε := by
  let D := 1 + (δ ^ 2)⁻¹ + (δ ^ 4)⁻¹
  have hD : 0 < D := by dsimp only [D]; positivity
  let η := ε / D
  have hη : 0 < η := div_pos hε hD
  obtain ⟨q, hq₀, hq'₀, hq⟩ :=
    exists_polynomial_C2_approximation_zero hf hf₀ hf'₀ hM hη
  have hqdiff : ContDiff ℝ ∞ (fun y => q.eval y) := q.contDiff_aeval ∞
  have hηD : η * D = ε := div_mul_cancel₀ _ hD.ne'
  have hδ2 : 0 ≤ (δ ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg δ)
  have hδ4 : 0 ≤ (δ ^ 4)⁻¹ := inv_nonneg.mpr (pow_nonneg hδ.le 4)
  have hηε : η ≤ ε := by
    have hD1 : 1 ≤ D := by dsimp only [D]; linarith only [hδ2, hδ4]
    calc
      η = η * 1 := (mul_one η).symm
      _ ≤ η * D := mul_le_mul_of_nonneg_left hD1 hη.le
      _ = ε := hηD
  have hηδ (n : ℕ) (hn : (δ ^ n)⁻¹ ≤ D) : η / δ ^ n ≤ ε := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left hn hη.le).trans_eq hηD
  refine ⟨q, hq₀, hq'₀, ?_⟩
  intro κ hκ x hx
  have happrox (y : ℝ) (hy : y ∈ Icc (-M) M) :
      |q.eval y - f y| ≤ η ∧
        |deriv (fun z => q.eval z) y - deriv f y| ≤ η ∧
        |deriv (deriv (fun z => q.eval z)) y - deriv (deriv f) y| ≤ η := by
    have he : deriv (fun z => q.eval z) = fun z => q.derivative.eval z :=
      funext fun z => q.deriv
    rw [he, Polynomial.deriv]
    exact hq y hy
  have h := rescaledRealTest_C2_error_bounds hf hqdiff hδ hη.le happrox hκ hx
  refine ⟨h.1.trans hηε, h.2.1.trans (hηδ 2 ?_), h.2.2.trans (hηδ 4 ?_)⟩
  · dsimp only [D]
    linarith only [hδ4]
  · dsimp only [D]
    linarith only [hδ2]

end HighDimensionalNeumannPolya
