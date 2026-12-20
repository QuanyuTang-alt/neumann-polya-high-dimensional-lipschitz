module

public import HighDimensionalNeumannPolya.AlmostAnalyticIntegratedDerivative
public import Mathlib.Analysis.Calculus.Deriv.Support

/-!
The actual density Taylor polynomial and cutoff extension vanish on
vertical lines outside the density support and on the top cutoff line.
-/

@[expose] public noncomputable section

open Set
open scoped Topology ContDiff

namespace HighDimensionalNeumannPolya

theorem tsupport_real_to_complex (ρ : ℝ → ℝ) :
    tsupport (fun s => (ρ s : ℂ)) = tsupport ρ := by
  have hs : Function.support (fun s => (ρ s : ℂ)) = Function.support ρ := by
    ext s
    change (ρ s : ℂ) ≠ 0 ↔ ρ s ≠ 0
    simp only [ne_eq, Complex.ofReal_eq_zero]
  exact congrArg closure hs

theorem compactSupport_real_to_complex {ρ : ℝ → ℝ} (hρ : HasCompactSupport ρ) :
    HasCompactSupport (fun s => (ρ s : ℂ)) := by
  change IsCompact (tsupport (fun s => (ρ s : ℂ)))
  rw [tsupport_real_to_complex]
  exact hρ

theorem tsupport_iteratedDeriv_subset {f : ℝ → ℂ} (n : ℕ) :
    tsupport (iteratedDeriv n f) ⊆ tsupport f := by
  induction n with
  | zero => simp only [iteratedDeriv_zero]; exact Subset.rfl
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

theorem iteratedDeriv_eq_zero_of_notMem_tsupport {f : ℝ → ℂ}
    {s : ℝ} (hs : s ∉ tsupport f) (n : ℕ) :
    iteratedDeriv n f s = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hs (tsupport_iteratedDeriv_subset n h))

theorem almostAnalyticTaylor_eq_zero_of_notMem_tsupport {f : ℝ → ℂ}
    {z : ℂ} (hz : z.re ∉ tsupport f) (N : ℕ) :
    almostAnalyticTaylor f N z = 0 := by
  unfold almostAnalyticTaylor
  apply Finset.sum_eq_zero
  intro n _
  simp only [almostAnalyticTaylorTerm, iteratedDeriv_eq_zero_of_notMem_tsupport hz,
    mul_zero]

theorem almostAnalyticExtension_eq_zero_of_notMem_tsupport {f : ℝ → ℂ}
    (χ : ℝ → ℝ) (N : ℕ) (U : ℝ) {z : ℂ} (hz : z.re ∉ tsupport f) :
    almostAnalyticExtension f χ N U z = 0 := by
  rw [almostAnalyticExtension, almostAnalyticTaylor_eq_zero_of_notMem_tsupport hz, mul_zero]

theorem almostAnalyticExtension_top_eq_zero (f : ℝ → ℂ)
    {χ : ℝ → ℝ} (hχ : χ 1 = 0) (N : ℕ) {U : ℝ} (hU : U ≠ 0) (s : ℝ) :
    almostAnalyticExtension f χ N U ((s : ℂ) + U * Complex.I) = 0 := by
  simp [almostAnalyticExtension, hχ, hU]

theorem antiHolomorphicDerivative_eq_zero_of_notMem_tsupport {f : ℝ → ℂ}
    {χ : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hχ : ContDiff ℝ ∞ χ)
    (N : ℕ) (U : ℝ) {z : ℂ} (hz : z.re ∉ tsupport f) :
    antiHolomorphicDerivative (almostAnalyticExtension f χ N U) z = 0 := by
  rw [almostAnalyticExtension_antiHolomorphicDerivative hf hχ,
    iteratedDeriv_eq_zero_of_notMem_tsupport hz,
    almostAnalyticTaylor_eq_zero_of_notMem_tsupport hz]
  simp only [mul_zero, sub_self]

end HighDimensionalNeumannPolya
