module

public import HighDimensionalNeumannPolya.MixedFourierTrace

/-!
An integrable nonnegative position density supplies two actual
Hilbert--Schmidt factors after taking its square root. Its localized
Fourier sandwich therefore has the expected scalar trace, even when
the density has unbounded spatial support.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

def nonnegativeDensityRoot (q : BoundedSymbol (Point d)) : BoundedSymbol (Point d) where
  symbol x := (Real.sqrt (q.symbol x).re : ℂ)
  measurable := Complex.measurable_ofReal.comp
    ((Complex.continuous_re.measurable.comp q.measurable).sqrt)
  bound := ⟨Real.sqrt q.bound, Real.sqrt_nonneg _⟩
  norm_le x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((Complex.re_le_norm _).trans (q.norm_le x))

theorem nonnegativeDensityRoot_norm_sq (q : BoundedSymbol (Point d))
    (hpos : ∀ x, 0 ≤ (q.symbol x).re) (x : Point d) :
    ‖(nonnegativeDensityRoot q).symbol x‖ ^ 2 = (q.symbol x).re := by
  change ‖(Real.sqrt (q.symbol x).re : ℂ)‖ ^ 2 = _
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hpos x)]

theorem nonnegativeDensityRoot_memLp (q : BoundedSymbol (Point d))
    (hq : Integrable q.symbol) (hpos : ∀ x, 0 ≤ (q.symbol x).re) :
    MemLp (nonnegativeDensityRoot q).symbol 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm
    (nonnegativeDensityRoot q).measurable.aestronglyMeasurable).mpr
  simpa only [nonnegativeDensityRoot_norm_sq q hpos, RCLike.re_eq_complex_re] using hq.re

theorem nonnegativeDensityRoot_product (q : BoundedSymbol (Point d))
    (hreal : ∀ x, (starRingEnd ℂ) (q.symbol x) = q.symbol x)
    (hpos : ∀ x, 0 ≤ (q.symbol x).re) (x : Point d) :
    (starRingEnd ℂ) ((nonnegativeDensityRoot q).symbol x) *
      (nonnegativeDensityRoot q).symbol x = q.symbol x := by
  change (starRingEnd ℂ) (Real.sqrt (q.symbol x).re : ℂ) *
    (Real.sqrt (q.symbol x).re : ℂ) = _
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (hpos x)]
  exact Complex.conj_eq_iff_re.mp (hreal x)

theorem nonnegativeDensity_fourierSandwich_trace (q m n : BoundedSymbol (Point d))
    (hq : Integrable q.symbol)
    (hreal : ∀ x, (starRingEnd ℂ) (q.symbol x) = q.symbol x)
    (hpos : ∀ x, 0 ≤ (q.symbol x).re)
    (hm : MemLp m.symbol 2 volume) (hn : MemLp n.symbol 2 volume) :
    IsTraceClass ((m.conjugate.operator volume).comp
      ((fourierConjugateSymbol q).comp (n.operator volume))) ∧
    operatorTrace ((m.conjugate.operator volume).comp
      ((fourierConjugateSymbol q).comp (n.operator volume))) =
      (∫ x, q.symbol x) * ∫ ξ, (starRingEnd ℂ) (m.symbol ξ) * n.symbol ξ := by
  have hroot := nonnegativeDensityRoot_memLp q hq hpos
  have ht := mixedFourierFactor_pairing_trace (nonnegativeDensityRoot q)
    (nonnegativeDensityRoot q) m n hroot hroot hm hn
  rw [mixedFourierFactor_adjoint_product _ _ m n q
    (nonnegativeDensityRoot_product q hreal hpos)] at ht
  simpa only [nonnegativeDensityRoot_product q hreal hpos] using ht

end HighDimensionalNeumannPolya
