module

public import HighDimensionalNeumannPolya.OriginalAnalyticContinuation
public import HighDimensionalNeumannPolya.ComplexRootMultiplier

/-!
The original ordinary and central upper-strip inverse-root symbols
are genuine bounded measurable L² multipliers on all frequency space.
The ordinary active-coordinate bound is supplied by the regularization,
without a frequency cutoff or a bound on the active momentum.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem measurable_ordinaryFrozenDenominator (ε : ℝ≥0) (t l : ℝ)
    (r : Point d) (j : Fin d) (σ : ℝ) (z : ℂ) :
    Measurable (fun ξ => ordinaryFrozenDenominatorPolynomial ε t l r ξ j σ z) := by
  have hY := (frozenDSymbol_continuous ε t r).measurable
  have hmomentum : Continuous (physicalMomentum (d := d)) := by
    unfold physicalMomentum
    fun_prop
  have hv : Measurable (fun ξ : Point d => σ * (physicalMomentum ξ j + r j)) := by
    fun_prop
  have hm := ((contDiff_physicalCentralCutoff ((d : ℝ) / 2)).continuous.comp
    hmomentum).measurable
  unfold ordinaryFrozenDenominatorPolynomial ordinaryDenominatorPolynomial
  fun_prop

theorem measurable_centralFrozenDenominator (ε : ℝ≥0) (t : ℝ)
    (r : Point d) (z : ℂ) :
    Measurable (fun ξ => centralFrozenDenominatorPolynomial ε t r ξ z) := by
  have hY := (frozenDSymbol_continuous ε t r).measurable
  have hmomentum : Continuous (physicalMomentum (d := d)) := by
    unfold physicalMomentum
    fun_prop
  have hm := ((contDiff_physicalCentralCutoff ((d : ℝ) / 2)).continuous.comp
    hmomentum).measurable
  unfold centralFrozenDenominatorPolynomial centralDenominatorPolynomial
  fun_prop

def ordinaryUpperInverseRootSymbol (ε : ℝ≥0)
    {δ t l u σ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val) :
    BoundedSymbol (Point d) :=
  inversePrincipalRootBoundedSymbol
    (fun ξ => ordinaryFrozenDenominatorPolynomial ε t l r ξ j σ (Complex.I * u))
    (measurable_ordinaryFrozenDenominator ε t l r j σ (Complex.I * u))
    (by linarith : 0 < δ / 2) (by
      intro ξ
      have h := (ordinaryFrozenDenominator_upper_bounds ε hδ hδt hl hε hεδ
        r ξ hr j hσ hu huε).1
      have hY := hδt.trans (frozenDSymbol_ge ε t r ξ hr)
      nlinarith only [h, hY, hδ])

def centralUpperInverseRootSymbol (ε : ℝ≥0)
    {δ t s : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (hs : 0 ≤ s)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (u : ℝ) :
    BoundedSymbol (Point d) :=
  inversePrincipalRootBoundedSymbol
    (fun ξ => centralFrozenDenominatorPolynomial ε t r ξ ((s : ℂ) + Complex.I * u))
    (measurable_centralFrozenDenominator ε t r ((s : ℂ) + Complex.I * u))
    hδ (by
      intro ξ
      have h := centralFrozenDenominator_upper_re_lower ε t r ξ hs u
      have hY := hδt.trans (frozenDSymbol_ge ε t r ξ hr)
      nlinarith only [h, hY, hδ])

end HighDimensionalNeumannPolya
