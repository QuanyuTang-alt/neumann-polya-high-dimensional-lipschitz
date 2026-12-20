module

public import HighDimensionalNeumannPolya.SmoothLipschitzMarkApproximation
public import HighDimensionalNeumannPolya.SourceRadialMarkedLinear

/-!
Smooth marked radial weights with explicit scalar controls. Their
support is contained in the original profile support, and their value
and derivative bounds use the supplied mark bounds, not choices made
by compactness in the bundled profile.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def CompactRadialProfile.markedBy (u : CompactRadialProfile) (g : ℝ → ℝ)
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (v : ℝ) : CompactRadialProfile where
  profile s := u.profile s * g (s - v)
  smooth := u.smooth.mul (hg.comp (contDiff_id.sub contDiff_const))
  compact := u.compact.mul_right

theorem CompactRadialProfile.markedBy_abs_le (u : CompactRadialProfile) (g : ℝ → ℝ)
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) {b : ℝ} (hb : ∀ s, |g s| ≤ b) (v s : ℝ) :
    |(u.markedBy g hg v).profile s| ≤ b * u.bound := by
  change |u.profile s * g (s - v)| ≤ _
  rw [abs_mul]
  exact (mul_le_mul (u.abs_le_bound s) (hb _) (abs_nonneg _) u.bound.coe_nonneg).trans_eq
    (mul_comm _ _)

theorem CompactRadialProfile.markedBy_deriv_le (u : CompactRadialProfile) (g : ℝ → ℝ)
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) {K : ℝ≥0} (hK : LipschitzWith K g)
    {b : ℝ} (hb : ∀ s, |g s| ≤ b) (v s : ℝ) :
    |deriv (u.markedBy g hg v).profile s| ≤ b * u.derivativeBound + K * u.bound := by
  have hu := (u.smooth.differentiable (by simp) s).hasDerivAt
  have hshift := (hasDerivAt_id s).sub_const v
  have hg' := ((hg.differentiable (by simp) (s - v)).hasDerivAt).comp s hshift
  have hprod := hu.mul hg'
  change HasDerivAt (u.markedBy g hg v).profile _ s at hprod
  rw [hprod.deriv, mul_one]
  dsimp only [Function.comp_def, id_eq]
  have hD : |deriv g (s - v)| ≤ K := norm_deriv_le_of_lipschitz hK
  calc
    _ ≤ |deriv u.profile s| * |g (s - v)| + |u.profile s| * |deriv g (s - v)| := by
      simpa only [abs_mul] using abs_add_le
        (deriv u.profile s * g (s - v)) (u.profile s * deriv g (s - v))
    _ ≤ u.derivativeBound * b + u.bound * K :=
      add_le_add (mul_le_mul (u.abs_deriv_le_bound s) (hb _) (abs_nonneg _)
        u.derivativeBound.coe_nonneg)
        (mul_le_mul (u.abs_le_bound s) hD (abs_nonneg _) u.bound.coe_nonneg)
    _ = _ := by ring

theorem CompactRadialProfile.markedBy_zero_below (u : CompactRadialProfile) (g : ℝ → ℝ)
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (v s : ℝ) (hs : s < -(u.radius : ℝ)) :
    (u.markedBy g hg v).profile s = 0 := by
  change u.profile s * g (s - v) = 0
  rw [u.zero_below s hs, zero_mul]

variable {d : ℕ}

theorem CompactRadialProfile.markedBy_symbol (u : CompactRadialProfile) (g : ℝ → ℝ)
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (v : ℝ) (ξ : Point d) :
    ((u.markedBy g hg v).symbol v).symbol ξ =
      (g (shellX d 0 ξ) : ℂ) * (u.symbol v).symbol ξ := by
  have he : shellX d v ξ - v = shellX d 0 ξ := by unfold shellX; ring
  change ((u.profile (shellX d v ξ) * g (shellX d v ξ - v) : ℝ) : ℂ) = _
  rw [he, Complex.ofReal_mul, mul_comm]
  rfl

theorem sourceRadialMarkedRelativeTrace_replace_first (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (m : BoundedSymbol (Point d))
    (g : ℝ → ℝ) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g)
    (hm : ∀ ξ : Point d, m.symbol ξ = (g (shellX d 0 ξ) : ℂ))
    (a b : SourceRadialLetter) (as : List SourceRadialLetter) :
    sourceRadialMarkedRelativeTrace Ω v τ hτ m (a :: b :: as) =
      sourceRadialRelativeTrace Ω v τ hτ
        ⟨a.weight.markedBy g hg v, a.kind⟩ b as := by
  let x : SourceRadialLetter := ⟨a.weight.markedBy g hg v, a.kind⟩
  have he : (x.weight.symbol v).operator volume =
      m.operator volume * (a.weight.symbol v).operator volume := by
    rw [← boundedSymbolMul_operator]
    apply BoundedSymbol.operator_eq_of_symbol_eq
    intro ξ
    change ((a.weight.markedBy g hg v).symbol v).symbol ξ =
      m.symbol ξ * (a.weight.symbol v).symbol ξ
    rw [a.weight.markedBy_symbol g hg v ξ, hm ξ]
  have hword : sourceRadialWordOperator Ω v τ hτ (x :: b :: as) =
      m.operator volume * sourceRadialWordOperator Ω v τ hτ (a :: b :: as) := by
    change (x.weight.symbol v).operator volume * a.kind.operator Ω τ hτ *
      sourceRadialWordOperator Ω v τ hτ (b :: as) = _
    rw [he]
    simp only [sourceRadialWordOperator, List.map_cons, List.prod_cons,
      SourceRadialLetter.operator, mul_assoc]
  have hcoeff : sourceRadialFreeCoefficient Ω (x :: b :: as) =
      sourceRadialFreeCoefficient Ω (a :: b :: as) := rfl
  have hscalar (ξ : Point d) : scalarRadialWord v (x :: b :: as) ξ =
      m.symbol ξ * scalarRadialWord v (a :: b :: as) ξ := by
    change ((a.weight.markedBy g hg v).symbol v).symbol ξ *
      scalarRadialWord v (b :: as) ξ = _
    rw [a.weight.markedBy_symbol g hg v ξ, ← hm ξ]
    simp only [scalarRadialWord, List.map_cons, List.prod_cons, mul_assoc]
  unfold sourceRadialRelativeTrace sourceRadialFreeTrace
  change sourceRadialMarkedRelativeTrace Ω v τ hτ m (a :: b :: as) =
    operatorTrace (sourceRadialWordOperator Ω v τ hτ (x :: b :: as)) -
      sourceRadialFreeCoefficient Ω (x :: b :: as) * ∫ ξ : Point d,
        scalarRadialWord v (x :: b :: as) ξ
  rw [hword, hcoeff]
  simp_rw [hscalar]
  rfl

end HighDimensionalNeumannPolya
