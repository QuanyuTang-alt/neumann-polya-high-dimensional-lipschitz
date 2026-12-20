module

public import HighDimensionalNeumannPolya.SourceThreeWeightScaling

/-!
The actual supported square sandwich is independent of the enlarged
momentum shell. Both shell operators have the same literal physical
kernel on the endpoint supports.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem frozenSupported_squareSandwich_kernel (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) (t : ℝ)
    (l u : BoundedSymbol (Point d))
    (hl : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ < 0 → l.symbol ξ = 0)
    (hu : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ < 0 → u.symbol ξ = 0)
    (f : FreeL2 d) :
    (l.operator volume * shellDoubleCommutator Ω (supportedMomentumShellTime (d := d) ε t) *
      u.operator volume) f =ᵐ[volume] fun ξ =>
        ∫ η, (l.symbol ξ * ((momentumLength (η - ξ) ^ 2 : ℂ) * positionKernel Ω ξ η) *
          u.symbol η) * f η := by
  have h := rows_integralKernel _
    (multiplierSandwichRow l u
      (shellDoubleCommutatorRow Ω hfinite (supportedMomentumShellTime (d := d) ε t)))
    (fun ξ η => l.symbol ξ *
      shellDoubleCommutatorKernel Ω (supportedMomentumShellTime (d := d) ε t) ξ η *
      u.symbol η)
    (multiplierSandwich_rows l u _ _ (shellDoubleCommutator_rows Ω hfinite _))
    (multiplierSandwichRow_coeFn l u _ _ (shellDoubleCommutatorRow_coeFn Ω hfinite _)) f
  apply h.trans
  apply Filter.Eventually.of_forall
  intro ξ
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro η
  have hk := momentumDoubleCommutator_supported_kernel ε t l u hl hu (positionKernel Ω) ξ η
  change l.symbol ξ *
    shellDoubleCommutatorKernel Ω (supportedMomentumShellTime (d := d) ε t) ξ η *
    u.symbol η = _ at hk
  dsimp only
  rw [hk]

theorem frozenSupported_squareSandwich_shell_independent (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) (t t' : ℝ)
    (l u : BoundedSymbol (Point d))
    (hl : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ < 0 → l.symbol ξ = 0)
    (hu : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ < 0 → u.symbol ξ = 0)
    (hl' : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t' ξ < 0 → l.symbol ξ = 0)
    (hu' : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t' ξ < 0 → u.symbol ξ = 0) :
    l.operator volume * shellDoubleCommutator Ω (supportedMomentumShellTime (d := d) ε t) *
      u.operator volume =
      l.operator volume * shellDoubleCommutator Ω (supportedMomentumShellTime (d := d) ε t') *
        u.operator volume := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  exact (frozenSupported_squareSandwich_kernel Ω hfinite ε t l u hl hu f).trans
    (frozenSupported_squareSandwich_kernel Ω hfinite ε t' l u hl' hu' f).symm

theorem frozenSupported_squareSandwich_shell_add_one (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) (t : ℝ)
    (l u : BoundedSymbol (Point d))
    (hl : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ < 0 → l.symbol ξ = 0)
    (hu : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ < 0 → u.symbol ξ = 0) :
    l.operator volume * shellDoubleCommutator Ω (supportedMomentumShellTime (d := d) ε (t + 1)) *
      u.operator volume =
        l.operator volume * shellDoubleCommutator Ω (supportedMomentumShellTime (d := d) ε t) *
          u.operator volume := by
  have hs (ξ : Point d) (hξ : frozenXSymbol ε ((d : ℝ) / 2) (t + 1) ξ < 0) :
      frozenXSymbol ε ((d : ℝ) / 2) t ξ < 0 := by
    unfold frozenXSymbol at hξ ⊢
    linarith only [hξ]
  exact frozenSupported_squareSandwich_shell_independent Ω hfinite ε (t + 1) t l u
    (fun ξ hξ => hl ξ (hs ξ hξ)) (fun ξ hξ => hu ξ (hs ξ hξ)) hl hu

end HighDimensionalNeumannPolya
