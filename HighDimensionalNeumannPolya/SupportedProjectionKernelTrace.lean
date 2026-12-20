module

public import HighDimensionalNeumannPolya.RadialCoordinatePairs

/-!
Localization of an actual supported integral operator before taking
its trace against the position projection. Integrability of the
two-kernel pairing is part of the conclusion.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem supportedSandwich_projection_trace_kernel
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (β : ℝ≥0) (t : ℝ) (l u : BoundedSymbol (Point d))
    (hl : ∀ ξ, frozenXSymbol β ((d : ℝ) / 2) t ξ < 0 → l.symbol ξ = 0)
    (A : FreeL2 d →L[ℂ] FreeL2 d) (row : Point d → FreeL2 d)
    (k : Point d → Point d → ℂ)
    (hrow : ∀ f, A f =ᵐ[volume] fun ξ => ⟪row ξ, f⟫_ℂ)
    (hk : ∀ ξ, row ξ =ᵐ[volume] fun η => (starRingEnd ℂ) (k ξ η))
    (hkm : Measurable (fun z : Point d × Point d => k z.1 z.2))
    (hS : IsHilbertSchmidt (l.operator volume * A * u.operator volume)) :
    let S := l.operator volume * A * u.operator volume
    let f := fun z : Point d × Point d =>
      ⟪positionKernel Ω z.1 z.2, l.symbol z.1 * k z.1 z.2 * u.symbol z.2⟫_ℂ
    IsTraceClass (positionProjection Ω * S) ∧
      Integrable f (volume.prod volume) ∧
        operatorTrace (positionProjection Ω * S) = ∫ z, f z ∂volume.prod volume := by
  let R := frozenFrequencyRadius β ((d : ℝ) / 2) t
  let m := frequencyBallSymbol (d := d) R
  let S := l.operator volume * A * u.operator volume
  let srow := multiplierSandwichRow l u row
  let sk := fun ξ η => l.symbol ξ * k ξ η * u.symbol η
  have hls : ∀ ξ, (R : ℝ) < ‖ξ‖ → l.symbol ξ = 0 := by
    intro ξ hξ
    exact hl ξ (frozenXSymbol_neg_outside β ((d : ℝ) / 2) t ξ hξ)
  have hsrow : ∀ f, S f =ᵐ[volume] fun ξ => ⟪srow ξ, f⟫_ℂ := by
    simpa only [S, srow, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] using
      multiplierSandwich_rows l u A row hrow
  have hsk : ∀ ξ, srow ξ =ᵐ[volume] fun η => (starRingEnd ℂ) (sk ξ η) :=
    multiplierSandwichRow_coeFn l u row k hk
  have hskm : Measurable (fun z : Point d × Point d => sk z.1 z.2) :=
    ((l.measurable.comp measurable_fst).mul hkm).mul (u.measurable.comp measurable_snd)
  have hB := positionLocalizedMultiplier_isHilbertSchmidt Ω hfinite m
    (frequencyBallSymbol_norm_sq_integrable R)
  have hK : Measurable (fun z : Point d × Point d =>
      m.symbol z.1 * positionKernel Ω z.1 z.2) :=
    (m.measurable.comp measurable_fst).mul (measurable_positionKernel_joint Ω hfinite)
  have htrace := operatorTrace_adjoint_mul_eq_integral_kernel hB hS
    (localizedMultiplierRow Ω hfinite m) srow _ sk
    (localizedMultiplier_rows Ω hfinite m) hsrow
    (localizedMultiplierRow_kernel Ω hfinite m) hsk hK hskm
  have hpair := kernel_pairing_integrable hB hS
    (localizedMultiplierRow Ω hfinite m) srow _ sk
    (localizedMultiplier_rows Ω hfinite m) hsrow
    (localizedMultiplierRow_kernel Ω hfinite m) hsk hK hskm
  have hinner (ξ η : Point d) :
      ⟪m.symbol ξ * positionKernel Ω ξ η, sk ξ η⟫_ℂ =
        ⟪positionKernel Ω ξ η, sk ξ η⟫_ℂ := by
    simp only [RCLike.inner_apply, map_mul, sk]
    calc
      _ = ((starRingEnd ℂ) (m.symbol ξ) * l.symbol ξ) *
          ((starRingEnd ℂ) (positionKernel Ω ξ η) * k ξ η * u.symbol η) := by ring
      _ = _ := by rw [frequencyBallSymbol_mul_supported R l hls ξ]; ring
  have hmS : m.operator volume * S = S := by
    dsimp only [S]
    rw [← mul_assoc, ← mul_assoc, frequencyBallMultiplier_mul_supported R l hls]
  have hprod : (m.operator volume * positionProjection Ω).adjoint * S =
      positionProjection Ω * S :=
    localized_adjoint_product (frequencyBallSymbol_selfAdjoint R)
      (positionProjection_selfAdjoint Ω) hmS
  rw [hprod] at htrace
  simp_rw [hinner] at htrace hpair
  exact ⟨htrace.1, hpair, htrace.2.trans (integral_prod _ hpair).symm⟩

end HighDimensionalNeumannPolya
