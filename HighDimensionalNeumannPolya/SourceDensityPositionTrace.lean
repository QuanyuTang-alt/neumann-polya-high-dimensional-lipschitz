module

public import HighDimensionalNeumannPolya.SourceDensitySquareHeat
public import HighDimensionalNeumannPolya.SourceSinglePositionTrace

/-!
The actual single-position trace of a spatial density's squared
displacement. A compact frequency multiplier supplies the
Hilbert--Schmidt factor and is removed on the true source support.
The trace is identified with a jointly integrable two-kernel pairing.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace Filter FourierTransform
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem measurable_spatialDensitySquareKernel
    (q l u : BoundedSymbol (Point d)) (hq : Integrable q.symbol) :
    Measurable (Function.uncurry (spatialDensitySquareKernel q l u)) := by
  have hlength : Continuous (fun z : Point d × Point d =>
      (momentumLength (z.2 - z.1) : ℂ) ^ 2) :=
    (Complex.continuous_ofReal.comp
      (continuous_momentumLength.comp (continuous_snd.sub continuous_fst))).pow 2
  have hF := (continuous_fourierIntegral hq).comp (continuous_fst.sub continuous_snd)
  exact ((l.measurable.comp measurable_fst).mul (hlength.measurable.mul hF.measurable)).mul
    (u.measurable.comp measurable_snd)

theorem sourceDensitySquare_projection_trace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (q : BoundedSymbol (Point d)) (hq : Integrable q.symbol)
    (hreal : ∀ x, (starRingEnd ℂ) (q.symbol x) = q.symbol x)
    {ε : ℝ≥0} {t : ℝ} {f g : Point d → ℂ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : ComplexPhysicalSourceSupported ε t f)
    (hsg : ComplexPhysicalSourceSupported ε t g)
    (hS : IsHilbertSchmidt (spatialDensitySquareSandwich q ε (t + 1)
      (complexSourceBoundedSymbol hf hsf) (complexSourceBoundedSymbol hg hsg))) :
    let S := spatialDensitySquareSandwich q ε (t + 1)
      (complexSourceBoundedSymbol hf hsf) (complexSourceBoundedSymbol hg hsg)
    let K := spatialDensitySquareKernel q (complexSourceBoundedSymbol hf hsf)
      (complexSourceBoundedSymbol hg hsg)
    IsTraceClass (positionProjection Ω * S) ∧
      Integrable (fun z : Point d × Point d => ⟪positionKernel Ω z.1 z.2, K z.1 z.2⟫_ℂ)
        (volume.prod volume) ∧
      operatorTrace (positionProjection Ω * S) =
        ∫ z : Point d × Point d, ⟪positionKernel Ω z.1 z.2, K z.1 z.2⟫_ℂ
          ∂volume.prod volume := by
  let R := frozenFrequencyRadius ε ((d : ℝ) / 2) (t + 1)
  let m := frequencyBallSymbol (d := d) R
  let l := complexSourceBoundedSymbol hf hsf
  let u := complexSourceBoundedSymbol hg hsg
  let S := spatialDensitySquareSandwich q ε (t + 1) l u
  let K := spatialDensitySquareKernel q l u
  have hA := positionLocalizedMultiplier_isHilbertSchmidt Ω hfinite m
    (frequencyBallSymbol_norm_sq_integrable R)
  have hm : Measurable (fun z : Point d × Point d =>
      m.symbol z.1 * positionKernel Ω z.1 z.2) :=
    (m.measurable.comp measurable_fst).mul (measurable_positionKernel_joint Ω hfinite)
  have hK := measurable_spatialDensitySquareKernel q l u hq
  have hr := spatialDensitySquareSandwich_rows q hq hreal ε (t + 1) l u
  have hk := spatialDensitySquareRow_conj_kernel q hq hreal ε (t + 1) l u
    (complexSourceBoundedSymbol_frozenSupported hf hsf)
    (complexSourceBoundedSymbol_frozenSupported hg hsg)
  have htrace := operatorTrace_adjoint_mul_eq_integral_kernel hA hS
    (localizedMultiplierRow Ω hfinite m) (spatialDensitySquareRow q hq ε (t + 1) l u)
    _ K (localizedMultiplier_rows Ω hfinite m) hr
    (localizedMultiplierRow_kernel Ω hfinite m) hk hm hK
  have hpair := kernel_pairing_integrable hA hS
    (localizedMultiplierRow Ω hfinite m) (spatialDensitySquareRow q hq ε (t + 1) l u)
    _ K (localizedMultiplier_rows Ω hfinite m) hr
    (localizedMultiplierRow_kernel Ω hfinite m) hk hm hK
  have hmf (ξ : Point d) : (starRingEnd ℂ) (m.symbol ξ) * l.symbol ξ = l.symbol ξ :=
    frequencyBallSymbol_mul_supported R l (complexSourceBoundedSymbol_supported hf hsf) ξ
  have hinner (ξ η : Point d) :
      ⟪m.symbol ξ * positionKernel Ω ξ η, K ξ η⟫_ℂ =
        ⟪positionKernel Ω ξ η, K ξ η⟫_ℂ := by
    simp only [K, spatialDensitySquareKernel, RCLike.inner_apply, map_mul]
    calc
      _ = ((starRingEnd ℂ) (m.symbol ξ) * l.symbol ξ) *
        ((starRingEnd ℂ) (positionKernel Ω ξ η) *
          ((momentumLength (η - ξ) ^ 2 : ℂ) * 𝓕 q.symbol (ξ - η)) * u.symbol η) := by ring
      _ = _ := by rw [hmf]; ring
  have hmS : m.operator volume * S = S := by
    dsimp only [S, spatialDensitySquareSandwich]
    rw [← mul_assoc, ← mul_assoc,
      frequencyBallMultiplier_mul_supported R l (complexSourceBoundedSymbol_supported hf hsf)]
  have hprod : (m.operator volume * positionProjection Ω).adjoint * S =
      positionProjection Ω * S :=
    localized_adjoint_product (frequencyBallSymbol_selfAdjoint R)
      (positionProjection_selfAdjoint Ω) hmS
  rw [hprod] at htrace
  simp_rw [hinner] at htrace hpair
  exact ⟨htrace.1, hpair, htrace.2.trans (integral_prod _ hpair).symm⟩

end HighDimensionalNeumannPolya
