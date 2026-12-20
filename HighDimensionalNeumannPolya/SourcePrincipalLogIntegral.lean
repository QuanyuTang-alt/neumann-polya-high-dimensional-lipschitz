module

public import HighDimensionalNeumannPolya.CompactScalarTraceLog
public import HighDimensionalNeumannPolya.ControlledSignedSourceModels

/-!
The actual supported source references have integrable principal
logarithms and a resolvent-integral representation. Both continued
scalar models discharge the positive-real exclusion premise.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem supportedComplexSourceFactor_symbol_compact
    {ε : ℝ≥0} {t : ℝ} (ν : SupportedComplexSourceFactor ε t d) :
    Continuous ν.symbol.symbol ∧
      ∃ K : Set (Point d), IsCompact K ∧ ∀ ξ, ξ ∉ K → ν.symbol.symbol ξ = 0 := by
  refine ⟨ν.factor.smooth.continuous.comp (by unfold physicalMomentum; fun_prop), ?_⟩
  let R := frozenFrequencyRadius ε ((d : ℝ) / 2) (t + 1)
  refine ⟨Metric.closedBall 0 R, isCompact_closedBall _ _, ?_⟩
  intro ξ hξ
  have hout : (R : ℝ) < ‖ξ‖ := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hξ
  exact complexSourceBoundedSymbol_frozenSupported ν.factor.smooth ν.source ξ
    (frozenXSymbol_neg_outside ε ((d : ℝ) / 2) (t + 1) ξ hout)

theorem supportedComplexSourceFactor_principalLog_integral
    {ε : ℝ≥0} {t Λ : ℝ} (ν : SupportedComplexSourceFactor ε t d)
    (hΛ : 0 < Λ) (hν : ∀ y, NoPositiveRealValue (ν.factor.value y)) :
    Integrable (fun ξ => Complex.log (1 - (Λ⁻¹ : ℂ) * ν.symbol.symbol ξ)) ∧
      (∫ ξ, Complex.log (1 - (Λ⁻¹ : ℂ) * ν.symbol.symbol ξ)) =
        -∫ s : ℝ in 0..1,
          ∫ ξ, ((Λ⁻¹ : ℂ) * ν.symbol.symbol ξ) *
            (1 - (s : ℂ) * ((Λ⁻¹ : ℂ) * ν.symbol.symbol ξ))⁻¹ := by
  obtain ⟨hc, K, hK, hsupp⟩ := supportedComplexSourceFactor_symbol_compact ν
  have hscaled : Continuous (fun ξ => (Λ⁻¹ : ℂ) * ν.symbol.symbol ξ) :=
    continuous_const.mul hc
  have hsupport : ∀ ξ, ξ ∉ K → (Λ⁻¹ : ℂ) * ν.symbol.symbol ξ = 0 :=
    fun ξ hξ => by rw [hsupp ξ hξ, mul_zero]
  have hpos : ∀ ξ, NoPositiveRealValue ((Λ⁻¹ : ℂ) * ν.symbol.symbol ξ) := by
    intro ξ
    rw [← Complex.ofReal_inv]
    exact noPositiveRealValue_smul (hν (physicalMomentum ξ)) (inv_pos.mpr hΛ)
  exact ⟨compactScalar_principalLog_integrable hscaled hK hsupport hpos,
    compactScalar_principalLog_integral_eq hscaled hK hsupport hpos⟩

theorem ordinaryControlledSignedNu_principalLog_integral (hdim : 2 ≤ d) (ε : ℝ≥0)
    {a δ t T l u σ Λ M : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (htT : t ≤ T) (hl : 0 ≤ l) (hl2 : l ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000) (hM : 0 ≤ M)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hu : 0 < u) (huε : u ≤ ε * decayWeight j.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M) (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j) :
    let J := ordinaryInverseRootSourceFactor hdim ε hδ hδt htT hl hl2 hε hεδ
      r hr j hσ hu huε
    let ν := controlledSignedNu ε ha t b hM hb hv hd J
    Integrable (fun ξ => Complex.log (1 - (Λ⁻¹ : ℂ) * ν.symbol.symbol ξ)) ∧
      (∫ ξ, Complex.log (1 - (Λ⁻¹ : ℂ) * ν.symbol.symbol ξ)) =
        -∫ s : ℝ in 0..1,
          ∫ ξ, ((Λ⁻¹ : ℂ) * ν.symbol.symbol ξ) *
            (1 - (s : ℂ) * ((Λ⁻¹ : ℂ) * ν.symbol.symbol ξ))⁻¹ := by
  apply supportedComplexSourceFactor_principalLog_integral _ hΛ
  intro y
  exact physicalOrdinarySignedNu_noPositiveRealValue ε hδ hδt hl hε hεδ r hr j hσ
    hu huε b hang y

theorem centralControlledSignedNu_principalLog_integral (hdim : 2 ≤ d) (ε : ℝ≥0)
    {a δ t T s u Λ M : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (htT : t ≤ T) (hs : 0 ≤ s) (hs2 : s ≤ 2) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1) (hu : 0 < u) (huabs : |u| ≤ 1 / 2) (hM : 0 ≤ M)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (b : Point d → ℝ) (hb : ContDiff ℝ 1 b) (hv : ∀ y, |b y| ≤ 1)
    (hd : ∀ y, ‖fderiv ℝ b y‖ ≤ M)
    (hang : ∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5) :
    let J := centralInverseRootSourceFactor hdim ε hδ hδt htT hs hs2 hε r hr huabs
    let ν := controlledSignedNu ε ha t b hM hb hv hd J
    Integrable (fun ξ => Complex.log (1 - (Λ⁻¹ : ℂ) * ν.symbol.symbol ξ)) ∧
      (∫ ξ, Complex.log (1 - (Λ⁻¹ : ℂ) * ν.symbol.symbol ξ)) =
        -∫ s : ℝ in 0..1,
          ∫ ξ, ((Λ⁻¹ : ℂ) * ν.symbol.symbol ξ) *
            (1 - (s : ℂ) * ((Λ⁻¹ : ℂ) * ν.symbol.symbol ξ))⁻¹ := by
  apply supportedComplexSourceFactor_principalLog_integral _ hΛ
  intro y
  exact physicalCentralSignedNu_noPositiveRealValue ε (by omega) a t s hu r b hang y

end HighDimensionalNeumannPolya
