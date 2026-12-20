module

public import HighDimensionalNeumannPolya.ScalarApproximationCommutator

/-!
One finite separated collection approximates the original unpenalized
retained coefficient in every physical dimension and domain. The error
multiplier denotes the literal difference of the two source symbols,
and its position commutator retains the relative heat scale.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Polynomial ContDiff InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def retainedSeparatedError (as : List SeparatedScalarProfile) (a δ R : ℝ)
    (z : FixedProductRetainedPowers) (u : CompactRadialProfile)
    (α θ : CompactSmoothPairProfile) (v : Fin 5 → ℝ) : ℝ :=
  separatedScalarSum as v -
    envelopedRetainedScalarProduct (separatedScalarEnvelope u α θ)
      (retainedNumeratorProfile a R z) (inversePowerExtension δ z.powers.j) v

theorem contDiff_retainedSeparatedError (as : List SeparatedScalarProfile)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (R : ℝ)
    (z : FixedProductRetainedPowers) (u : CompactRadialProfile)
    (α θ : CompactSmoothPairProfile) :
    ContDiff ℝ ∞ (retainedSeparatedError as a δ R z u α θ) := by
  have hf := contDiff_retainedNumeratorProfile ha R z
  have hg := contDiff_inversePowerExtension hδ z.powers.j
  exact (contDiff_separatedScalarSum as).sub
    ((contDiff_separatedScalarEnvelope u α θ).mul
      ((hf.comp retainedXLinear.contDiff).mul (hg.comp retainedDenominatorLinear.contDiff)))

theorem physicalScalarPullback_retainedSeparatedError {d : ℕ}
    (as : List SeparatedScalarProfile) (ε : ℝ≥0) {a δ t : ℝ}
    (hδ : 0 < δ) (hδt : δ ≤ t) (R : ℝ) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (z : FixedProductRetainedPowers) (u : CompactRadialProfile)
    (α θ : CompactSmoothPairProfile) (y : Point d) :
    physicalScalarPullback ε t r (retainedSeparatedError as a δ R z u α θ) y =
      separatedScalarSum as (physicalScalarCoordinates ε ((d : ℝ) / 2) t r y) -
        separatedScalarEnvelope u α θ (physicalScalarCoordinates ε ((d : ℝ) / 2) t r y) *
          physicalFixedRetainedProduct ε a t 0 r R z y := by
  have hD := hδt.trans (frozenDSymbol_ge ε t r (momentumToFrequency y) hr)
  rw [physicalFixedRetainedProduct_eq_scalar ε a t R (hδ.trans_le hδt) r hr z]
  unfold physicalScalarPullback retainedSeparatedError envelopedRetainedScalarProduct
    retainedScalarProduct
  rw [retainedDenominatorLinear_physicalScalarCoordinates,
    inversePowerExtension_eq hδ hD]
  dsimp only
  rw [retainedDenominatorLinear_physicalScalarCoordinates]

theorem exists_retainedSeparatedPhysicalApproximation {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (η : ℝ≥0) (hη : 0 < η) (R : ℝ)
    (z : FixedProductRetainedPowers) (u : CompactRadialProfile)
    (α θ : CompactSmoothPairProfile) :
    ∃ as : List SeparatedScalarProfile, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ ε : ℝ≥0, ∀ t : ℝ, δ ≤ t → ∀ r : Point d,
        (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
          ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞),
            0 < volume (Ω : Set (Point d)) →
              ∃ m : BoundedSymbol (Point d),
                (∀ ξ : Point d, m.symbol ξ =
                  ((separatedScalarSum as
                      (physicalScalarCoordinates ε ((d : ℝ) / 2) t r (physicalMomentum ξ)) -
                    separatedScalarEnvelope u α θ
                      (physicalScalarCoordinates ε ((d : ℝ) / 2) t r (physicalMomentum ξ)) *
                        physicalFixedRetainedProduct ε a t 0 r R z (physicalMomentum ξ) : ℝ) : ℂ)) ∧
                ‖m.operator volume‖ ≤ η ∧
                  IsHilbertSchmidt (positionCommutator Ω m) ∧
                    hilbertSchmidtNorm (positionCommutator Ω m) ≤
                      η * Real.sqrt (scalarPullbackHeatConstant ε u.radius) *
                        Real.sqrt (relativeHeatMass Ω hfinite) := by
  obtain ⟨as, hs, happrox⟩ := exists_retainedCompactSeparated_C1_approximation_supported
    ha hδ hη R z u α θ
  let F := retainedSeparatedError as a δ R z u α θ
  have hF : ContDiff ℝ 1 F := (contDiff_retainedSeparatedError as ha hδ R z u α θ).of_le
    (by norm_num)
  have hv : ∀ v, |F v| ≤ η := fun v => (happrox v).1
  have hD : ∀ v, ‖fderiv ℝ F v‖ ≤ η := fun v => (happrox v).2
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (4 * (u.radius : ℝ))
  refine ⟨as, max 4 n₀, ?_⟩
  intro d hd ε t hδt r hr Ω hfinite hpos
  have hd4 : 4 ≤ d := (le_max_left 4 n₀).trans hd
  have hnd : (n₀ : ℝ) ≤ d := by exact_mod_cast (le_max_right 4 n₀).trans hd
  have hp : 2 * |(u.radius : ℝ)| ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg u.radius.coe_nonneg]
    linarith only [hn₀, hnd]
  let m := physicalScalarPullbackSymbol ε t r F hF η hv
  have hcomm := physicalScalarPullbackSymbol_commutator_control Ω hfinite hpos hd4 ε t
    u.radius.coe_nonneg hp r hr F hF η hv hD hs
  refine ⟨m, ?_, m.norm_operator_le volume, hcomm⟩
  intro ξ
  change ((physicalScalarPullback ε t r F (physicalMomentum ξ) : ℝ) : ℂ) = _
  rw [physicalScalarPullback_retainedSeparatedError as ε hδ hδt R r hr z u α θ]

end HighDimensionalNeumannPolya
