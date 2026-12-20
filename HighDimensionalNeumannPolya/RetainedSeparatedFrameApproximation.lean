module

public import HighDimensionalNeumannPolya.RetainedSeparatedPhysicalApproximation
public import HighDimensionalNeumannPolya.FrameScalarApproximationCommutator
public import HighDimensionalNeumannPolya.SmallMultiplierSourceTrace

/-!
The same finite separated approximation in every orthogonal frame.
The dimensional support threshold is chosen before the approximation
accuracy. The actual error's source trace constant is also independent
of that accuracy and of the separated polynomial collection.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Polynomial ContDiff InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem exists_retainedSeparatedFrameApproximation {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (R : ℝ)
    (z : FixedProductRetainedPowers) (u : CompactRadialProfile)
    (α θ : CompactSmoothPairProfile) :
    ∃ d₀ : ℕ, ∀ η : ℝ≥0, 0 < η →
      ∃ as : List SeparatedScalarProfile, ∀ d : ℕ, d₀ ≤ d →
        ∀ ε : ℝ≥0, ∀ t : ℝ, δ ≤ t → ∀ r : Point d,
          (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
          ∀ Ω : Opens (Point d),
          ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞),
          0 < volume (Ω : Set (Point d)) → ∀ U : OrthogonalFrame d,
          ∃ m : BoundedSymbol (Point d),
            (∀ ξ, m.symbol ξ =
              ((separatedScalarSum as
                  (physicalScalarCoordinates ε ((d : ℝ) / 2) t r
                    (frameIsometry U (physicalMomentum ξ))) -
                separatedScalarEnvelope u α θ
                  (physicalScalarCoordinates ε ((d : ℝ) / 2) t r
                    (frameIsometry U (physicalMomentum ξ))) *
                  physicalFixedRetainedProduct ε a t 0 r R z
                    (frameIsometry U (physicalMomentum ξ)) : ℝ) : ℂ)) ∧
            (∀ ξ, ‖m.symbol ξ‖ ≤ η) ∧
            ‖m.operator volume‖ ≤ η ∧
            IsHilbertSchmidt (positionCommutator Ω m) ∧
            hilbertSchmidtNorm (positionCommutator Ω m) ≤
              η * Real.sqrt (scalarPullbackHeatConstant ε u.radius) *
                Real.sqrt (relativeHeatMass Ω hfinite) := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (4 * (u.radius : ℝ))
  refine ⟨max 4 n₀, ?_⟩
  intro η hη
  obtain ⟨as, hs, happrox⟩ := exists_retainedCompactSeparated_C1_approximation_supported
    ha hδ hη R z u α θ
  let F := retainedSeparatedError as a δ R z u α θ
  have hF : ContDiff ℝ 1 F := (contDiff_retainedSeparatedError as ha hδ R z u α θ).of_le
    (by norm_num)
  have hv : ∀ v, |F v| ≤ η := fun v => (happrox v).1
  have hD : ∀ v, ‖fderiv ℝ F v‖ ≤ η := fun v => (happrox v).2
  refine ⟨as, ?_⟩
  intro d hd ε t hδt r hr Ω hfinite hpos U
  have hd4 : 4 ≤ d := (le_max_left 4 n₀).trans hd
  have hnd : (n₀ : ℝ) ≤ d := by exact_mod_cast (le_max_right 4 n₀).trans hd
  have hp : 2 * |(u.radius : ℝ)| ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg u.radius.coe_nonneg]
    linarith only [hn₀, hnd]
  let m := framePhysicalScalarPullbackSymbol ε t r F hF η hv U
  have hcomm := framePhysicalScalarPullbackSymbol_commutator_control Ω hfinite hpos hd4 ε t
    u.radius.coe_nonneg hp r hr F hF η hv hD hs U
  refine ⟨m, ?_, m.norm_le, m.norm_operator_le volume, hcomm⟩
  intro ξ
  change ((physicalScalarPullback ε t r F (frameIsometry U (physicalMomentum ξ)) : ℝ) : ℂ) = _
  rw [physicalScalarPullback_retainedSeparatedError as ε hδ hδt R r hr z u α θ]

theorem retainedSeparatedFrame_sourceTrace_approximation {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (ε : ℝ≥0) (T R : ℝ)
    (z : FixedProductRetainedPowers) (u : CompactRadialProfile)
    (α θ : CompactSmoothPairProfile) (τ : ℝ≥0) (hτ : 0 < τ)
    (b c : SourceFrameCompactLetter) (bs : List SourceFrameCompactLetter) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, ∀ η : ℝ≥0, 0 < η →
      ∃ as : List SeparatedScalarProfile, ∀ d : ℕ, d₀ ≤ d →
        ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞),
        0 < volume (Ω : Set (Point d)) → ∀ r : Point d,
        (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
        ∀ v t : ℝ, δ ≤ t →
        (∀ x ∈ b :: c :: bs, v + x.weight.radial.radius ≤ t) →
        v + (sourceFrameCompactCutoff (b :: c :: bs)).radius ≤ t →
        0 ≤ t → t ≤ T → 2 * |t| ≤ (d : ℝ) / 2 → ∀ U : OrthogonalFrame d,
        ∃ m : BoundedSymbol (Point d),
          (∀ ξ, m.symbol ξ =
            ((separatedScalarSum as
                (physicalScalarCoordinates ε ((d : ℝ) / 2) t r
                  (frameIsometry U (physicalMomentum ξ))) -
              separatedScalarEnvelope u α θ
                (physicalScalarCoordinates ε ((d : ℝ) / 2) t r
                  (frameIsometry U (physicalMomentum ξ))) *
                physicalFixedRetainedProduct ε a t 0 r R z
                  (frameIsometry U (physicalMomentum ξ)) : ℝ) : ℂ)) ∧
          ‖sourceFrameMarkedRelativeTrace Ω v τ hτ ε r m (b :: c :: bs) U‖ ≤
            η * K * relativeHeatMass Ω hfinite := by
  let C : ℝ≥0 := ⟨Real.sqrt (scalarPullbackHeatConstant ε u.radius), Real.sqrt_nonneg _⟩
  obtain ⟨K, hK, hbound⟩ :=
    smallMultiplier_sourceFrameTrace_constant ε T C τ hτ b c bs
  obtain ⟨n₀, happrox⟩ := exists_retainedSeparatedFrameApproximation ha hδ R z u α θ
  refine ⟨K, hK, max 4 n₀, ?_⟩
  intro η hη
  obtain ⟨as, has⟩ := happrox η hη
  refine ⟨as, ?_⟩
  intro d hd Ω hfinite hpos r hr v t hδt hprofiles hcut ht htT hp U
  obtain ⟨m, hm, hsmall, _, hmc, hcnm⟩ := has d ((le_max_right 4 n₀).trans hd)
    ε t hδt r hr Ω hfinite hpos U
  exact ⟨m, hm, hbound d Ω hfinite hpos ((le_max_left 4 n₀).trans hd) r hr η
    (by exact_mod_cast hη) m hsmall hmc hcnm v t hprofiles hcut ht htT hp U⟩

end HighDimensionalNeumannPolya
