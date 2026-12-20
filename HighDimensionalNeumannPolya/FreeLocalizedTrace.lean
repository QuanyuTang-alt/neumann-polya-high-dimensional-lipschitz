module

public import HighDimensionalNeumannPolya.PositionMultiplierTrace
public import HighDimensionalNeumannPolya.FrequencySupported

/-!
The scalar trace of a genuine localized, compactly supported multiplier.
An enclosing frequency-ball multiplier supplies the second
Hilbert--Schmidt factor; no trace is assigned to a noncompact free
multiplier on the whole space.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem frequencyBallSymbol_selfAdjoint (R : ℝ≥0) :
    IsSelfAdjoint ((frequencyBallSymbol (d := d) R).operator volume) :=
  (frequencyBallSymbol R).operator_selfAdjoint volume (fun ξ => by
    by_cases hξ : ξ ∈ Metric.closedBall 0 (R : ℝ) <;>
      simp [frequencyBallSymbol, truncateSymbol, hξ])

theorem frequencyBallSymbol_norm_sq_integrable (R : ℝ≥0) :
    Integrable (fun ξ : Point d => ‖(frequencyBallSymbol R).symbol ξ‖ ^ 2) := by
  apply boundedSymbol_norm_sq_integrable_of_support _ R
  intro ξ hξ
  simp only [frequencyBallSymbol, truncateSymbol, indicator_of_notMem hξ]

theorem frequencyBallSymbol_mul_supported (R : ℝ≥0)
    (n : BoundedSymbol (Point d))
    (hn : ∀ ξ, (R : ℝ) < ‖ξ‖ → n.symbol ξ = 0) (ξ : Point d) :
    (starRingEnd ℂ) ((frequencyBallSymbol R).symbol ξ) * n.symbol ξ = n.symbol ξ := by
  by_cases hξ : ξ ∈ Metric.closedBall 0 (R : ℝ)
  · simp only [frequencyBallSymbol, truncateSymbol, indicator_of_mem hξ,
      map_one, one_mul]
  · have hout : (R : ℝ) < ‖ξ‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hξ
    simp only [frequencyBallSymbol, truncateSymbol, indicator_of_notMem hξ,
      map_zero, hn ξ hout, mul_zero]

theorem frequencyBallMultiplier_mul_supported (R : ℝ≥0)
    (n : BoundedSymbol (Point d))
    (hn : ∀ ξ, (R : ℝ) < ‖ξ‖ → n.symbol ξ = 0) :
    (frequencyBallSymbol R).operator volume * n.operator volume = n.operator volume := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [(frequencyBallSymbol R).operator_coeFn volume (n.operator volume f),
    n.operator_coeFn volume f] with ξ hm hn'
  change (frequencyBallSymbol R).operator volume (n.operator volume f) ξ =
    n.operator volume f ξ
  rw [hm, hn', ← mul_assoc]
  have hre (ξ : Point d) :
      (starRingEnd ℂ) ((frequencyBallSymbol R).symbol ξ) =
        (frequencyBallSymbol R).symbol ξ := by
    by_cases hξ : ξ ∈ Metric.closedBall 0 (R : ℝ) <;>
      simp [frequencyBallSymbol, truncateSymbol, hξ]
  rw [← hre ξ, frequencyBallSymbol_mul_supported R n hn]

/-- Remove a frequency cutoff on the range of an operator.
The proof takes adjoints before specializing to any concrete kernels. -/
theorem localized_adjoint_product {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M P A : H →L[ℂ] H}
    (hM : IsSelfAdjoint M) (hP : IsSelfAdjoint P) (ha : M * A = A) :
    (M * P).adjoint * A = P * A := by
  have hp : (M * P).adjoint = P.adjoint * M.adjoint :=
    ContinuousLinearMap.adjoint_comp M P
  rw [hp, hM.adjoint_eq, hP.adjoint_eq, mul_assoc, ha]

theorem supported_positionMultiplier_trace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0)
    (n : BoundedSymbol (Point d))
    (hn : ∀ ξ, (R : ℝ) < ‖ξ‖ → n.symbol ξ = 0)
    (hi : Integrable (fun ξ => ‖n.symbol ξ‖ ^ 2)) :
    IsTraceClass (positionProjection Ω * n.operator volume * positionProjection Ω) ∧
      operatorTrace (positionProjection Ω * n.operator volume * positionProjection Ω) =
        (domainVolume (Ω : Set (Point d)) : ℂ) * ∫ ξ, n.symbol ξ := by
  have hp := positionMultiplier_pairing_trace Ω hfinite (frequencyBallSymbol R) n
    (frequencyBallSymbol_norm_sq_integrable R) hi
  have he :
      ((frequencyBallSymbol R).operator volume * positionProjection Ω).adjoint *
          (n.operator volume * positionProjection Ω) =
        positionProjection Ω * n.operator volume * positionProjection Ω := by
    rw [localized_adjoint_product (frequencyBallSymbol_selfAdjoint R)
      (positionProjection_selfAdjoint Ω) (show (frequencyBallSymbol R).operator volume *
        (n.operator volume * positionProjection Ω) = n.operator volume * positionProjection Ω by
          rw [← mul_assoc, frequencyBallMultiplier_mul_supported R n hn]), mul_assoc]
  rw [he] at hp
  refine ⟨hp.1, hp.2.trans ?_⟩
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (frequencyBallSymbol_mul_supported R n hn)

theorem shellTestSymbol_supported {g : ℝ → ℂ} (hg : Measurable g)
    (hg₀ : g 0 = 0) (b : ℝ≥0) (hgb : ∀ x, ‖g x‖ ≤ b)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    ∀ ξ : Point d, (frozenFrequencyRadius 0 ((d : ℝ) / 2) t : ℝ) < ‖ξ‖ →
      (shellTestSymbol g hg b hgb h hk t).symbol ξ = 0 := by
  intro ξ hξ
  have hx := frozenXSymbol_neg_outside 0 ((d : ℝ) / 2) t ξ hξ
  rw [frozenXSymbol_zero_eq_shellX] at hx
  change g (edgeProfile k .numerator (shellX d t ξ)) = 0
  rw [(h.profiles .numerator).zero _ hx.le, hg₀]

theorem shellTest_positionMultiplier_trace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {g : ℝ → ℂ} (hg : Measurable g)
    (hg₀ : g 0 = 0) (b : ℝ≥0) (hgb : ∀ x, ‖g x‖ ≤ b)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    IsTraceClass (positionProjection Ω *
      (shellTestSymbol g hg b hgb h hk t).operator volume * positionProjection Ω) ∧
      operatorTrace (positionProjection Ω *
        (shellTestSymbol g hg b hgb h hk t).operator volume * positionProjection Ω) =
        (domainVolume (Ω : Set (Point d)) : ℂ) *
          ∫ ξ, g (edgeProfile k .numerator (shellX d t ξ)) :=
  supported_positionMultiplier_trace Ω hfinite (frozenFrequencyRadius 0 ((d : ℝ) / 2) t)
    _ (shellTestSymbol_supported hg hg₀ b hgb h hk t)
    (shellTestSymbol_norm_sq_integrable hg hg₀ b hgb h hk t)

end HighDimensionalNeumannPolya
