module

public import HighDimensionalNeumannPolya.SourcePrefixProjectionBounds

/-!
Actual source-layer letters have proved value and commutator budgets.
The uniform constants are chosen before the domain, the energy shift,
the layer and the source factor. Angular decay is retained as well.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def sourceProjectionHeatBudget (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) : ℝ :=
  domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
    normalizedHeatLoss Ω hfinite (1 / 4)

theorem sourceProjectionHeatBudget_nonneg (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) :
    0 ≤ sourceProjectionHeatBudget Ω hfinite := by
  have hw : 0 ≤ weyl d 1 ((d : ℝ) / 2) := by
    unfold weyl
    exact mul_nonneg (mul_nonneg (omega_pos d).le zero_le_one)
      (Real.rpow_nonneg (by positivity) _)
  exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg hw)
    (normalizedHeatLoss_nonneg Ω hfinite (1 / 4))

def sourceLayerCommutatorBudget (ε : ℝ≥0) (K : ℝ≥0) {t : ℝ}
    (a : SupportedComplexSourceFactor ε t d) (s : Finset (Fin d)) (n : ℕ) : ℝ≥0 :=
  ⟨a.factor.bound * Real.sqrt ((K : ℝ) *
    Real.exp (-(fullWeightExponent ε) * (n : ℝ) - (s.card : ℝ) / 32)),
    mul_nonneg a.factor.bound_nonneg (Real.sqrt_nonneg _)⟩

def budgetedSourceLayer (ε : ℝ≥0) (K : ℝ≥0) {t : ℝ} (hd : 2 ≤ d)
    (a : SupportedComplexSourceFactor ε t d) (s : Finset (Fin d)) (n : ℕ) :
    SourceProjectionFactor ε t d :=
  SourceProjectionFactor.layer hd a n (sourceLayerCommutatorBudget ε K a s n)

theorem uniform_source_layer_projection_budgets (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N : ℕ) :
    ∃ K : ℝ≥0, ∃ d₀ : ℕ, ∃ h₀ : 2 ≤ d₀, ∀ d : ℕ, ∀ hd : d₀ ≤ d,
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ a : SupportedComplexSourceFactor ε t d, a.factor.degree ≤ N →
            ∀ s : Finset (Fin d), ComplexPhysicalBandSupported s a.factor.value →
              ∀ n : ℕ,
                let u := budgetedSourceLayer ε K (h₀.trans hd) a s n
                IsHilbertSchmidt (positionCommutator Ω u.source.symbol) ∧
                  hilbertSchmidtNorm (positionCommutator Ω u.source.symbol) ≤
                    u.commutatorBudget * Real.sqrt (sourceProjectionHeatBudget Ω hfinite) ∧
                  ProjectionLetterControlled (positionProjection Ω)
                    (sourceProjectionHeatBudget Ω hfinite) u.budgeted.letter := by
  obtain ⟨K, hK, D, hD⟩ := uniform_complex_source_layer_commutator ε hT N
  refine ⟨⟨K, hK⟩, max D 2, le_max_right _ _, ?_⟩
  intro d hd Ω hfinite hpos t ht htT a hN s hb n
  dsimp only
  let u := budgetedSourceLayer ε ⟨K, hK⟩ ((le_max_right D 2).trans hd) a s n
  let B := sourceProjectionHeatBudget Ω hfinite
  have hB : 0 ≤ B := sourceProjectionHeatBudget_nonneg Ω hfinite
  have h := hD d ((le_max_left D 2).trans hd) Ω hfinite hpos t ht htT
    a.factor.bound a.factor.bound_nonneg a.factor.value a.source a.factor.smooth
      (a.factor.control.mono_degree a.factor.bound_nonneg hN) s hb n
  change hilbertSchmidtSq (positionCommutator Ω u.source.symbol) ≤ _ at h
  have hs : IsHilbertSchmidt (positionCommutator Ω u.source.symbol) :=
    h.trans_lt ENNReal.ofReal_lt_top
  have hrate : 0 ≤ K * Real.exp (-(fullWeightExponent ε) * (n : ℝ) - (s.card : ℝ) / 32) :=
    mul_nonneg hK (Real.exp_pos _).le
  have hn : hilbertSchmidtNorm (positionCommutator Ω u.source.symbol) ≤
      u.commutatorBudget * Real.sqrt B := by
    apply hilbertSchmidtNorm_le_scale_sqrt u.commutatorBudget.coe_nonneg
    apply hilbertSchmidtNorm_sq_le_of_bound (mul_nonneg (sq_nonneg _) hB)
    convert h using 1
    congr 1
    change (a.factor.bound *
      Real.sqrt (K * Real.exp (-(fullWeightExponent ε) * (n : ℝ) - (s.card : ℝ) / 32))) ^ 2 *
        sourceProjectionHeatBudget Ω hfinite = _
    rw [mul_pow, Real.sq_sqrt hrate]
    unfold sourceProjectionHeatBudget
    ring_nf
  exact ⟨hs, hn, u.budgeted.letter_controlled Ω B hs hn⟩

end HighDimensionalNeumannPolya
