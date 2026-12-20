module

public import HighDimensionalNeumannPolya.ComplexSourceWordOperators
public import HighDimensionalNeumannPolya.BudgetedSymbolProjectionPaths

/-!
Finite-prefix projection estimates for actual controlled source symbols.
Every partial product contains the selected initial factor. The proved
commutator decay, and the exact single-projection trace integral, are
inserted into the Hilbert--Schmidt and cyclic trace estimates.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

structure SourceProjectionFactor (ε : ℝ≥0) (t : ℝ) (d : ℕ) where
  source : SupportedComplexSourceFactor ε t d
  valueBudget : ℝ≥0
  value_le : ∀ ξ : Point d, ‖source.factor.value (physicalMomentum ξ)‖ ≤ valueBudget
  commutatorBudget : ℝ≥0

def SourceProjectionFactor.budgeted {ε : ℝ≥0} {t : ℝ}
    (a : SourceProjectionFactor ε t d) : BudgetedSymbol d where
  symbol := a.source.symbol
  bound := a.valueBudget
  norm_le := a.value_le
  commutatorBound := a.commutatorBudget

def SourceProjectionFactor.layer {ε : ℝ≥0} {t : ℝ}
    (hd : 2 ≤ d) (a : SupportedComplexSourceFactor ε t d) (n : ℕ) (C : ℝ≥0) :
    SourceProjectionFactor ε t d where
  source := ⟨a.factor.layer n, a.factor.layer_sourceSupported a.source n⟩
  valueBudget := ⟨a.factor.bound * ((n : ℝ) + 3) ^ a.factor.degree, by
    exact mul_nonneg a.factor.bound_nonneg (pow_nonneg (by positivity) _)⟩
  value_le ξ := physicalComplexSourceLayerPiece_norm_le hd a.source a.factor.control
    a.factor.bound_nonneg n ξ
  commutatorBudget := C

theorem ComplexPhysicalSourceSupported.lower_minus_one {ε : ℝ≥0} {t : ℝ}
    {f : Point d → ℂ} (hs : ComplexPhysicalSourceSupported ε t f) :
    ComplexPhysicalLowerSupported (physicalLayerCoordinate ε t) (-1) f := by
  intro y hy
  apply hs y
  have hg : 0 ≤ physicalRegularization ε y := regularization_nonneg ε _
  change physicalXSymbol ε ((d : ℝ) / 2) t y + physicalRegularization ε y < -1 at hy
  linarith only [hg, hy]

theorem uniform_source_prefix_projection_bounds (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ a : SupportedComplexSourceFactor ε t d,
            ∀ as : List (SourceProjectionFactor ε t d),
              a.factor.degree +
                complexSourceWordDegree ((as.map SourceProjectionFactor.source).map
                  SupportedComplexSourceFactor.factor) ≤ N →
                  ∀ s : Finset (Fin d), ComplexPhysicalBandSupported s a.factor.value →
                    ∀ H : ℝ, ComplexPhysicalLowerSupported (physicalLayerCoordinate ε t) H
                      a.factor.value →
                        let B := domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
                          normalizedHeatLoss Ω hfinite (1 / 4)
                        let η := Real.sqrt (K * Real.exp (-(fullWeightExponent ε) * H -
                          (s.card : ℝ) / 32))
                        let M := fun n => (sourcePrefixSymbol a (as.map SourceProjectionFactor.source)
                          n).operator volume
                        let C := fun n => complexSourceWordBound
                          (sourcePrefixFactors a (as.map SourceProjectionFactor.source) n)
                        let letter := fun u : SourceProjectionFactor ε t d => u.budgeted.letter
                        (∀ u ∈ as, IsHilbertSchmidt (positionCommutator Ω u.source.symbol) ∧
                          hilbertSchmidtNorm (positionCommutator Ω u.source.symbol) ≤
                            u.commutatorBudget * Real.sqrt B) →
                          IsHilbertSchmidt (projectionPrefixDefect (positionProjection Ω)
                            (M 0) (as.map letter)) ∧
                            hilbertSchmidtNorm (projectionPrefixDefect (positionProjection Ω)
                              (M 0) (as.map letter)) ≤
                                η * prefixHilbertSchmidtBudget (fun n _ => n + 1) C letter 0 as *
                                  Real.sqrt B ∧
                            IsTraceClass (projectionPrefixDefect (positionProjection Ω)
                              (M 0) (as.map letter)) ∧
                            traceNorm (projectionPrefixDefect (positionProjection Ω)
                              (M 0) (as.map letter)) ≤
                                η * prefixTraceBudget (fun n _ => n + 1) C letter 0 as * B ∧
                            IsTraceClass (positionProjection Ω * M 0 *
                              projectionWord (positionProjection Ω) (as.map letter)) ∧
                            ‖operatorTrace (positionProjection Ω * M 0 *
                              projectionWord (positionProjection Ω) (as.map letter)) -
                                (domainVolume (Ω : Set (Point d)) : ℂ) *
                                  ∫ ξ, complexSourceWordValue
                                    (sourcePrefixFactors a (as.map SourceProjectionFactor.source)
                                      as.length) (physicalMomentum ξ)‖ ≤
                              η * prefixTraceBudget (fun n _ => n + 1) C letter 0 as * B := by
  obtain ⟨K, hK, D, hD⟩ := uniform_source_prefix_marked_commutators ε hT N
  refine ⟨K, hK, D, ?_⟩
  intro d hd Ω hfinite hpos t ht htT a as hN s hb H hl
  dsimp only
  intro hc
  let B := domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
    normalizedHeatLoss Ω hfinite (1 / 4)
  let η := Real.sqrt (K * Real.exp (-(fullWeightExponent ε) * H - (s.card : ℝ) / 32))
  let M := fun n => (sourcePrefixSymbol a (as.map SourceProjectionFactor.source) n).operator volume
  let C := fun n => complexSourceWordBound
    (sourcePrefixFactors a (as.map SourceProjectionFactor.source) n)
  let letter := fun u : SourceProjectionFactor ε t d => u.budgeted.letter
  have hB : 0 ≤ B := by
    have hw : 0 ≤ weyl d 1 ((d : ℝ) / 2) := by
      unfold weyl
      exact mul_nonneg (mul_nonneg (omega_pos d).le zero_le_one)
        (Real.rpow_nonneg (by positivity) _)
    exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg hw)
      (normalizedHeatLoss_nonneg Ω hfinite (1 / 4))
  have hmerge : ∀ n, (hn : n < as.length) →
      M (0 + n + 1) = M (0 + n) * (letter as[n]).operator := by
    intro n hn
    have hn' : n < (as.map SourceProjectionFactor.source).length := by
      simpa only [List.length_map] using hn
    simpa only [Nat.zero_add, List.getElem_map, M, letter,
      SourceProjectionFactor.budgeted, BudgetedSymbol.letter] using
      sourcePrefixSymbol_succ a (as.map SourceProjectionFactor.source) n hn'
  have hmarked : ∀ n, n ≤ as.length →
      IsHilbertSchmidt (M (0 + n) * positionProjection Ω - positionProjection Ω * M (0 + n)) ∧
        hilbertSchmidtNorm (M (0 + n) * positionProjection Ω - positionProjection Ω * M (0 + n)) ≤
          η * C (0 + n) * Real.sqrt B := by
    intro n _
    simpa only [Nat.zero_add, M, C, η, B, positionCommutator,
      ← ContinuousLinearMap.mul_def] using
      hD d hd Ω hfinite hpos t ht htT a (as.map SourceProjectionFactor.source)
        hN s hb H hl n
  have hcontrol : ∀ u ∈ as, ProjectionLetterControlled (positionProjection Ω) B (letter u) := by
    intro u hu
    exact u.budgeted.letter_controlled Ω B (hc u hu).1 (hc u hu).2
  have hdef := projectionPrefixDefect_finite_estimates (positionProjection Ω)
    (positionProjection_idempotent Ω) (norm_positionProjection_le Ω) hB (Real.sqrt_nonneg _)
    M C (fun n => complexSourceWordBound_nonneg _) letter as 0 hmerge hmarked hcontrol
  have hfreeEq := projectionPrefix_finite_freeProduct M letter as 0 hmerge
  rw [Nat.zero_add] at hfreeEq
  have hfree := sourcePrefixSymbol_position_trace Ω hfinite a (as.map SourceProjectionFactor.source)
    as.length
  have hclass : IsTraceClass (positionProjection Ω *
      (M 0 * projectionFreeProduct (as.map letter)) * positionProjection Ω) := by
    rw [hfreeEq]
    exact hfree.1
  have htrace := projectionPrefix_finite_relativeTrace (positionProjection Ω)
    (positionProjection_idempotent Ω) (norm_positionProjection_le Ω) hB (Real.sqrt_nonneg _)
    M C (fun n => complexSourceWordBound_nonneg _) letter as 0 hmerge hmarked hcontrol hclass
  rw [hfreeEq] at htrace
  change IsTraceClass (positionProjection Ω * M as.length * positionProjection Ω) ∧
    operatorTrace (positionProjection Ω * M as.length * positionProjection Ω) = _ at hfree
  rw [hfree.2] at htrace
  exact ⟨hdef.1, hdef.2.1, hdef.2.2.1, hdef.2.2.2, htrace.1, htrace.2⟩

end HighDimensionalNeumannPolya
