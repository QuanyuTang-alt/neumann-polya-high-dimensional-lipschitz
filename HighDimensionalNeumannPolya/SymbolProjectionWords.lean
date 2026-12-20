module

public import HighDimensionalNeumannPolya.ProjectionWords
public import HighDimensionalNeumannPolya.BoundedSymbolProducts

/-!
Projection words in actual momentum multipliers. Their free trace is
the literal product integral, and the paired word estimate supplies
the relative trace error. No scalar trace identity is assumed.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def symbolProjectionLetter (m : BoundedSymbol (Point d)) (C : ℝ≥0) :
    ProjectionLetter (FreeL2 d) where
  operator := m.operator volume
  bound := m.bound
  commutatorBound := C

def symbolProjectionLetters (us : List (BoundedSymbol (Point d)))
    (C : BoundedSymbol (Point d) → ℝ≥0) : List (ProjectionLetter (FreeL2 d)) :=
  us.map (fun u => symbolProjectionLetter u (C u))

theorem symbolProjectionLetter_controlled (Ω : Opens (Point d)) {B : ℝ} (hB : 0 ≤ B)
    (m : BoundedSymbol (Point d)) (C : ℝ≥0)
    (h : hilbertSchmidtSq (positionCommutator Ω m) ≤ ENNReal.ofReal ((C : ℝ) ^ 2 * B)) :
    ProjectionLetterControlled (positionProjection Ω) B (symbolProjectionLetter m C) := by
  refine ⟨m.norm_operator_le volume, h.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  exact hilbertSchmidtNorm_le_scale_sqrt C.coe_nonneg
    (hilbertSchmidtNorm_sq_le_of_bound (mul_nonneg (sq_nonneg _) hB) h)

theorem symbolProjectionLetters_freeProduct (us : List (BoundedSymbol (Point d)))
    (C : BoundedSymbol (Point d) → ℝ≥0) :
    projectionFreeProduct (symbolProjectionLetters us C) =
      (boundedSymbolProduct us).operator volume := by
  induction us with
  | nil => exact (boundedSymbolOne_operator volume).symm
  | cons u us ih =>
    simp only [symbolProjectionLetters, List.map_cons, projectionFreeProduct,
      symbolProjectionLetter, boundedSymbolProduct, boundedSymbolMul_operator] at ⊢
    rw [← ih]
    rfl

theorem symbolProjectionWord_trace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0)
    (us : List (BoundedSymbol (Point d))) (hne : us ≠ [])
    (hs : ∀ u ∈ us, ∀ ξ : Point d, (R : ℝ) < ‖ξ‖ → u.symbol ξ = 0)
    {B : ℝ} (hB : 0 ≤ B) (C : BoundedSymbol (Point d) → ℝ≥0)
    (hc : ∀ u ∈ us, hilbertSchmidtSq (positionCommutator Ω u) ≤
      ENNReal.ofReal ((C u : ℝ) ^ 2 * B)) :
    IsTraceClass (projectionWord (positionProjection Ω) (symbolProjectionLetters us C)) ∧
      ‖operatorTrace (projectionWord (positionProjection Ω) (symbolProjectionLetters us C)) -
        (domainVolume (Ω : Set (Point d)) : ℂ) *
          ∫ ξ, (us.map (fun u => u.symbol ξ)).prod‖ ≤
            projectionTraceBudget (symbolProjectionLetters us C) * B := by
  have hfree := boundedSymbolProduct_position_trace Ω hfinite R us hne hs
  have hcontrol : ∀ u ∈ symbolProjectionLetters us C,
      ProjectionLetterControlled (positionProjection Ω) B u := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    exact symbolProjectionLetter_controlled Ω hB v (C v) (hc v hv)
  have hfreeClass : IsTraceClass (positionProjection Ω *
      projectionFreeProduct (symbolProjectionLetters us C) * positionProjection Ω) := by
    rw [symbolProjectionLetters_freeProduct]
    exact hfree.1
  have h := projectionWord_relativeTrace (positionProjection Ω)
    (positionProjection_idempotent Ω) (norm_positionProjection_le Ω) hB
      (symbolProjectionLetters us C) hcontrol hfreeClass
  simpa only [symbolProjectionLetters_freeProduct, hfree.2] using h

end HighDimensionalNeumannPolya
