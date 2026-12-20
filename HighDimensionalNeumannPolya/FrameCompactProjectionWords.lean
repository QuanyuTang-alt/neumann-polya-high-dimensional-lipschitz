module

public import HighDimensionalNeumannPolya.RandomSupportedProjectionTrace

/-!
Actual projection words with any finite number of smooth angular
factors. Every vertex retains a compact radial multiplier. The word
and its free multiplier have uniform Hilbert--Schmidt reduction bounds
in each frame, derived from the literal ordinary commutators.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def frameCompactProductBudget : List SmoothAngularRadialWeight → ℝ
  | [] => 1
  | u :: us => (u.bound : ℝ) * frameCompactProductBudget us

def frameCompactCommutatorBudget (ε : ℝ≥0) (T : ℝ) :
    List SmoothAngularRadialWeight → ℝ
  | [] => 0
  | u :: us => (u.bound : ℝ) * frameCompactCommutatorBudget ε T us +
      (u.commutatorBound ε T : ℝ) * frameCompactProductBudget us

theorem frameCompactProductBudget_nonneg (us : List SmoothAngularRadialWeight) :
    0 ≤ frameCompactProductBudget us := by
  induction us with
  | nil => exact zero_le_one
  | cons u us ih => exact mul_nonneg u.bound.coe_nonneg ih

theorem frameCompactCommutatorBudget_nonneg (ε : ℝ≥0) (T : ℝ)
    (us : List SmoothAngularRadialWeight) :
    0 ≤ frameCompactCommutatorBudget ε T us := by
  induction us with
  | nil => exact le_rfl
  | cons u us ih =>
    exact add_nonneg (mul_nonneg u.bound.coe_nonneg ih)
      (mul_nonneg (u.commutatorBound ε T).coe_nonneg (frameCompactProductBudget_nonneg us))

variable {d : ℕ}

def frameCompactLetters (ε : ℝ≥0) (r : Point d) (v T : ℝ)
    (us : List SmoothAngularRadialWeight) (U : OrthogonalFrame d) :
    List (ProjectionLetter (FreeL2 d)) :=
  us.map (fun u => u.letter ε r v T U)

def frameCompactFreeSymbol (ε : ℝ≥0) (r : Point d) (v : ℝ)
    (us : List SmoothAngularRadialWeight) (U : OrthogonalFrame d) : BoundedSymbol (Point d) :=
  boundedSymbolProduct (us.map (fun u => u.symbol ε r v U))

theorem frameCompactLetters_budgets (ε : ℝ≥0) (r : Point d) (v T : ℝ)
    (us : List SmoothAngularRadialWeight) (U : OrthogonalFrame d) :
    projectionProductBudget (frameCompactLetters ε r v T us U) = frameCompactProductBudget us ∧
      projectionCommutatorBudget (frameCompactLetters ε r v T us U) =
        frameCompactCommutatorBudget ε T us := by
  induction us with
  | nil => exact ⟨rfl, rfl⟩
  | cons u us ih =>
    change (u.bound : ℝ) * projectionProductBudget (frameCompactLetters ε r v T us U) =
      (u.bound : ℝ) * frameCompactProductBudget us ∧
        (u.bound : ℝ) * projectionCommutatorBudget (frameCompactLetters ε r v T us U) +
          (u.commutatorBound ε T : ℝ) *
            projectionProductBudget (frameCompactLetters ε r v T us U) =
          (u.bound : ℝ) * frameCompactCommutatorBudget ε T us +
            (u.commutatorBound ε T : ℝ) * frameCompactProductBudget us
    rw [ih.1, ih.2]
    exact ⟨rfl, rfl⟩

theorem frameCompactFreeSymbol_operator (ε : ℝ≥0) (r : Point d) (v T : ℝ)
    (us : List SmoothAngularRadialWeight) (U : OrthogonalFrame d) :
    (frameCompactFreeSymbol ε r v us U).operator volume =
      projectionFreeProduct (frameCompactLetters ε r v T us U) := by
  induction us with
  | nil => exact boundedSymbolOne_operator volume
  | cons u us ih =>
    change (boundedSymbolMul (u.symbol ε r v U)
      (frameCompactFreeSymbol ε r v us U)).operator volume =
        (u.symbol ε r v U).operator volume *
          projectionFreeProduct (frameCompactLetters ε r v T us U)
    rw [boundedSymbolMul_operator, ih]

theorem weaklyMeasurable_frameCompactFreeSymbol (ε : ℝ≥0) (r : Point d) (v : ℝ)
    (us : List SmoothAngularRadialWeight) :
    WeaklyMeasurableOperators (fun U : OrthogonalFrame d =>
      (frameCompactFreeSymbol ε r v us U).operator volume) := by
  induction us with
  | nil =>
    simp only [frameCompactFreeSymbol, List.map_nil, boundedSymbolProduct,
      boundedSymbolOne_operator]
    exact WeaklyMeasurableOperators.const 1
  | cons u us ih =>
    simp only [frameCompactFreeSymbol, List.map_cons, boundedSymbolProduct,
      boundedSymbolMul_operator]
    exact (u.symbol_weaklyMeasurable ε r v).mul ih

theorem weaklyMeasurable_frameCompactProjectionWord (Ω : Opens (Point d))
    (ε : ℝ≥0) (r : Point d) (v T : ℝ) (us : List SmoothAngularRadialWeight) :
    WeaklyMeasurableOperators (fun U : OrthogonalFrame d =>
      projectionWord (positionProjection Ω) (frameCompactLetters ε r v T us U)) := by
  induction us with
  | nil => exact WeaklyMeasurableOperators.const _
  | cons u us ih =>
    exact ((WeaklyMeasurableOperators.const (positionProjection Ω)).mul
      (u.symbol_weaklyMeasurable ε r v)).mul ih

theorem frameCompactProjectionWord_reduction (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    {v t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    (us : List SmoothAngularRadialWeight) (hs : ∀ u ∈ us, v + u.radial.radius ≤ t)
    (U : OrthogonalFrame d) :
    let P := positionProjection Ω
    let Y := projectionWord P (frameCompactLetters ε r v T us U)
    let M := (frameCompactFreeSymbol ε r v us U).operator volume
    ‖M‖ ≤ frameCompactProductBudget us ∧
      IsHilbertSchmidt (M * P - P * M) ∧
      hilbertSchmidtNorm (M * P - P * M) ≤
        frameCompactCommutatorBudget ε T us * Real.sqrt (relativeHeatMass Ω hfinite) ∧
      IsHilbertSchmidt (Y - M * P) ∧ IsHilbertSchmidt (Y - P * M) ∧
      hilbertSchmidtNorm (Y - M * P) + hilbertSchmidtNorm (Y - P * M) ≤
        4 * frameCompactCommutatorBudget ε T us * Real.sqrt (relativeHeatMass Ω hfinite) := by
  let letters := frameCompactLetters ε r v T us U
  have hc : ∀ u ∈ letters, ProjectionLetterControlled (positionProjection Ω)
      (relativeHeatMass Ω hfinite) u := by
    intro u hu
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
    exact w.letter_controlled Ω hfinite hpos hd ε r hr (hs w hw) ht htT hp U
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd
  have hprod := projectionFreeProduct_norm_le (positionProjection Ω)
    (relativeHeatMass Ω hfinite) letters hc
  have hest := projectionWord_estimates (positionProjection Ω)
    (positionProjection_idempotent Ω) (norm_positionProjection_le Ω) hB letters hc
  have hred := projectionWord_reduction (positionProjection Ω)
    (positionProjection_idempotent Ω) (norm_positionProjection_le Ω) hB letters hc
  have hb := frameCompactLetters_budgets ε r v T us U
  rw [hb.1] at hprod
  rw [hb.2] at hest hred
  dsimp only [letters] at hprod hest hred
  simp only [← frameCompactFreeSymbol_operator ε r v T us U] at hprod hest hred
  exact ⟨hprod, hest.1, hest.2.1, hred.1, hred.2.1, hred.2.2⟩

theorem uniform_frameCompactProjectionWords {T : ℝ} :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ v : ℝ, ∀ ε : ℝ≥0, ∀ r : Point d,
          (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
            ∀ us : List SmoothAngularRadialWeight,
              (∀ u ∈ us, v + u.radial.radius ≤ t) → ∀ U : OrthogonalFrame d,
                let P := positionProjection Ω
                let Y := projectionWord P (frameCompactLetters ε r v T us U)
                let M := (frameCompactFreeSymbol ε r v us U).operator volume
                ‖M‖ ≤ frameCompactProductBudget us ∧
                  IsHilbertSchmidt (M * P - P * M) ∧
                  hilbertSchmidtNorm (M * P - P * M) ≤
                    frameCompactCommutatorBudget ε T us *
                      Real.sqrt (relativeHeatMass Ω hfinite) ∧
                  IsHilbertSchmidt (Y - M * P) ∧ IsHilbertSchmidt (Y - P * M) ∧
                  hilbertSchmidtNorm (Y - M * P) + hilbertSchmidtNorm (Y - P * M) ≤
                    4 * frameCompactCommutatorBudget ε T us *
                      Real.sqrt (relativeHeatMass Ω hfinite) := by
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * T)
  refine ⟨max D 4, ?_⟩
  intro d hd Ω hfinite hpos t ht htT v ε r hr us hs U
  have hd4 : 4 ≤ d := (le_max_right D 4).trans hd
  have hDd : (D : ℝ) ≤ d := by exact_mod_cast (le_max_left D 4).trans hd
  have hp : 2 * |t| ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht]
    linarith only [hD, hDd, htT]
  exact frameCompactProjectionWord_reduction Ω hfinite hpos hd4 ε r hr ht htT hp us hs U

end HighDimensionalNeumannPolya
