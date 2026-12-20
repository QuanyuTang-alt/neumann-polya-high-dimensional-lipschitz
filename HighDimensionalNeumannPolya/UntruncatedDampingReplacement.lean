module

public import HighDimensionalNeumannPolya.LowXDampingReplacement
public import HighDimensionalNeumannPolya.FrozenRadialBound

/-!
The literal untruncated numerator with the squared position kernel.
Exact eventual stationarity transfers the cutoff-independent heat
replacement estimates to this numerator.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem fixedProductLowXSquareOperator_eq_sandwich (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (z w : FixedProductPowers) :
    fixedProductLowXSquareOperator Ω ε a ha t l R (hδ.trans_le hδt) hl r hr z w =
      (fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr z).operator volume *
        shellDoubleCommutator Ω (supportedMomentumShellTime (d := d) ε t) *
          (fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr w).operator volume := by
  have he (v : FixedProductPowers) :
      (fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr v).operator volume =
        (supportedPolynomialBoundedSymbol
          (contDiff_physicalLowXCutoff t R
            (contDiff_physicalFixedProduct ε ha (hδ.trans_le hδt) hl r hr v.m v.n v.j))
          ((physicalFixedProduct_supported ε ha t l r v.m v.n v.j).lowXCutoff R)).operator
            volume :=
    BoundedSymbol.operator_eq_of_symbol_eq _ _ _ (fun _ => rfl)
  rw [he z, he w]
  rfl

theorem fixedProductLowXSquareOperator_eq_untruncated (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (hbound : frozenRadialUpperBound ε ((d : ℝ) / 2) t ≤ R) (z w : FixedProductPowers) :
    fixedProductLowXSquareOperator Ω ε a ha t l R (hδ.trans_le hδt) hl r hr z w =
      frozenFixedProductSquareOperator Ω ε a ha t l (hδ.trans_le hδt) hl r hr
        z.m z.n z.j w.m w.n w.j := by
  rw [fixedProductLowXSquareOperator_eq_sandwich Ω ε ha hδ hδt hl hR r hr z w,
    fixedProductLowXSymbol_eq_untruncated ε ha hδ hδt hl hR r hr hbound z,
    fixedProductLowXSymbol_eq_untruncated ε ha hδ hδt hl hR r hr hbound w]
  rfl

def fixedSquareNumerator (Ω : Opens (Point d)) (ε : ℝ≥0)
    (a : ℝ) (ha : 0 < a) (t l : ℝ) (ht : 0 < t) (hl : 0 ≤ l)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  let w := fixedProductWordSymbol ε a ha t l ht hl r hr
  threeWeightNumerator (positionProjection Ω) ((w fixedLowXRootPowers).operator volume)
    ((w fixedLowXXRootPowers).operator volume) ((w fixedLowXSquarePowers).operator volume)
    (frozenFixedProductSquareOperator Ω ε a ha t l ht hl r hr 0 0 1 0 0 1)

theorem fixedLowXSquareNumerator_eq_untruncated (Ω : Opens (Point d)) (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hR : 0 ≤ R)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (hbound : frozenRadialUpperBound ε ((d : ℝ) / 2) t ≤ R) :
    fixedLowXSquareNumerator Ω ε a ha δ t l R hδ hδt hl hR r hr =
      fixedSquareNumerator Ω ε a ha t l (hδ.trans_le hδt) hl r hr := by
  simp only [fixedLowXSquareNumerator, fixedSquareNumerator,
    fixedProductLowXSymbol_eq_untruncated ε ha hδ hδt hl hR r hr hbound,
    fixedProductLowXSquareOperator_eq_untruncated Ω ε ha hδ hδt hl hR r hr hbound,
    fixedLowXRootPowers]

theorem uniform_fixedNumerator_damping_replacement (ε : ℝ≥0) {a δ T : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδT : δ ≤ T) :
    ∃ C₂ C₁ : ℝ, 0 ≤ C₂ ∧ 0 ≤ C₁ ∧ ∃ d₀ : ℕ,
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
        ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
          ∀ t : ℝ, ∀ hδt : δ ≤ t, t ≤ T →
            ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ 2 → ∀ r : Point d,
              ∀ hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val,
                ∀ τ : ℝ≥0, ∀ hτ : 0 < τ, ∀ m : BoundedSymbol (Point d),
                  let Δ := fixedSquareNumerator Ω ε a ha t l (hδ.trans_le hδt) hl r hr -
                    fixedDampedNumerator Ω ε a ha t l (hδ.trans_le hδt) hl r hr τ hτ
                  IsHilbertSchmidt Δ ∧
                    hilbertSchmidtNorm Δ ≤ (τ : ℝ) * C₂ *
                      Real.sqrt (relativeHeatMass Ω hfinite) ∧
                    IsTraceClass (positionProjection Ω * m.operator volume * Δ) ∧
                      ‖operatorTrace (positionProjection Ω * m.operator volume * Δ)‖ ≤
                        (m.bound : ℝ) * (τ : ℝ) * C₁ * relativeHeatMass Ω hfinite := by
  obtain ⟨C₂, C₁, hC₂, hC₁, d₀, h⟩ :=
    uniform_fixedLowXNumerator_damping_replacement ε ha hδ hδT
  refine ⟨C₂, C₁, hC₂, hC₁, d₀, ?_⟩
  intro d hd Ω hfinite hpos t hδt htT l hl hl2 r hr τ hτ m
  let R := max (0 : ℝ) (frozenRadialUpperBound ε ((d : ℝ) / 2) t)
  have hR : 0 ≤ R := le_max_left _ _
  have hbound : frozenRadialUpperBound ε ((d : ℝ) / 2) t ≤ R := le_max_right _ _
  have hresult := h d hd Ω hfinite hpos t hδt htT l hl hl2 R hR r hr τ hτ m
  dsimp only at hresult
  rw [fixedLowXSquareNumerator_eq_untruncated Ω ε ha hδ hδt hl hR r hr hbound,
    fixedLowXDampedNumerator_eq_untruncated Ω ε ha hδ hδt hl hR r hr τ hτ hbound] at hresult
  exact hresult

end HighDimensionalNeumannPolya
