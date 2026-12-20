module

public import HighDimensionalNeumannPolya.PhysicalRetainedPowers

/-!
On the actual retained X support the central penalty is identically
zero once the dimension exceeds the fixed radial threshold. The
original truncated multipliers, including all retained powers, agree
exactly for every penalty coefficient.
-/

@[expose] public noncomputable section

open Set TopologicalSpace
open scoped NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem physicalCentralCutoff_zero_on_retainedX (ε : ℝ≥0) {p t R : ℝ}
    (hp : 0 < p) (ht : 0 ≤ t) (hRp : 2 * (R + 1) ≤ p)
    (y : Point d) (hy : physicalXSymbol ε p t y ≤ R + 1) :
    physicalCentralCutoff p y = 0 := by
  have hg : 0 ≤ physicalRegularization ε y :=
    regularization_nonneg ε (momentumToFrequency y)
  have hnorm : p / 2 ≤ ‖y‖ ^ 2 := by
    unfold physicalXSymbol at hy
    linarith only [hy, ht, hg, hRp]
  apply FrozenTrial.centralCutoff_eq_zero
  exact (le_div_iff₀ hp).mpr (by linarith only [hnorm])

theorem frozenInverseSymbol_eq_unpenalized_on_retainedX (ε : ℝ≥0)
    {p t l R : ℝ} (hp : 0 < p) (ht : 0 ≤ t) (hRp : 2 * (R + 1) ≤ p)
    (r ξ : Point d) (hx : frozenXSymbol ε p t ξ ≤ R + 1) :
    frozenInverseSymbol ε p t l r ξ = frozenInverseSymbol ε p t 0 r ξ := by
  have hν := physicalCentralCutoff_zero_on_retainedX ε hp ht hRp
    (physicalMomentum ξ) (by rwa [physicalXSymbol_physicalMomentum])
  unfold frozenInverseSymbol
  rw [hν, mul_zero, zero_mul, add_zero]

theorem physicalInverseSymbol_eq_unpenalized_on_retainedX (ε : ℝ≥0)
    {p t l R : ℝ} (hp : 0 < p) (ht : 0 ≤ t) (hRp : 2 * (R + 1) ≤ p)
    (r y : Point d) (hx : physicalXSymbol ε p t y ≤ R + 1) :
    physicalInverseSymbol ε p t l r y = physicalInverseSymbol ε p t 0 r y := by
  unfold physicalInverseSymbol
  exact frozenInverseSymbol_eq_unpenalized_on_retainedX ε hp ht hRp r
    (momentumToFrequency y) (by rwa [← physicalXSymbol_eq])

theorem physicalFixedProduct_lowX_penalty_eq (ε : ℝ≥0) {t l R : ℝ}
    (ht : 0 ≤ t) (hR : 0 ≤ R) (hRp : 2 * (R + 1) ≤ (d : ℝ) / 2)
    (a : ℝ) (r : Point d) (m n j : ℕ) :
    physicalLowXCutoff ε t R (physicalFixedProduct ε a t l r m n j) =
      physicalLowXCutoff ε t R (physicalFixedProduct ε a t 0 r m n j) := by
  funext y
  by_cases hx : R + 1 ≤ physicalXSymbol ε ((d : ℝ) / 2) t y
  · rw [physicalLowXCutoff_zero ε t R _ _ hx,
      physicalLowXCutoff_zero ε t R _ _ hx]
  · have hp : 0 < (d : ℝ) / 2 := by
      linarith only [hR, hRp]
    unfold physicalLowXCutoff physicalFixedProduct
    rw [physicalInverseSymbol_eq_unpenalized_on_retainedX ε hp ht hRp r y
      (lt_of_not_ge hx).le]

theorem physicalLowXPower_eq_cutoff_mul (ε : ℝ≥0) (t R : ℝ) (q : ℕ)
    (f : Point d → ℝ) (y : Point d) :
    physicalLowXPower ε t R (q + 1) f y =
      physicalLowXCutoff ε t R f y *
        (1 - physicalHighMark (physicalXSymbol ε ((d : ℝ) / 2) t) R y) ^ q := by
  unfold physicalLowXPower physicalLowXCutoff
  rw [pow_succ]
  ring

theorem physicalFixedRetainedProduct_penalty_eq (ε : ℝ≥0) {t l R : ℝ}
    (ht : 0 ≤ t) (hR : 0 ≤ R) (hRp : 2 * (R + 1) ≤ (d : ℝ) / 2)
    (a : ℝ) (r : Point d) (z : FixedProductRetainedPowers) (hz : 0 < z.q) :
    physicalFixedRetainedProduct ε a t l r R z =
      physicalFixedRetainedProduct ε a t 0 r R z := by
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z.q ≠ 0)
  funext y
  unfold physicalFixedRetainedProduct
  rw [hq, physicalLowXPower_eq_cutoff_mul, physicalLowXPower_eq_cutoff_mul,
    physicalFixedProduct_lowX_penalty_eq ε ht hR hRp]

theorem fixedProductLowXSymbol_penalty_operator_eq (ε : ℝ≥0)
    {a δ t l R : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hR : 0 ≤ R) (hRp : 2 * (R + 1) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (z : FixedProductPowers) :
    (fixedProductLowXSymbol ε a ha δ t l R hδ hδt hl hR r hr z).operator
        MeasureTheory.volume =
      (fixedProductLowXSymbol ε a ha δ t 0 R hδ hδt le_rfl hR r hr z).operator
        MeasureTheory.volume := by
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  change ((physicalLowXCutoff ε t R
      (physicalFixedProduct ε a t l r z.m z.n z.j) (physicalMomentum ξ) : ℝ) : ℂ) = _
  rw [physicalFixedProduct_lowX_penalty_eq ε (hδ.le.trans hδt) hR hRp]
  rfl

theorem uniform_fixedRetainedPenaltyRemoval {R : ℝ} (hR : 0 ≤ R) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ≥0,
      ∀ t : ℝ, 0 ≤ t → ∀ a l : ℝ, ∀ r : Point d,
        ∀ z : FixedProductRetainedPowers, 0 < z.q →
          physicalFixedRetainedProduct ε a t l r R z =
            physicalFixedRetainedProduct ε a t 0 r R z := by
  obtain ⟨d₀, hd₀⟩ := exists_nat_ge (4 * (R + 1))
  refine ⟨d₀, ?_⟩
  intro d hd ε t ht a l r z hz
  have hdd : (d₀ : ℝ) ≤ d := by exact_mod_cast hd
  apply physicalFixedRetainedProduct_penalty_eq ε ht hR _ a r z hz
  linarith only [hd₀, hdd]

end HighDimensionalNeumannPolya
