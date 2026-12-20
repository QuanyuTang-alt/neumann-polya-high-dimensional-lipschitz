module

public import HighDimensionalNeumannPolya.SourcePolynomialProducts

/-!
Actual smooth pieces in X+g. The decomposition is finite at each fixed
dimension. Each piece keeps source and angular support and has uniform
polynomial derivative control and a lower layer support bound.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def physicalSourceLayerPiece (ε : ℝ≥0) (t : ℝ) (n : ℕ)
    (f : Point d → ℝ) (y : Point d) : ℝ :=
  f y * physicalSmoothLayer ε t n y

theorem contDiff_physicalSourceLayerPiece {ε : ℝ≥0} (t : ℝ) (n : ℕ)
    {f : Point d → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (physicalSourceLayerPiece ε t n f) :=
  hf.mul (contDiff_physicalSmoothLayer ε t n)

theorem PhysicalSourceSupported.layerPiece {ε : ℝ≥0} {t : ℝ} {f : Point d → ℝ}
    (hs : PhysicalSourceSupported ε t f) (n : ℕ) :
    PhysicalSourceSupported ε t (physicalSourceLayerPiece ε t n f) :=
  hs.mul_right _

theorem PhysicalBandSupported.layerPiece {ε : ℝ≥0} {t : ℝ} {f : Point d → ℝ}
    {s : Finset (Fin d)} (hb : PhysicalBandSupported s f) (n : ℕ) :
    PhysicalBandSupported s (physicalSourceLayerPiece ε t n f) :=
  hb.mul_right _

theorem PhysicalSourceSupported.layerPiece_lowerSupported {ε : ℝ≥0} {t : ℝ}
    {f : Point d → ℝ} (hs : PhysicalSourceSupported ε t f) (n : ℕ) :
    PhysicalLowerSupported (physicalLayerCoordinate ε t) ((n : ℝ) - 1)
      (physicalSourceLayerPiece ε t n f) := by
  intro y hy
  change f y * smoothLayer n (physicalLayerCoordinate ε t y) = 0
  cases n with
  | zero =>
    simp only [Nat.cast_zero] at hy
    have hg : 0 ≤ physicalRegularization ε y := regularization_nonneg ε _
    have hx : physicalXSymbol ε ((d : ℝ) / 2) t y < -1 := by
      change physicalXSymbol ε ((d : ℝ) / 2) t y + physicalRegularization ε y <
        (0 : ℝ) - 1 at hy
      linarith only [hy, hg]
    rw [hs y hx, zero_mul]
  | succ n =>
    rw [smoothLayer_succ_zero_below n (by
      push_cast at hy
      linarith only [hy]), mul_zero]

theorem physicalSourceLayerPiece_zero_above (ε : ℝ≥0) (t : ℝ) (n : ℕ)
    (f : Point d → ℝ) (y : Point d)
    (hy : (n : ℝ) + 1 ≤ physicalLayerCoordinate ε t y) :
    physicalSourceLayerPiece ε t n f y = 0 := by
  change f y * smoothLayer n (physicalLayerCoordinate ε t y) = 0
  rw [smoothLayer_zero_above n hy, mul_zero]

theorem SourcePolynomialControl.layerPiece {ε : ℝ≥0} {t C : ℝ} {N : ℕ}
    {f : Point d → ℝ} (hc : SourcePolynomialControl ε t N C f)
    (hf : ContDiff ℝ 1 f) (hC : 0 ≤ C) (n : ℕ) :
    SourcePolynomialControl ε t (N + 1) (2 * C * sourceLayerConstant ε)
      (physicalSourceLayerPiece ε t n f) :=
  hc.mul hf (contDiff_physicalSmoothLayer ε t n) hC (sourceLayerConstant_nonneg ε)
    (sourcePolynomialControl_smoothLayer ε t n)

theorem physicalSourceLayerPiece_sum (ε : ℝ≥0) (t : ℝ) (K : ℕ)
    (f : Point d → ℝ) (y : Point d) :
    (∑ n ∈ Finset.range (K + 1), physicalSourceLayerPiece ε t n f y) =
      f y * (1 - Real.smoothTransition (physicalLayerCoordinate ε t y - K)) := by
  simp only [physicalSourceLayerPiece, physicalSmoothLayer]
  rw [← Finset.mul_sum, smoothLayer_sum]

theorem PhysicalSourceSupported.exists_finite_layer_decomposition {ε : ℝ≥0} {t : ℝ}
    {f : Point d → ℝ} (hs : PhysicalSourceSupported ε t f) :
    ∃ K : ℕ, ∀ ξ : Point d,
      (∑ n ∈ Finset.range (K + 1),
        physicalSourceLayerPiece ε t n f (physicalMomentum ξ)) = physicalRealSymbol f ξ := by
  obtain ⟨K, hK⟩ := exists_nat_ge ((d : ℝ) / 2 + t +
    80 * ε * (1 + 2 * Real.pi * frozenFrequencyRadius ε ((d : ℝ) / 2) (t + 1)))
  refine ⟨K, ?_⟩
  intro ξ
  rw [physicalSourceLayerPiece_sum]
  change f (physicalMomentum ξ) * (1 - Real.smoothTransition
    (physicalLayerCoordinate ε t (physicalMomentum ξ) - K)) = f (physicalMomentum ξ)
  by_cases hx : -1 ≤ frozenXSymbol ε ((d : ℝ) / 2) t ξ
  · have hξ : ‖ξ‖ ≤ frozenFrequencyRadius ε ((d : ℝ) / 2) (t + 1) := by
      by_contra hn
      have hneg := frozenXSymbol_neg_outside ε ((d : ℝ) / 2) (t + 1) ξ (lt_of_not_ge hn)
      unfold frozenXSymbol at hx hneg
      linarith only [hx, hneg]
    have hg := regularization_le ε ξ
    have hnorm : ‖physicalMomentum ξ‖ ≤
        2 * Real.pi * frozenFrequencyRadius ε ((d : ℝ) / 2) (t + 1) := by
      rw [norm_physicalMomentum]
      exact mul_le_mul_of_nonneg_left hξ (by positivity)
    have hg' := hg.trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) hnorm)
      (by positivity : 0 ≤ 40 * (ε : ℝ)))
    have hz : physicalLayerCoordinate ε t (physicalMomentum ξ) ≤ K := by
      rw [physicalLayerCoordinate_physicalMomentum, frozenXSymbol]
      nlinarith only [hg', hK, sq_nonneg ‖physicalMomentum ξ‖]
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hz)]
    ring
  · have hx' : physicalXSymbol ε ((d : ℝ) / 2) t (physicalMomentum ξ) < -1 := by
      rw [physicalXSymbol_physicalMomentum]
      exact lt_of_not_ge hx
    rw [hs _ hx', zero_mul]

end HighDimensionalNeumannPolya
