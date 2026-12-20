module

public import HighDimensionalNeumannPolya.ComplexSourceCommutators

/-!
Dimension-independent polynomial supremum bounds for actual source
layers. A unit direction perpendicular to the momentum removes the
directional coordinate from the simultaneous source value bound.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem exists_unit_perpendicular_momentum (hd : 2 ≤ d) (y : Point d) :
    ∃ e : Point d, ‖e‖ = 1 ∧ ⟪y, e⟫_ℝ = 0 := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have hval := congrArg Fin.val h
    change 0 = 1 at hval
    omega
  let z : Point d := EuclideanSpace.single i (-y j) + EuclideanSpace.single j (y i)
  have hzinner : ⟪y, z⟫_ℝ = 0 := by
    simp only [z, inner_add_right, EuclideanSpace.inner_single_right, conj_trivial]
    ring
  by_cases hz : z = 0
  · have hyi : y i = 0 := by
      have h := congrArg (fun v : Point d => v j) hz
      simpa only [z, PiLp.add_apply, PiLp.single_apply, hij, Ne.symm hij,
        ↓reduceIte, PiLp.zero_apply, zero_add] using h
    refine ⟨EuclideanSpace.single i 1, ?_, ?_⟩
    · simp only [EuclideanSpace.single, PiLp.norm_single, norm_one]
    · simp only [EuclideanSpace.inner_single_right, conj_trivial, hyi, mul_zero]
  · refine ⟨‖z‖⁻¹ • z, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
    · rw [inner_smul_right, hzinner, mul_zero]

theorem ComplexSourcePolynomialControl.value_without_direction
    {ε : ℝ≥0} {t C : ℝ} {N : ℕ} {f : Point d → ℂ}
    (hc : ComplexSourcePolynomialControl ε t N C f) (hd : 2 ≤ d)
    (ξ : Point d) (hx : -1 ≤ frozenXSymbol ε ((d : ℝ) / 2) t ξ) :
    ‖f (physicalMomentum ξ)‖ ≤
      C * (1 + max (frozenXSymbol ε ((d : ℝ) / 2) t ξ) 0 + regularization ε ξ) ^ N := by
  obtain ⟨e, he, hy⟩ := exists_unit_perpendicular_momentum hd (physicalMomentum ξ)
  have h := (hc e he ξ hx).1
  simpa only [sourcePolynomialBase, hy, abs_zero, add_zero] using h

theorem physicalComplexSourceLayerPiece_norm_le
    {ε : ℝ≥0} {t C : ℝ} {N : ℕ} {f : Point d → ℂ}
    (hd : 2 ≤ d) (hs : ComplexPhysicalSourceSupported ε t f)
    (hc : ComplexSourcePolynomialControl ε t N C f) (hC : 0 ≤ C)
    (n : ℕ) (ξ : Point d) :
    ‖physicalComplexSourceLayerPiece ε t n f (physicalMomentum ξ)‖ ≤
      C * ((n : ℝ) + 3) ^ N := by
  have hnon : 0 ≤ C * ((n : ℝ) + 3) ^ N := by positivity
  by_cases hx : -1 ≤ frozenXSymbol ε ((d : ℝ) / 2) t ξ
  · by_cases hl : (n : ℝ) + 1 ≤ physicalLayerCoordinate ε t (physicalMomentum ξ)
    · rw [physicalComplexSourceLayerPiece_zero_above ε t n f _ hl, norm_zero]
      exact hnon
    · have hmax : max (frozenXSymbol ε ((d : ℝ) / 2) t ξ) 0 ≤
          frozenXSymbol ε ((d : ℝ) / 2) t ξ + 1 := by
        exact max_le (by linarith) (by linarith)
      have hB : 1 + max (frozenXSymbol ε ((d : ℝ) / 2) t ξ) 0 + regularization ε ξ ≤
          (n : ℝ) + 3 := by
        rw [physicalLayerCoordinate_physicalMomentum] at hl
        linarith only [lt_of_not_ge hl, hmax]
      have hB0 : 0 ≤ 1 + max (frozenXSymbol ε ((d : ℝ) / 2) t ξ) 0 +
          regularization ε ξ := by
        have hg := regularization_nonneg ε ξ
        have hX := le_max_right (frozenXSymbol ε ((d : ℝ) / 2) t ξ) 0
        linarith
      have hv := (hc.value_without_direction hd ξ hx).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB0 hB N) hC)
      have hpiece : ‖physicalComplexSourceLayerPiece ε t n f (physicalMomentum ξ)‖ ≤
          ‖f (physicalMomentum ξ)‖ := by
        rw [physicalComplexSourceLayerPiece, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (norm_nonneg _) (smoothLayer_abs_le_one n _)
      exact hpiece.trans hv
  · have hzero := hs (physicalMomentum ξ) (by
      rw [physicalXSymbol_physicalMomentum]
      exact lt_of_not_ge hx)
    simp only [physicalComplexSourceLayerPiece, hzero, zero_mul, norm_zero]
    exact hnon

def sourceLayerBudgetSymbol {ε : ℝ≥0} {t C : ℝ} {N : ℕ} {f : Point d → ℂ}
    (hd : 2 ≤ d) (hs : ComplexPhysicalSourceSupported ε t f) (hf : ContDiff ℝ 1 f)
    (hc : ComplexSourcePolynomialControl ε t N C f) (hC : 0 ≤ C)
    (n : ℕ) : BoundedSymbol (Point d) where
  symbol ξ := physicalComplexSourceLayerPiece ε t n f (physicalMomentum ξ)
  measurable := (contDiff_physicalComplexSourceLayerPiece t n hf).continuous.measurable.comp
    (by unfold physicalMomentum; fun_prop)
  bound := ⟨C * ((n : ℝ) + 3) ^ N, by positivity⟩
  norm_le ξ := physicalComplexSourceLayerPiece_norm_le hd hs hc hC n ξ

theorem sourceLayerBudgetSymbol_operator_eq {ε : ℝ≥0} {t C : ℝ} {N : ℕ}
    {f : Point d → ℂ} (hd : 2 ≤ d) (hs : ComplexPhysicalSourceSupported ε t f)
    (hf : ContDiff ℝ 1 f) (hc : ComplexSourcePolynomialControl ε t N C f)
    (hC : 0 ≤ C) (n : ℕ) :
    (sourceLayerBudgetSymbol hd hs hf hc hC n).operator volume =
      (complexSourceBoundedSymbol (contDiff_physicalComplexSourceLayerPiece t n hf)
        (hs.layerPiece n)).operator volume :=
  BoundedSymbol.operator_eq_of_symbol_eq _ volume _ (fun _ => rfl)

theorem sourceLayerBudgetSymbol_norm_operator_le {ε : ℝ≥0} {t C : ℝ} {N : ℕ}
    {f : Point d → ℂ} (hd : 2 ≤ d) (hs : ComplexPhysicalSourceSupported ε t f)
    (hf : ContDiff ℝ 1 f) (hc : ComplexSourcePolynomialControl ε t N C f)
    (hC : 0 ≤ C) (n : ℕ) :
    ‖(sourceLayerBudgetSymbol hd hs hf hc hC n).operator volume‖ ≤
      C * ((n : ℝ) + 3) ^ N :=
  (sourceLayerBudgetSymbol hd hs hf hc hC n).norm_operator_le volume

theorem complexSourceLayer_norm_operator_le {ε : ℝ≥0} {t C : ℝ} {N : ℕ}
    {f : Point d → ℂ} (hd : 2 ≤ d) (hs : ComplexPhysicalSourceSupported ε t f)
    (hf : ContDiff ℝ 1 f) (hc : ComplexSourcePolynomialControl ε t N C f)
    (hC : 0 ≤ C) (n : ℕ) :
    ‖(complexSourceBoundedSymbol (contDiff_physicalComplexSourceLayerPiece t n hf)
      (hs.layerPiece n)).operator volume‖ ≤ C * ((n : ℝ) + 3) ^ N := by
  rw [← sourceLayerBudgetSymbol_operator_eq hd hs hf hc hC n]
  exact sourceLayerBudgetSymbol_norm_operator_le hd hs hf hc hC n

end HighDimensionalNeumannPolya
