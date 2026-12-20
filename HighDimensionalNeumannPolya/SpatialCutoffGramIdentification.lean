module

public import HighDimensionalNeumannPolya.SpatialCutoffFrozenTrial
public import HighDimensionalNeumannPolya.FrequencyCompression

/-!
Identification of the manuscript's actual Fourier-conjugated spatial
coefficients with the Gram operators of multiplication after restriction.
These equalities retain both factors in the derivative cross term.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 1200000

open MeasureTheory Set TopologicalSpace FourierTransform
open scoped InnerProductSpace NNReal ENNReal BigOperators

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def spatialCrossDensitySymbol (Ω : Opens (Point d))
    (m n : BoundedSymbol (Point d)) : BoundedSymbol (Point d) where
  symbol := (Ω : Set (Point d)).indicator
    (fun x => (starRingEnd ℂ) (m.symbol x) * n.symbol x)
  measurable := (m.conjugate.measurable.mul n.measurable).indicator Ω.isOpen.measurableSet
  bound := m.bound * n.bound
  norm_le x := by
    by_cases hx : x ∈ (Ω : Set (Point d))
    · rw [indicator_of_mem hx, norm_mul, Complex.norm_conj, NNReal.coe_mul]
      exact mul_le_mul (m.norm_le x) (n.norm_le x) (norm_nonneg _) m.bound.coe_nonneg
    · rw [indicator_of_notMem hx, norm_zero]
      exact (m.bound * n.bound).coe_nonneg

theorem inner_spatialCrossDensity (Ω : Opens (Point d))
    (m n : BoundedSymbol (Point d)) (u v : FreeL2 d) :
    ⟪u, (spatialCrossDensitySymbol Ω m n).operator volume v⟫_ℂ =
      ⟪m.operator (volume.restrict (Ω : Set (Point d))) (restriction Ω u),
        n.operator (volume.restrict (Ω : Set (Point d))) (restriction Ω v)⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  calc
    _ = ∫ x, (Ω : Set (Point d)).indicator
        (fun x => inner ℂ (m.symbol x * u x) (n.symbol x * v x)) x := by
      apply integral_congr_ae
      filter_upwards [(spatialCrossDensitySymbol Ω m n).operator_coeFn volume v] with x hx
      rw [hx]
      by_cases h : x ∈ (Ω : Set (Point d))
      · simp only [spatialCrossDensitySymbol, indicator_of_mem h, RCLike.inner_apply, map_mul]
        ring
      · simp only [spatialCrossDensitySymbol, indicator_of_notMem h, zero_mul, inner_zero_right]
    _ = ∫ x in (Ω : Set (Point d)),
        inner ℂ (m.symbol x * u x) (n.symbol x * v x) :=
      integral_indicator Ω.isOpen.measurableSet
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [m.operator_coeFn (volume.restrict (Ω : Set (Point d))) (restriction Ω u),
        n.operator_coeFn (volume.restrict (Ω : Set (Point d))) (restriction Ω v),
        restriction_coeFn Ω u, restriction_coeFn Ω v] with x hm hn hu hv
      rw [hm, hn, hu, hv]

theorem inner_fourier_spatialCrossDensity (Ω : Opens (Point d))
    (m n : BoundedSymbol (Point d)) (u v : FreeL2 d) :
    ⟪u, fourierConjugateSymbol (spatialCrossDensitySymbol Ω m n) v⟫_ℂ =
      ⟪m.operator (volume.restrict (Ω : Set (Point d))) (fourierRestriction Ω u),
        n.operator (volume.restrict (Ω : Set (Point d))) (fourierRestriction Ω v)⟫_ℂ := by
  rw [fourierConjugateSymbol_apply]
  calc
    _ = ⟪𝓕 (𝓕⁻ u : FreeL2 d),
        𝓕 ((spatialCrossDensitySymbol Ω m n).operator volume (𝓕⁻ v))⟫_ℂ := by
      rw [fourier_fourierInv_eq]
    _ = ⟪𝓕⁻ u, (spatialCrossDensitySymbol Ω m n).operator volume (𝓕⁻ v)⟫_ℂ :=
      Lp.inner_fourier_eq _ _
    _ = _ := inner_spatialCrossDensity Ω m n _ _

theorem frequencyCompression_fourier_spatialCrossDensity (Ω : Opens (Point d))
    (R : ℝ≥0) (m n : BoundedSymbol (Point d)) :
    frequencyCompression R (fourierConjugateSymbol (spatialCrossDensitySymbol Ω m n)) =
      ((m.operator (volume.restrict (Ω : Set (Point d)))).comp
        (coefficientRestriction Ω R)).adjoint.comp
          ((n.operator (volume.restrict (Ω : Set (Point d)))).comp (coefficientRestriction Ω R)) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  change ⟪u, frequencyProjection R
    (fourierConjugateSymbol (spatialCrossDensitySymbol Ω m n) v.val)⟫_ℂ =
      ⟪u, ((m.operator (volume.restrict (Ω : Set (Point d)))).comp
        (coefficientRestriction Ω R)).adjoint
          (((n.operator (volume.restrict (Ω : Set (Point d)))).comp
            (coefficientRestriction Ω R)) v)⟫_ℂ
  rw [inner_frequencyProjection, ContinuousLinearMap.adjoint_inner_right]
  exact inner_fourier_spatialCrossDensity Ω m n u.val v.val

variable {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}

theorem spatialCrossDensitySymbol_value_value (hf : SpatialCutoffAdmissible Ω L α f) :
    (spatialCrossDensitySymbol Ω (spatialCutoffValueSymbol hf)
      (spatialCutoffValueSymbol hf)).symbol = (spatialCutoffPositionSymbol hf).symbol := by
  funext x
  by_cases hx : x ∈ (Ω : Set (Point d))
  · simp only [spatialCrossDensitySymbol, spatialCutoffValueSymbol,
      spatialCutoffPositionSymbol, indicator_of_mem hx, Complex.conj_ofReal]
    push_cast
    ring
  · simp only [spatialCrossDensitySymbol, spatialCutoffPositionSymbol, indicator_of_notMem hx]

theorem spatialCrossDensitySymbol_value_derivative
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L) (i : Fin d) :
    (spatialCrossDensitySymbol Ω (spatialCutoffValueSymbol hf)
      (spatialCutoffDerivativeSymbol hf hL i)).symbol =
        (spatialCutoffQ1Symbol hf hL i).symbol := by
  funext x
  by_cases hx : x ∈ (Ω : Set (Point d))
  · simp only [spatialCrossDensitySymbol, spatialCutoffValueSymbol,
      spatialCutoffDerivativeSymbol, spatialCutoffQ1Symbol, spatialCutoffQ1,
      indicator_of_mem hx, Complex.conj_ofReal, PiLp.smul_apply, smul_eq_mul,
      Complex.ofReal_mul]
  · simp only [spatialCrossDensitySymbol, spatialCutoffQ1Symbol, spatialCutoffQ1,
      indicator_of_notMem hx, PiLp.zero_apply, Complex.ofReal_zero]

theorem frequencyCompression_spatialCutoffPositionOperator
    (hf : SpatialCutoffAdmissible Ω L α f) (R : ℝ≥0) :
    frequencyCompression R (spatialCutoffPositionOperator hf) =
      FrozenTrial.gram (((spatialCutoffValueSymbol hf).operator
        (volume.restrict (Ω : Set (Point d)))).comp (coefficientRestriction Ω R)) := by
  have he := BoundedSymbol.operator_eq_of_symbol_eq
    (spatialCrossDensitySymbol Ω (spatialCutoffValueSymbol hf) (spatialCutoffValueSymbol hf))
    volume (spatialCutoffPositionSymbol hf)
      (congrFun (spatialCrossDensitySymbol_value_value hf))
  unfold spatialCutoffPositionOperator fourierConjugateSymbol
  rw [← he]
  exact frequencyCompression_fourier_spatialCrossDensity Ω R _ _

theorem frequencyCompression_spatialCutoffQ1Operator
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L) (R : ℝ≥0) (i : Fin d) :
    frequencyCompression R (spatialCutoffQ1Operator hf hL i) =
      (((spatialCutoffValueSymbol hf).operator (volume.restrict (Ω : Set (Point d)))).comp
        (coefficientRestriction Ω R)).adjoint.comp
          (((spatialCutoffDerivativeSymbol hf hL i).operator
            (volume.restrict (Ω : Set (Point d)))).comp (coefficientRestriction Ω R)) := by
  have he := BoundedSymbol.operator_eq_of_symbol_eq
    (spatialCrossDensitySymbol Ω (spatialCutoffValueSymbol hf)
      (spatialCutoffDerivativeSymbol hf hL i)) volume (spatialCutoffQ1Symbol hf hL i)
        (congrFun (spatialCrossDensitySymbol_value_derivative hf hL i))
  unfold spatialCutoffQ1Operator fourierConjugateSymbol
  rw [← he]
  exact frequencyCompression_fourier_spatialCrossDensity Ω R _ _

theorem spatialCutoffQ0Symbol_eq_sum (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) (x : Point d) :
    (spatialCutoffQ0Symbol hf hL).symbol x =
      ∑ i : Fin d, (spatialCrossDensitySymbol Ω
        (spatialCutoffDerivativeSymbol hf hL i) (spatialCutoffDerivativeSymbol hf hL i)).symbol x := by
  by_cases hx : x ∈ (Ω : Set (Point d))
  · have hs : ‖_root_.gradient f x‖ ^ 2 =
        ∑ i : Fin d, (_root_.gradient f x i) ^ 2 := by
      simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    simp only [spatialCutoffQ0Symbol, spatialCutoffQ0, spatialCrossDensitySymbol,
      spatialCutoffDerivativeSymbol, indicator_of_mem hx, Complex.conj_ofReal]
    rw [hs, Complex.ofReal_sum]
    simp only [pow_two, Complex.ofReal_mul]
  · simp only [spatialCutoffQ0Symbol, spatialCutoffQ0, spatialCrossDensitySymbol,
      indicator_of_notMem hx, Complex.ofReal_zero, Finset.sum_const_zero]

theorem spatialCutoffQ0Operator_eq_sum (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) :
    spatialCutoffQ0Operator hf hL =
      ∑ i : Fin d, fourierConjugateSymbol (spatialCrossDensitySymbol Ω
        (spatialCutoffDerivativeSymbol hf hL i) (spatialCutoffDerivativeSymbol hf hL i)) := by
  have he : (spatialCutoffQ0Symbol hf hL).operator volume =
      ∑ i : Fin d, (spatialCrossDensitySymbol Ω
        (spatialCutoffDerivativeSymbol hf hL i)
        (spatialCutoffDerivativeSymbol hf hL i)).operator volume := by
    apply ContinuousLinearMap.ext
    intro u
    let A := fun i : Fin d => (spatialCrossDensitySymbol Ω
      (spatialCutoffDerivativeSymbol hf hL i) (spatialCutoffDerivativeSymbol hf hL i)).operator volume u
    have ha := ae_all_iff.mpr (fun i : Fin d =>
      (spatialCrossDensitySymbol Ω (spatialCutoffDerivativeSymbol hf hL i)
        (spatialCutoffDerivativeSymbol hf hL i)).operator_coeFn volume u)
    apply Lp.ext
    filter_upwards [(spatialCutoffQ0Symbol hf hL).operator_coeFn volume u,
      Lp.coeFn_fun_finsetSum Finset.univ A, ha] with x hq hs ha
    rw [sum_apply]
    change (spatialCutoffQ0Symbol hf hL).operator volume u x = (∑ i, A i) x
    rw [hq, hs]
    simp only [A, ha]
    rw [← Finset.sum_mul, spatialCutoffQ0Symbol_eq_sum]
  unfold spatialCutoffQ0Operator fourierConjugateSymbol
  rw [he]
  apply ContinuousLinearMap.ext
  intro u
  simp only [ContinuousLinearMap.comp_apply, sum_apply, map_sum]

theorem frequencyCompression_spatialCutoffQ0Operator
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L) (R : ℝ≥0) :
    frequencyCompression R (spatialCutoffQ0Operator hf hL) =
      ∑ i : Fin d, FrozenTrial.gram
        (((spatialCutoffDerivativeSymbol hf hL i).operator
          (volume.restrict (Ω : Set (Point d)))).comp (coefficientRestriction Ω R)) := by
  rw [spatialCutoffQ0Operator_eq_sum]
  have hs (A : Fin d → FreeL2 d →L[ℂ] FreeL2 d) :
      frequencyCompression R (∑ i, A i) = ∑ i, frequencyCompression R (A i) := by
    apply ContinuousLinearMap.ext
    intro u
    simp only [frequencyCompression, ContinuousLinearMap.comp_apply, sum_apply, map_sum]
  rw [hs]
  exact Finset.sum_congr rfl (fun i _ => frequencyCompression_fourier_spatialCrossDensity Ω R _ _)

end HighDimensionalNeumannPolya
