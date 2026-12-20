module

public import HighDimensionalNeumannPolya.SpatialCutoffCoefficients
public import HighDimensionalNeumannPolya.IntegrableDensitySandwich
public import HighDimensionalNeumannPolya.BoundedSymbolLinear

/-!
Actual Fourier-conjugated cutoff coefficients P_f, E_f, q_0 and q_1.
Their scalar functions are identified explicitly. All needed
integrability and self-adjointness follow from the spatial cutoff
conditions, rather than from operator assumptions.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace Filter FourierTransform
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}

def spatialCutoffPositionSymbol (hf : SpatialCutoffAdmissible Ω L α f) :
    BoundedSymbol (Point d) where
  symbol := (Ω : Set (Point d)).indicator (fun x => ((f x ^ 2 : ℝ) : ℂ))
  measurable := (Complex.measurable_ofReal.comp
    (hf.smooth.continuous.measurable.pow_const 2)).indicator Ω.isOpen.measurableSet
  bound := 1
  norm_le x := by
    by_cases hx : x ∈ (Ω : Set (Point d))
    · rw [indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg _)]
      change f x ^ 2 ≤ 1
      nlinarith [hf.nonneg x, hf.le_one x]
    · simp only [indicator_of_notMem hx, norm_zero, NNReal.coe_one, zero_le_one]

def spatialCutoffErrorSymbol (hf : SpatialCutoffAdmissible Ω L α f) :
    BoundedSymbol (Point d) where
  symbol x := (spatialCutoffError Ω f x : ℂ)
  measurable := Complex.measurable_ofReal.comp hf.measurable_coefficients.1
  bound := 1
  norm_le x := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    by_cases hx : x ∈ (Ω : Set (Point d))
    · simp only [spatialCutoffError, indicator_of_mem hx]
      have hsq : f x ^ 2 ≤ 1 := by nlinarith [hf.nonneg x, hf.le_one x]
      rw [abs_of_nonpos (sub_nonpos.mpr hsq)]
      change -(f x ^ 2 - 1) ≤ 1
      nlinarith [sq_nonneg (f x)]
    · simp only [spatialCutoffError, indicator_of_notMem hx, abs_zero,
        NNReal.coe_one, zero_le_one]

def spatialCutoffQ0Symbol (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L) :
    BoundedSymbol (Point d) where
  symbol x := (spatialCutoffQ0 Ω f x : ℂ)
  measurable := Complex.measurable_ofReal.comp hf.measurable_coefficients.2.1
  bound := ⟨L ^ 2, sq_nonneg _⟩
  norm_le x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf.coefficient_bounds hL x).2.1]
    change spatialCutoffQ0 Ω f x ≤ L ^ 2
    apply (hf.coefficient_bounds hL x).2.2.1.trans
    by_cases hx : x ∈ spatialCutoffDefect Ω f
    · simp only [indicator_of_mem hx, le_refl]
    · simp only [indicator_of_notMem hx, sq_nonneg]

def spatialCutoffQ1Symbol (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) (i : Fin d) : BoundedSymbol (Point d) where
  symbol x := (spatialCutoffQ1 Ω f x i : ℂ)
  measurable := Complex.measurable_ofReal.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable.comp
      hf.measurable_coefficients.2.2)
  bound := ⟨L, hL⟩
  norm_le x := by
    rw [Complex.norm_real]
    change ‖spatialCutoffQ1 Ω f x i‖ ≤ L
    apply (PiLp.norm_apply_le (spatialCutoffQ1 Ω f x) i).trans
    apply (hf.coefficient_bounds hL x).2.2.2.1.trans
    by_cases hx : x ∈ spatialCutoffDefect Ω f
    · simp only [indicator_of_mem hx, le_refl]
    · simp only [indicator_of_notMem hx, hL]

def spatialCutoffPositionOperator (hf : SpatialCutoffAdmissible Ω L α f) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  fourierConjugateSymbol (spatialCutoffPositionSymbol hf)

def spatialCutoffErrorOperator (hf : SpatialCutoffAdmissible Ω L α f) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  fourierConjugateSymbol (spatialCutoffErrorSymbol hf)

def spatialCutoffQ0Operator (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  fourierConjugateSymbol (spatialCutoffQ0Symbol hf hL)

def spatialCutoffQ1Operator (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) (i : Fin d) : FreeL2 d →L[ℂ] FreeL2 d :=
  fourierConjugateSymbol (spatialCutoffQ1Symbol hf hL i)

theorem spatialCutoffPositionSymbol_integrable (hf : SpatialCutoffAdmissible Ω L α f)
    (hfinite : volume (Ω : Set (Point d)) < ∞) :
    Integrable (spatialCutoffPositionSymbol hf).symbol := by
  apply (integrable_positionIndicator Ω hfinite).norm.mono'
    (spatialCutoffPositionSymbol hf).measurable.aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    by_cases hx : x ∈ (Ω : Set (Point d))
    · have hb : ‖(spatialCutoffPositionSymbol hf).symbol x‖ ≤ 1 :=
        (spatialCutoffPositionSymbol hf).norm_le x
      simpa only [positionIndicator, indicator_of_mem hx, norm_one] using hb
    · simp only [spatialCutoffPositionSymbol, positionIndicator,
        indicator_of_notMem hx, norm_zero, le_refl]

theorem spatialCutoffCoefficientSymbols_integrable
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) :
    Integrable (spatialCutoffErrorSymbol hf).symbol ∧
      Integrable (spatialCutoffQ0Symbol hf hL).symbol ∧
        ∀ i : Fin d, Integrable (spatialCutoffQ1Symbol hf hL i).symbol := by
  obtain ⟨he, hq0, hq1, _⟩ := hf.coefficients_integrable_and_small hfinite hL
  refine ⟨he.ofReal, hq0.ofReal, ?_⟩
  intro i
  have hi : Integrable (fun x => spatialCutoffQ1 Ω f x i) :=
    hq1.norm.mono'
      ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable.comp
        hf.measurable_coefficients.2.2).aestronglyMeasurable
      (Eventually.of_forall fun x => PiLp.norm_apply_le (spatialCutoffQ1 Ω f x) i)
  exact hi.ofReal

theorem spatialCutoffOperators_selfAdjoint (hf : SpatialCutoffAdmissible Ω L α f)
    (hL : 0 ≤ L) :
    IsSelfAdjoint (spatialCutoffPositionOperator hf) ∧
      IsSelfAdjoint (spatialCutoffErrorOperator hf) ∧
        IsSelfAdjoint (spatialCutoffQ0Operator hf hL) ∧
          ∀ i : Fin d, IsSelfAdjoint (spatialCutoffQ1Operator hf hL i) := by
  refine ⟨fourierDensity_selfAdjoint _ ?_, fourierDensity_selfAdjoint _ ?_,
    fourierDensity_selfAdjoint _ ?_, fun i => fourierDensity_selfAdjoint _ ?_⟩
  · intro x
    by_cases hx : x ∈ (Ω : Set (Point d))
    · simp only [spatialCutoffPositionSymbol, indicator_of_mem hx, Complex.conj_ofReal]
    · simp only [spatialCutoffPositionSymbol, indicator_of_notMem hx, map_zero]
  · exact fun _ => Complex.conj_ofReal _
  · exact fun _ => Complex.conj_ofReal _
  · exact fun _ => Complex.conj_ofReal _

theorem spatialCutoffErrorOperator_eq_difference (hf : SpatialCutoffAdmissible Ω L α f) :
    spatialCutoffErrorOperator hf = spatialCutoffPositionOperator hf - positionProjection Ω := by
  have hs : (spatialCutoffErrorSymbol hf).operator volume =
      (spatialCutoffPositionSymbol hf).operator volume - (positionSymbol Ω).operator volume := by
    rw [← boundedSymbolSub_operator]
    apply BoundedSymbol.operator_eq_of_symbol_eq
    intro x
    by_cases hx : x ∈ (Ω : Set (Point d))
    · simp only [spatialCutoffErrorSymbol, spatialCutoffError, spatialCutoffPositionSymbol,
        boundedSymbolSub, positionSymbol, indicator_of_mem hx, Complex.ofReal_sub,
        Complex.ofReal_one]
    · simp only [spatialCutoffErrorSymbol, spatialCutoffError, spatialCutoffPositionSymbol,
        boundedSymbolSub, positionSymbol, indicator_of_notMem hx, Complex.ofReal_zero, sub_zero]
  unfold spatialCutoffErrorOperator spatialCutoffPositionOperator fourierConjugateSymbol
    positionProjection positionMultiplier
  rw [hs, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]

theorem spatialCutoffPosition_rightLocalized_isHilbertSchmidt
    (hf : SpatialCutoffAdmissible Ω L α f)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (u : BoundedSymbol (Point d)) (hu : MemLp u.symbol 2 volume) :
    IsHilbertSchmidt (spatialCutoffPositionOperator hf * u.operator volume) :=
  fourierDensity_rightLocalized_isHilbertSchmidt _ _
    (integrableBoundedSymbol_memLp _ (spatialCutoffPositionSymbol_integrable hf hfinite)) hu

theorem spatialCutoffPosition_actualSandwich
    (hf : SpatialCutoffAdmissible Ω L α f)
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (l u : BoundedSymbol (Point d))
    (hl : MemLp l.symbol 2 volume) (hu : MemLp u.symbol 2 volume) :
    IsTraceClass (l.operator volume * spatialCutoffPositionOperator hf * u.operator volume) ∧
      operatorTrace (l.operator volume * spatialCutoffPositionOperator hf * u.operator volume) =
        (∫ x, (spatialCutoffPositionSymbol hf).symbol x) * ∫ ξ, l.symbol ξ * u.symbol ξ :=
  (integrableDensity_actualSandwich_trace_and_norm _ l u
    (spatialCutoffPositionSymbol_integrable hf hfinite) hl hu).imp_right (fun h => h.1)

end HighDimensionalNeumannPolya
