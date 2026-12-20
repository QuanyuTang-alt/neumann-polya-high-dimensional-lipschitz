module

public import HighDimensionalNeumannPolya.RadialCyclicPaths
public import HighDimensionalNeumannPolya.CoordinateKernelSum
public import HighDimensionalNeumannPolya.AveragedHilbertSchmidtTrace

/-!
Coordinate pairings at two distinct edges of an actual radial word.
The coordinate sum precedes Cauchy--Schwarz, so the coefficient is
independent of the dimension. Each edge is the literal supported
commutator with P or with the damped position operator.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

inductive RadialKernelKind
  | position
  | damped

variable {d : ℕ}

def RadialKernelKind.operator (Ω : Opens (Point d)) (τ : ℝ≥0) (hτ : 0 < τ) :
    RadialKernelKind → FreeL2 d →L[ℂ] FreeL2 d
  | .position => positionProjection Ω
  | .damped => dampedPositionOperator Ω τ hτ

def RadialKernelKind.coordinateConstant (T : ℝ) (z w : CompactRadialProfile) :
    RadialKernelKind → ℝ
  | .position => ((z.bound : ℝ) * w.bound) ^ 2 * frozenOverlapMassBound 0 0 T *
      displacementGaussianHeatConstant (fullWeightExponent 0 / 32) 1
  | .damped => ((z.bound : ℝ) * w.bound) ^ 2 * frozenOverlapMassBound 0 0 T *
      displacementGaussianHeatConstant (fullWeightExponent 0 / 32) 3

theorem RadialKernelKind.coordinateConstant_nonneg (kind : RadialKernelKind)
    (T : ℝ) (z w : CompactRadialProfile) : 0 ≤ kind.coordinateConstant T z w := by
  cases kind <;> exact mul_nonneg
    (mul_nonneg (sq_nonneg _) (frozenOverlapMassBound_nonneg _ _ _))
      (displacementGaussianHeatConstant_pos _ _).le

def radialCoordinateEdge (kind : RadialKernelKind) (Ω : Opens (Point d)) (v t : ℝ)
    (z w : CompactRadialProfile) (τ : ℝ≥0) (hτ : 0 < τ) (i : Fin d) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  (z.symbol v).operator volume *
    multiplierCommutator (shellMomentumSymbol (supportedMomentumShellTime (d := d) 0 t) i)
      (kind.operator Ω τ hτ) * (w.symbol v).operator volume

theorem radialCoordinateEdge_sum_heat_le (kind : RadialKernelKind)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    (z w : CompactRadialProfile) {v t T : ℝ}
    (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    (∑ i : Fin d, hilbertSchmidtSq (radialCoordinateEdge kind Ω v t z w τ hτ i)) ≤
      ENNReal.ofReal (kind.coordinateConstant T z w * relativeHeatMass Ω hfinite) := by
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  have hp' : 2 * (|t + 800 * ((0 : ℝ≥0) : ℝ) ^ 2| + 40 * (0 : ℝ≥0) +
      1600 * ((0 : ℝ≥0) : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by simpa using hp
  have hz' := z.symbol_frozenSupported (z.physical_supported (d := d) hz)
  have hw' := w.symbol_frozenSupported (w.physical_supported (d := d) hw)
  have hzb : (z.symbol (d := d) v).bound = z.bound := rfl
  have hwb : (w.symbol (d := d) v).bound = w.bound := rfl
  cases kind with
  | position =>
    simpa only [radialCoordinateEdge, RadialKernelKind.operator,
      RadialKernelKind.coordinateConstant, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_assoc, hzb, hwb] using
      sum_position_coordinate_edges_heat_le Ω hfinite hpos hd 0 ht htT hp'
        (z.symbol v) (w.symbol v) hz' hw' e he
  | damped =>
    simpa only [radialCoordinateEdge, RadialKernelKind.operator,
      RadialKernelKind.coordinateConstant, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_assoc, hzb, hwb] using
      sum_damped_position_coordinate_edges_heat_le Ω hfinite hpos hd 0 ht htT hp' hτ
        (z.symbol v) (w.symbol v) hz' hw' e he

theorem radialCoordinateEdge_squared_norm_sum_le (kind : RadialKernelKind)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    (z w : CompactRadialProfile) {v t T : ℝ}
    (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    (∀ i : Fin d, IsHilbertSchmidt (radialCoordinateEdge kind Ω v t z w τ hτ i)) ∧
      (∑ i : Fin d, hilbertSchmidtNorm (radialCoordinateEdge kind Ω v t z w τ hτ i) ^ 2) ≤
        kind.coordinateConstant T z w * relativeHeatMass Ω hfinite :=
  finite_hilbertSchmidt_squared_norm_bound _
    (mul_nonneg (kind.coordinateConstant_nonneg T z w)
      (relativeHeatMass_nonneg Ω hfinite hpos hd))
    (radialCoordinateEdge_sum_heat_le kind Ω hfinite hpos hd z w hz hw ht htT hp hτ)

theorem radialCoordinatePairs_trace_le (left right : RadialKernelKind)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    (z w x y : CompactRadialProfile) (us vs : List RadialPathFactor) {v t T : ℝ}
    (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (hx : v + x.radius ≤ t) (hy : v + y.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    let S := fun i => radialCoordinateEdge left Ω v t z w τ hτ i
    let Q := fun i => radialCoordinateEdge right Ω v t x y τ hτ i
    let Y := radialPathOperator Ω v τ hτ us
    let Z := radialPathOperator Ω v τ hτ vs
    (∀ i : Fin d, IsTraceClass (S i * Y * Q i * Z)) ∧
      ‖∑ i : Fin d, operatorTrace (S i * Y * Q i * Z)‖ ≤
        radialPathBudget τ us * radialPathBudget τ vs *
          Real.sqrt (left.coordinateConstant T z w) *
            Real.sqrt (right.coordinateConstant T x y) * relativeHeatMass Ω hfinite := by
  have hS := radialCoordinateEdge_squared_norm_sum_le left Ω hfinite hpos hd z w
    hz hw ht htT hp hτ
  have hQ := radialCoordinateEdge_squared_norm_sum_le right Ω hfinite hpos hd x y
    hx hy ht htT hp hτ
  refine ⟨fun i => (twoPositionFactors_traceNorm_le (hS.1 i) (hQ.1 i) _ _).1, ?_⟩
  have h := coordinate_twoPositionFactors_trace_le _ _ hS.1 hQ.1
    (radialPathOperator Ω v τ hτ us) (radialPathOperator Ω v τ hτ vs)
    (left.coordinateConstant_nonneg T z w) (right.coordinateConstant_nonneg T x y)
    (relativeHeatMass_nonneg Ω hfinite hpos hd) hS.2 hQ.2
  apply h.trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul (radialPathOperator_norm_le Ω v hτ us)
      (radialPathOperator_norm_le Ω v hτ vs) (norm_nonneg _) (radialPathBudget_nonneg τ us))
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
          (relativeHeatMass_nonneg Ω hfinite hpos hd)

theorem uniform_radialCoordinatePairs {T : ℝ} :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ v : ℝ,
          ∀ left right : RadialKernelKind, ∀ z w x y : CompactRadialProfile,
            v + z.radius ≤ t → v + w.radius ≤ t →
              v + x.radius ≤ t → v + y.radius ≤ t →
                ∀ us vs : List RadialPathFactor, ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                  ‖∑ i : Fin d, operatorTrace
                    (radialCoordinateEdge left Ω v t z w τ hτ i *
                      radialPathOperator Ω v τ hτ us *
                        radialCoordinateEdge right Ω v t x y τ hτ i *
                          radialPathOperator Ω v τ hτ vs)‖ ≤
                    radialPathBudget τ us * radialPathBudget τ vs *
                      Real.sqrt (left.coordinateConstant T z w) *
                        Real.sqrt (right.coordinateConstant T x y) *
                          relativeHeatMass Ω hfinite := by
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * T)
  refine ⟨max D 4, ?_⟩
  intro d hd Ω hfinite hpos t ht htT v left right z w x y hz hw hx hy us vs τ hτ
  have hd4 : 4 ≤ d := (le_max_right D 4).trans hd
  have hDd : (D : ℝ) ≤ d := by exact_mod_cast (le_max_left D 4).trans hd
  have hp : 2 * |t| ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht]
    linarith only [hD, hDd, htT]
  exact (radialCoordinatePairs_trace_le left right Ω hfinite hpos hd4 z w x y us vs
    hz hw hx hy ht htT hp hτ).2

end HighDimensionalNeumannPolya
