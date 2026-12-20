module

public import HighDimensionalNeumannPolya.TrialGridSymbols
public import HighDimensionalNeumannPolya.OriginalCutoffQuadraticEndpoints

/-! Endpoint localization removes the two band projections. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {ε : ℝ≥0} {a t : ℝ}
  {R : ℕ → Quadrature (trialBand (d:=d) ε t)} {C : GridSource d}
  {P : GridPrecision} {U : OrthogonalFrame d}

theorem Fine.cut (h : Fine R) (C : GridSource d) (ha : 0 < a) (ht : 0 < t)
    {u v : GridValues R} {j k l m : ℕ}
    (hu : GridSymbol R u (originalSignedProductSymbol ε ha ht j k))
    (hv : GridSymbol R v (originalSignedProductSymbol ε ha ht l m))
    (p : BoundedSymbol (Point d)) (hi : Integrable p.symbol)
    (hr : ∀ x, (starRingEnd ℂ) (p.symbol x) = p.symbol x) :
    GridLimit R
      (fun n => gridSandwich (R n).basis (u n) (v n) (((R n).grid C).mat p.symbol))
      ((originalSignedProductSymbol ε ha ht j k).operator volume *
        fourierConjugateSymbol p * (originalSignedProductSymbol ε ha ht l m).operator volume) := by
  refine ((h.grid (trialBand_compact ε t) C p hi hr).sandwich hu hv).congr
    (fun n => rfl) (window_sandwich _ _ ?_ ?_)
  · exact fun x hx => originalSignedProductSymbol_frozenSupported ε ha ht _ _ x (lt_of_not_ge hx)
  exact fun x hx => originalSignedProductSymbol_frozenSupported ε ha ht _ _ x (lt_of_not_ge hx)

theorem Fine.displacement (h : Fine R) (C : GridSource d) (ha : 0 < a) (ht : 0 < t) :
    GridLimit R
      (fun n =>
        let D := (R n).grid C
        let u := gridRoot ε a t D.y
        gridSandwich D.b u u (gridDisplacement D.b D.y (D.mat C.p)))
      (originalCutoffDisplacement C.cut ε ha ht) := by
  simp only [gridSandwich_displacement,originalCutoffDisplacement,momentumDoubleCommutator_sandwich]
  have hp := h.cut C ha ht (h.u C ha ht) (h.u C ha ht)
    (spatialCutoffPositionSymbol C.cut) C.int_p C.p_real
  exact GridLimit.sum (fun i => (hp.bracket (h.axis C i)).bracket (h.axis C i))

theorem Fine.gradient (h : Fine R) (C : GridSource d) (ha : 0 < a) (ht : 0 < t) :
    GridLimit R
      (fun n =>
        let D := (R n).grid C
        let u := gridRoot ε a t D.y
        gridSandwich D.b u u
          (Complex.I • gridGradient D.b D.y (fun i => D.mat (C.r i)) - D.mat C.q))
      (originalCutoffGradientSandwich C.cut C.nonneg ε ha ht) := by
  have hq := h.cut C ha ht (h.u C ha ht) (h.u C ha ht)
    (spatialCutoffQ0Symbol C.cut C.nonneg) C.int_q C.q_real
  have hr (i : Fin d) := h.cut C ha ht (h.u C ha ht) (h.u C ha ht)
    (spatialCutoffQ1Symbol C.cut C.nonneg i) (C.int_r i) (C.r_real i)
  have he := GridLimit.sum (fun i => (hr i).bracket (h.axis C i))
  simp only [gridSandwich_sub,gridSandwich_smul,gridSandwich_gradient,
    originalCutoffGradientSandwich_expansion]
  rw [neg_add_eq_sub]
  exact (he.smul Complex.I).sub hq

end HighDimensionalNeumannPolya
