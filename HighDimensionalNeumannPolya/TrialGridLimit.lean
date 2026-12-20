module

public import HighDimensionalNeumannPolya.TrialGridSandwich

/-! The sampled trial numerator converges in norm to the actual
spatial cutoff numerator, including the quadratic term. -/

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

theorem threeWeight_expand {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P U V K L : H →L[ℂ] H) (h : U*U = K) :
    threeWeightNumerator P U V K L =
      V * P * U + U * P * V - (U * P * U) * (U * P * U) + L := by
  simp only [threeWeightNumerator,← h,mul_assoc]

theorem GridBand.trial_expand {ι H : Type} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (D : GridBand d ι H) (C : GridSource d)
    (ε : ℝ≥0) (a t : ℝ) :
    let u := gridRoot ε a t D.y
    let v := gridX ε t D.y * u
    let P := D.mat C.p
    let g := gridSandwich D.b u u
    D.trial C ε a t =
      gridSandwich D.b v u P + gridSandwich D.b u v P - g P * g P +
        (g (gridDisplacement D.b D.y P) +
          (2:ℂ) • g (Complex.I • gridGradient D.b D.y (fun i => D.mat (C.r i)) - D.mat C.q)) := by
  dsimp only [GridBand.trial,GridBand.num,gridNumerator,gridRemainder]
  rw [Pi.mul_def (gridRoot ε a t D.y) (gridRoot ε a t D.y),threeWeight_expand _ _ _ _ _ (basisDiag_mul _ _ _),gridSandwich_add,gridSandwich_smul]
  rfl

set_option maxHeartbeats 900000 in
theorem Fine.trial (h : Fine R) (C : GridSource d) (ha : 0 < a) (ht : 0 < t) :
    GridLimit R (fun n => ((R n).grid C).trial C ε a t)
      (originalCutoffNumerator C.cut C.nonneg ε ha ht) := by
  have hp := h.cut C ha ht (h.u C ha ht) (h.u C ha ht)
    (spatialCutoffPositionSymbol C.cut) C.int_p C.p_real
  have hl := h.cut C ha ht (h.v C ha ht) (h.u C ha ht)
    (spatialCutoffPositionSymbol C.cut) C.int_p C.p_real
  have hr := h.cut C ha ht (h.u C ha ht) (h.v C ha ht)
    (spatialCutoffPositionSymbol C.cut) C.int_p C.p_real
  have he := ((hl.add hr).sub (hp.mul hp)).add
    ((h.displacement C ha ht).add ((h.gradient C ha ht).smul 2))
  simp only [GridBand.trial_expand,originalCutoffNumerator,
    threeWeight_expand _ _ _ _ _ (originalSignedProductSymbol_root_square ε ha ht)]
  exact he

end HighDimensionalNeumannPolya
