module

public import HighDimensionalNeumannPolya.GridLimitDiagonal
public import HighDimensionalNeumannPolya.GridMassQuadrature

/-! Identification of the grid and continuum endpoint symbols. -/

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

theorem originalSigned_continuous (ε : ℝ≥0) (ha : 0 < a) (ht : 0 < t) (j k : ℕ) :
    Continuous (originalSignedProductSymbol (d:=d) ε ha ht j k).symbol := by
  simp_rw [show (originalSignedProductSymbol (d:=d) ε ha ht j k).symbol = _ from
    funext (originalSignedProductSymbol_symbol (d:=d) ε ha ht j k)]
  exact Complex.continuous_ofReal.comp
    (((frozenXSymbol_continuous _ _ _).pow _).mul ((trialRoot_continuous _ _ _).pow _))

namespace Fine
variable (h : Fine R) (C : GridSource d)
include h

theorem u (ha : 0 < a) (ht : 0 < t) :
    GridSymbol R (fun n => gridRoot ε a t ((R n).grid C).y)
      (originalSignedProductSymbol ε ha ht 0 0) := by
  refine ⟨h,(originalSigned_continuous _ _ _ _ _).continuousOn,fun n i => ?_⟩
  rw [originalSignedProductSymbol_symbol,pow_zero,one_mul,pow_one,Quadrature.root_eval]

theorem v (ha : 0 < a) (ht : 0 < t) :
    GridSymbol R (fun n => gridX ε t ((R n).grid C).y * gridRoot ε a t ((R n).grid C).y)
      (originalSignedProductSymbol ε ha ht 1 0) := by
  refine ⟨h,(originalSigned_continuous _ _ _ _ _).continuousOn,fun n i => ?_⟩
  rw [originalSignedProductSymbol_symbol,pow_one,pow_one,Pi.mul_apply,
    Quadrature.root_eval,Quadrature.x_eval]

theorem z (ha : 0 < a) (ht : 0 < t) :
    GridSymbol R (fun n => gridRoot ε a t ((R n).grid C).y * gridRoot ε a t ((R n).grid C).y)
      (originalSignedProductSymbol ε ha ht 0 1) := by
  refine ⟨h,(originalSigned_continuous _ _ _ _ _).continuousOn,fun n i => ?_⟩
  rw [originalSignedProductSymbol_symbol,pow_zero,one_mul,Pi.mul_apply,Quadrature.root_eval,sq]

theorem axis (k : Fin d) :
    GridSymbol R (fun n => gridAxis ((R n).grid C).y k)
      (shellMomentumSymbol (supportedMomentumShellTime (d:=d) ε t) k) := by
  have he (x : Point d) (hx : x ∈ trialBand ε t) :
      (shellMomentumSymbol (supportedMomentumShellTime (d:=d) ε t) k).symbol x =
      momentumSymbol k x :=
    shellMomentumSymbol_of_pos _ _ x (frozenSupport_largerShell_pos ε t x hx)
  refine ⟨h,?_,fun n i => he _ ((R n).mem i)⟩
  exact (show Continuous (momentumSymbol k) by unfold momentumSymbol; fun_prop).continuousOn.congr he

end Fine
end HighDimensionalNeumannPolya
