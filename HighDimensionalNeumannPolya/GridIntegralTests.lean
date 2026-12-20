module

public import HighDimensionalNeumannPolya.GridAccuracy
public import HighDimensionalNeumannPolya.BandRootLoss
public import HighDimensionalNeumannPolya.BandDisplacementCosts

/-! Strict integral tests for a fixed time and frame. They involve
no mesh parameter and imply the finite estimates on all fine grids. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
namespace GridPrecision
variable {P : GridPrecision} {C : GridSource d} {w g z : ℝ} {U : OrthogonalFrame d}

def MomentBelow (P : GridPrecision) (C : GridSource d) (U : OrthogonalFrame d)
    (ε : ℝ≥0) (t : ℝ) (v : Point d → ℂ) :=
  ∀ k : Fin d, bandIntegral ε t
    (fun ξ η => coordinateCost k gridHighOrder ξ η * powerKernel v ξ η) <
    P.K*unitWeyl d*C.far P.a gridHighOrder U

structure IntegralTests (P : GridPrecision) (C : GridSource d) (U : OrthogonalFrame d)
    (ε : ℝ≥0) (a t : ℝ) : Prop where
  large : 100 ≤ (d:ℝ)
  transition : transitionFourierCost ≤ d
  rotation : rotationTraceConstant ≤ d
  source : sourceConstant C.L ≤ d
  radius : ∀ ξ ∈ trialBand (d:=d) ε t, ‖physicalMomentum ξ‖ ≤ d
  volume : MeasureTheory.volume.real (trialBand (d:=d) ε t) ≤ d*unitWeyl d
  loss : (C.rotate U).bandLoss ε a t < (d:ℝ)^200 * (C.S*unitWeyl d)
  moments :
    P.MomentBelow C U ε t (C.rotate U).p ∧
    P.MomentBelow C U ε t (C.rotate U).q ∧
    ∀ j, P.MomentBelow C U ε t ((C.rotate U).r j)
  root : ∀ i : SignedSlot d, (∫ ξ in trialBand ε t, slotRoot ε a t i ξ ^ 2) <
    (P.size (unitWeyl d) i)^2
  shell : ∀ i : SignedSlot d,
    (∫ ξ in trialBand ε t, (slotRoot ε a t i ξ*frozenXSymbol ε ((d:ℝ)/2) t ξ)^2) <
      (P.size (unitWeyl d) i)^2
  cubic : ∀ i : SignedSlot d,
    (∫ ξ in trialBand ε t, (slotRoot ε a t i ξ * frozenRootSymbol ε a t ξ^2)^2) <
      (P.size (unitWeyl d) i)^2
  line : ∀ i : SignedSlot d, ∀ p, bandIntegral ε t
    (fun ξ η => lineWeight ε a t i p ξ η * powerKernel (C.rotate U).p ξ η) <
      (slotDecay P.b i)^2*(P.K*unitWeyl d*C.line P.a p.1.1 U)
  last : ∀ i : SignedSlot d, bandIntegral ε t (commRow (C.rotate U).p (slotRoot ε a t i)) <
    (slotDecay P.b i)^2*(P.K*unitWeyl d*C.S)

theorem size_sq (P : GridPrecision) (hd : 0 < d) (i : SignedSlot d) :
    (P.size (unitWeyl d) i)^2 = P.K*(slotDecay P.b i)^2*unitWeyl d := by
  rw [size,mul_pow,Real.sq_sqrt (mul_nonneg P.positive.le (unitWeyl_pos hd).le)]
  ring

theorem decay_sq (i : SignedSlot d) :
    slotDecay (1/64) i = slotDecay (1/128) i ^ 2 := by
  rw [slotDecay,slotDecay,sq,← Real.exp_add]
  congr 1
  ring

end GridPrecision
end HighDimensionalNeumannPolya
