module

public import HighDimensionalNeumannPolya.FreePairAverage

/-! The global diagonal compression, given entrywise also on the null
set of singular parameters. -/

@[expose] public noncomputable section
open Module MeasureTheory
open scoped InnerProductSpace NNReal
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)

variable {d : ℕ} {ι ι' K J : Type}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J]

def primarySymbol (ε : ℝ≥0) (t eig p : ℝ) (y r : Point d) : ℂ :=
  (eig * physicalFrozenD ε t r y ^ 2 + p : ℝ)

theorem primarySymbol_continuous (ε : ℝ≥0) (t eig p : ℝ) (y : Point d) :
    Continuous (primarySymbol ε t eig p y) := by
  unfold primarySymbol physicalFrozenD
  fun_prop

namespace FreePacket
variable (D : FreePacket d ι K) (E : FreePacket d ι' J) (ε : ℝ≥0) (t eig : ℝ)

def freeAt (S : Finset ι) (r : Point d) : K →L[ℂ] K :=
  ∑ i ∈ S, (primarySymbol ε t eig (D.p i) (D.y i) r)⁻¹ •
    InnerProductSpace.rankOne ℂ (D.F i) (D.F i)

def freeLink (U : J →L[ℂ] K) (S : Finset ι) (T : Finset ι') (r : Point d) :=
  (D.freeAt ε t eig S r).comp (U.comp (E.freeAt ε t eig T r))

theorem freeAt_measurable [FiniteDimensional ℂ K] (S : Finset ι) :
    Measurable (D.freeAt ε t eig S) := by
  unfold freeAt
  refine Finset.measurable_fun_sum S fun i _ => ?_
  exact ((primarySymbol_continuous _ _ _ _ _).measurable.inv).smul measurable_const

theorem freeLink_measurable [FiniteDimensional ℂ K] [FiniteDimensional ℂ J]
    (U : J →L[ℂ] K) (S : Finset ι) (T : Finset ι') :
    Measurable (D.freeLink E ε t eig U S T) :=
  measurable_link (D.freeAt_measurable ε t eig S) (E.freeAt_measurable ε t eig T) U

theorem freeLink_slice {n : ℕ} (s : ParameterSlice d n) (U : J →L[ℂ] K)
    (S : Finset ι) (T : Finset ι') (x : ParameterSpace n) :
    D.freeLink E s.ε s.t s.eig U S T (s.shift x) = D.link E s U S T x := rfl

end FreePacket
end HighDimensionalNeumannPolya
