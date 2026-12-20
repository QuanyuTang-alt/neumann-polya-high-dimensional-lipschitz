module

public import HighDimensionalNeumannPolya.GridHSQuadrature

/-! Transfer of all strict scalar tests involving commutators and
weighted endpoint masses to sufficiently fine quadratures. -/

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

theorem Fine.below (h : Fine R) (C : GridSource d)
    (f : Point d → Point d → ℝ) (hf : Continuous (Function.uncurry f))
    {B : ℝ} (hb : bandIntegral ε t f < B) :
    ∀ᶠ n in atTop, (R n).double C f ≤ B :=
  (h.double C hf).eventually (ge_mem_nhds hb)

/-- Transfer a coordinate moment before instantiating the large order.
This keeps the powers symbolic during the comparison. -/
private theorem Fine.moment_below (h : Fine R) (C : GridSource d)
    {v : Point d → ℂ} (hv : Integrable v) (k : Fin d) (m : ℕ) {B : ℝ}
    (hb : bandIntegral ε t (fun x y => coordinateCost k m x y * powerKernel v x y) < B) :
    ∀ᶠ n in atTop, let D := (R n).grid C
      gridCoordinateMoment D.b (gridAxis D.y k) (D.mat v) m ≤ B := by
  have bound := h.below C (fun x y => coordinateCost k m x y * powerKernel v x y)
    ((continuous_coordinateCost k m).mul (powerKernel_continuous hv)) hb
  filter_upwards [bound] with n hn
  exact ((R n).coordinate_moment C v k m).trans_le hn

theorem GridPrecision.MomentBelow.transfer {v : Point d → ℂ}
    (hb : P.MomentBelow C U ε t v) (h : Fine R) (hv : Integrable v) :
    ∀ᶠ n in atTop, P.TailTest C (unitWeyl d) U ((R n).grid (C.rotate U)) v := by
  apply eventually_all.mpr
  intro k
  exact h.moment_below (C.rotate U) hv k gridHighOrder (hb k)

namespace GridPrecision.IntegralTests

variable (b : P.IntegralTests C U ε a t) (h : Fine R)
include b h

theorem masses :
    ∀ᶠ n in atTop, ∀ i, ((R n).grid (C.rotate U)).RowMass ε a t i (P.size (unitWeyl d) i) := by
  apply eventually_all.mpr
  intro i
  have hf := slotRoot_continuous ε a t i
  have hx := frozenXSymbol_continuous (d:=d) ε ((d:ℝ)/2) t
  have hu := trialRoot_continuous (d:=d) ε a t
  have hp := P.size_nonneg (unitWeyl d) i
  filter_upwards [(h.single (C.rotate U) (hf.pow 2)).eventually (ge_mem_nhds (b.root i)),
    (h.single (C.rotate U) ((hf.mul hx).pow 2)).eventually (ge_mem_nhds (b.shell i)),
    (h.single (C.rotate U) ((hf.mul (hu.pow 2)).pow 2)).eventually
      (ge_mem_nhds (b.cubic i))] with n h₁ h₂ h₃
  constructor
  · exact le_of_sq_le_sq (by rw [Quadrature.mass_root]; exact h₁) hp
  · exact le_of_sq_le_sq (by rw [Quadrature.mass_shell]; exact h₂) hp
  · exact le_of_sq_le_sq (by rw [Quadrature.mass_cubic]; exact h₃) hp

theorem last_bound : ∀ᶠ n in atTop, ∀ i,
    (((R n).grid (C.rotate U)).lastHS (C.rotate U) ε a t i)^2 ≤
      (slotDecay P.b i)^2 * (P.K*unitWeyl d*C.S) := by
  apply eventually_all.mpr
  intro i
  simp_rw [Quadrature.last_eq]
  exact h.below _ _ (commRow_continuous (C.rotate U).int_p
    (slotRoot_continuous _ _ _ _)) (b.last i)

local instance : Fintype PrimaryRotationKind :=
  ⟨{.cosine,.sine,.negativeSine},fun x => by cases x <;> simp⟩

theorem first_bound : ∀ᶠ n in atTop, ∀ i p,
    (((R n).grid (C.rotate U)).firstHS (C.rotate U) ε a t i p)^2 ≤
      (slotDecay P.b i)^2 * (P.K*unitWeyl d*C.line P.a p.1.1 U) := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro p
  simp_rw [Quadrature.first_eq]
  exact h.below _ (fun x y => lineWeight ε a t i p x y * powerKernel (C.rotate U).p x y)
    ((continuous_lineWeight ε a t i p).mul
    (powerKernel_continuous (C.rotate U).int_p)) (b.line i p)

end GridPrecision.IntegralTests
end HighDimensionalNeumannPolya
