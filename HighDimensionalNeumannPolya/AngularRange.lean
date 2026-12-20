module

public import HighDimensionalNeumannPolya.AngularLineError
public import HighDimensionalNeumannPolya.RegularAngularRow
public import HighDimensionalNeumannPolya.ConstantCutoffNumerator

/-! Fixed parameters for the row estimates, and the two conditional
density windows required by those estimates. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {ε : ℝ≥0} {t l : ℝ} {A : Set (Point d)}
  {R : ℕ → Quadrature A}
variable {a δ T : ℝ}
open scoped ContDiff
open AngularCountRow

structure AngularRange (ε : ℝ≥0) (a δ T : ℝ) : Prop where
  positive : 0 < (ε:ℝ)
  small : (ε:ℝ) ≤ 1/1000
  tiny : (ε:ℝ) ≤ δ/1000
  root : 0 < a
  upper : a ≤ 1
  bottom : 0 < δ
  top : 0 ≤ T

def rowDecay (ε : ℝ≥0) (q : RowDirection d) :=
  Real.exp (-sourceColumnWordRate ε * ((q.degree+1:ℕ):ℝ) / 4)

theorem rowDecay_slot (ε : ℝ≥0) (i : SignedSlot d) :
    rowDecay ε (slotDirection i) = slotDecay (sourceColumnWordRate ε / 4) i := by
  rw [rowDecay,slotDecay,slotDirection_rank]
  congr 1
  ring

namespace RowDirection

theorem reset_bound {p : PrimarySpace d} (hp : PrimaryBox ε p) (i : Fin d) :
    ∀ j : Fin d, |replaceCoordinate i p.2 0 j| ≤ ε * decayWeight j.val := by
  apply primary_replace_box hp
  have h : 0 ≤ primaryWidths d ε i :=
    div_nonneg (mul_nonneg ε.coe_nonneg (decayWeight_pos _).le) (by norm_num)
  exact ⟨by linarith,by linarith⟩

theorem ordinary_window (k : PrimaryAngularStep d) :
    ∀ x ∈ window (some k) ε, |x| ≤ ε * decayWeight k.1.val := by
  intro x hx
  refine (window_width k hx).trans ?_
  unfold primaryWidths baseWidth
  exact half_le_self (mul_nonneg ε.coe_nonneg (decayWeight_pos _).le)

theorem central_subset :
    window (none : RowDirection d) ε ⊆ Icc (0:ℝ) 2 := fun _ hx =>
  ⟨zero_le_one.trans (central_window hx).1,(central_window hx).2⟩

end RowDirection

namespace GridSource
variable (C : GridSource d)

def mass := relativeHeatMass C.Ω C.fin
theorem mass_nonneg (hp : 0 < volume (C.Ω : Set (Point d))) (hd : 4 ≤ d) :
    0 ≤ C.mass := relativeHeatMass_nonneg _ _ hp hd

theorem unit_trial (hf : C.f = fun _ => 1) (hL : C.L = 0)
    (ε : ℝ≥0) (ha : 0 < a) (ht : 0 < t) :
    trial C ε ha ht = originalSignedTraceNumerator C.Ω C.fin ε ha ht := by
  apply TraceOperator.ext
  rcases C with ⟨Ω,hfin,L,hn,f,h⟩
  change f = _ at hf
  change L = _ at hL
  subst f L
  exact constantCutoff_numerator Ω ε ha ht

end GridSource

end HighDimensionalNeumannPolya
