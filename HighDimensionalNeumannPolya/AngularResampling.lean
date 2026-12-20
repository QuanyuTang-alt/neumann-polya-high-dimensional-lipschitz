module

public import HighDimensionalNeumannPolya.ConditionalAverages
public import HighDimensionalNeumannPolya.AngularCountRow
public import HighDimensionalNeumannPolya.OriginalRealCoefficientNormalization

/-! Resample each signed coordinate about zero, or resample
the independent central penalty, under the common law. -/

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

namespace RowDirection
variable (q : RowDirection d) (p : PrimarySpace d)

def width (ε : ℝ≥0) : ℝ :=
  match q with
  | none => 1/2
  | some k => primaryWidths d ε k.1

def center : ℝ :=
  match q with
  | none => 3/2
  | some _ => 0

def window (ε : ℝ≥0) := Icc (q.center-q.width ε) (q.center+q.width ε)
def density (ε : ℝ≥0) := frozenDensity (q.width ε) q.center

def draw (x : ℝ) : PrimarySpace d :=
  match q with
  | none => (x,p.2)
  | some k => (p.1,replaceCoordinate k.1 p.2 (primaryAngularSign k.2 * x))

def slice (ε : ℝ≥0) (F : OrdinaryFrozenParameters d ε → ℝ) (p : PrimarySpace d) :=
  ∫ x in q.window ε, q.density ε x * F (toFrozenParameter ε (q.draw p x))

theorem average (hε : 0 < (ε:ℝ)) {F : OrdinaryFrozenParameters d ε → ℝ}
    (hi : Integrable F (admissibleLaw d ε)) :
    Averages (parametersLaw d ε) (q.slice ε F) (∫ p, F p ∂admissibleLaw d ε) := by
  cases q with
  | none =>
    refine (disintegrate hε (centralConditional d hε) hi).congr ?_
    filter_upwards with p
    rw [integral_frozen_window (by norm_num : (0:ℝ)<1/2)]
    rfl
  | some k =>
    refine (disintegrate hε (ordinaryConditional hε k.1) hi).congr ?_
    filter_upwards with p
    have h := primaryWidths_pos hε k.1
    rw [frozenDensity_sign h (primaryAngularSign_abs k.2),integral_frozen_window h]
    rfl

theorem window_width (k : PrimaryAngularStep d) {x : ℝ} (hx : x ∈ window (some k) ε) :
    |x| ≤ primaryWidths d ε k.1 := by
  simpa only [window,center,width,mem_Icc,zero_sub,zero_add,← abs_le] using hx

theorem central_window {x : ℝ} (hx : x ∈ window (none : RowDirection d) ε) :
    x ∈ Icc (1:ℝ) 2 := by
  norm_num [window,center,width] at hx
  exact hx

variable {p}

theorem admissible (hp : PrimaryBox ε p) {x : ℝ} (hx : x ∈ q.window ε) :
    (toFrozenParameter ε (q.draw p x)).coords = q.draw p x := by
  apply toFrozenParameter_eq
  cases q with
  | none =>
    have h := central_window hx
    exact ⟨⟨zero_le_one.trans h.1,h.2⟩,hp.2⟩
  | some k =>
    refine ⟨hp.admissible.1,primary_replace_box hp k.1 ?_⟩
    rw [zero_sub,zero_add,mem_Icc,← abs_le,abs_mul,primaryAngularSign_abs,one_mul]
    exact window_width k hx

theorem draw_eq (k : PrimaryAngularStep d) (p : PrimarySpace d) (x : ℝ) :
    draw (some k) p x = (p.1,realCoordinateShift (replaceCoordinate k.1 p.2 0)
      k.1 (primaryAngularSign k.2) x) := by
  refine Prod.ext ?_ ?_
  · rfl
  ext i
  by_cases h : i = k.1
  · simp [draw,realCoordinateShift,h]
  simp [draw,realCoordinateShift,h,replaceCoordinate_ne h]

end RowDirection
end HighDimensionalNeumannPolya
