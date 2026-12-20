module

public import HighDimensionalNeumannPolya.AngularIntegrable
public import HighDimensionalNeumannPolya.AngularResampling

/-! Identify the unconditioned relative count with the average of
the one-dimensional boundary expressions. The spectral and classical
terms both use the strict convention. -/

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
variable {a : ℝ}
namespace AngularCountRow

def onLine (D : AngularCountRow d) (q : RowDirection d)
    (Z : TraceOperator (FreeL2 d) (FreeL2 d)) (V : ℝ) (ε : ℝ≥0)
    (a t l : ℝ) (p : PrimarySpace d) :=
  match q with
  | none => centralDiagonalDensityCountErrorWithInclusion false false Z V ε a t
      D.s D.column p.2 D.b D.smooth D.bound l (q.density ε) (q.window ε)
  | some k => ordinaryDiagonalDensityCountErrorWithInclusion false false Z V ε a t
      D.s D.column p.1 (replaceCoordinate k.1 p.2 0) k.1 (primaryAngularSign k.2)
        D.b D.smooth D.bound l (q.density ε) (q.window ε)

variable (D : AngularCountRow d) (q : RowDirection d) (C : GridSource d)
  (ha : 0 < a) (ht : 0 < t)

set_option maxHeartbeats 800000 in
theorem average (hd : 1 ≤ (d:ℝ)/2) (hε : 0 < (ε:ℝ)) (hl : 0 < l) :
    Averages (parametersLaw d ε) (D.onLine q (trial C ε ha ht)
      (domainVolume (C.Ω : Set (Point d))) ε a t l) (D.error ε ha ht l C) := by
  have h₁ := q.average hε (D.count_integrable C ha ht hd hε hl)
  have h₂ := q.average hε (D.classical_integrable hε ha t hl.le)
  refine (h₁.sub (h₂.const_mul (domainVolume (C.Ω : Set (Point d))))).congr ?_
  filter_upwards [parametersLaw_box d hε] with p hp
  have hh (x) (hx : x ∈ q.window ε) := q.admissible hp hx
  cases q with
  | none =>
    simp only [onLine,centralDiagonalDensityCountErrorWithInclusion,RowDirection.slice]
    refine congrArg₂ (· - ·) ?_ (congrArg (_ * ·) ?_)
    · refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
      let u := toFrozenParameter ε (RowDirection.draw none p x)
      have hu : u.coords = (x,p.2) := hh x hx
      rw [rowCount,upperCount_eq (D.trial_self C ha ht u),← D.central_family C ha ht u hu]
      rfl
    refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    let u := toFrozenParameter ε (RowDirection.draw none p x)
    have hu : u.coords = (x,p.2) := hh x hx
    refine congrArg (_ * ·) (integral_congr_ae (Eventually.of_forall fun ξ => ?_))
    dsimp only [test]
    rw [D.central_value u hu]
    rfl
  | some k =>
    simp only [onLine,ordinaryDiagonalDensityCountErrorWithInclusion,RowDirection.slice]
    refine congrArg₂ (· - ·) ?_ (congrArg (_ * ·) ?_)
    · refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
      let u := toFrozenParameter ε (RowDirection.draw (some k) p x)
      have hu := (hh x hx).trans (RowDirection.draw_eq k p x)
      rw [rowCount,upperCount_eq (D.trial_self C ha ht u),
        ← D.ordinary_family C ha ht u (primaryAngularSign_abs _) hu]
      rfl
    refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    let u := toFrozenParameter ε (RowDirection.draw (some k) p x)
    have hu := (hh x hx).trans (RowDirection.draw_eq k p x)
    refine congrArg (_ * ·) (integral_congr_ae (Eventually.of_forall fun ξ => ?_))
    dsimp only [test]
    rw [D.ordinary_value u (primaryAngularSign_abs _) hu]
    rfl

end AngularCountRow
end HighDimensionalNeumannPolya
