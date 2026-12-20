module

public import HighDimensionalNeumannPolya.GridLimit
public import HighDimensionalNeumannPolya.QuadratureDiagonal

/-! The limiting calculus for multiplication at a trial endpoint. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter Metric
open scoped Topology
variable {A : Set (Point d)}
variable {R : ℕ → Quadrature A}

abbrev GridValues (R : ℕ → Quadrature A) := ∀ n, (R n).ι → ℝ

structure GridSymbol (R : ℕ → Quadrature A) (u : GridValues R)
    (m : BoundedSymbol (Point d)) : Prop where
  fine : Fine R
  continuous : ContinuousOn m.symbol A
  eval : ∀ n i, m.symbol ((R n).ξ i) = (u n i : ℂ)

namespace GridLimit
variable {M : GridSequence R} {T : FreeL2 d →L[ℂ] FreeL2 d} {m : BoundedSymbol (Point d)}
  {u : GridValues R}

theorem left (h : GridLimit R M T) (he : GridSymbol R u m) :
    GridLimit R (fun n => basisDiag (R n).basis (u n) * M n) (m.operator volume * T) := by
  unfold GridLimit at *
  simp_rw [fun n => (R n).lift_left (he.eval n)]
  exact (Quadrature.replace_tendsto he.fine m he.continuous).mul h

theorem right (h : GridLimit R M T) (he : GridSymbol R u m) :
    GridLimit R (fun n => M n * basisDiag (R n).basis (u n)) (T * m.operator volume) := by
  unfold GridLimit at *
  simp_rw [fun n => (R n).lift_right (he.eval n)]
  exact h.mul (Quadrature.replace_tendsto he.fine m he.continuous)

theorem bracket (h : GridLimit R M T) (he : GridSymbol R u m) :
    GridLimit R (fun n => gridBracket (R n).basis (M n) (u n))
      (multiplierCommutator m T) :=
  (h.left he).sub (h.right he)

theorem sandwich {v : GridValues R} {p : BoundedSymbol (Point d)}
    (h : GridLimit R M T) (he : GridSymbol R u m) (hf : GridSymbol R v p) :
    GridLimit R (fun n => gridSandwich (R n).basis (u n) (v n) (M n))
      (m.operator volume * T * p.operator volume) :=
  (h.left he).right hf

end GridLimit

theorem window_mul {m : BoundedSymbol (Point d)} (ha : IsCompact A)
    (hs : ∀ x, x ∉ A → m.symbol x = 0) :
    m.operator volume * (windowSymbol ha).operator volume = m.operator volume := by
  ext f : 1
  rw [mul_apply_eq_comp]
  apply Lp.ext
  filter_upwards [m.operator_coeFn volume ((windowSymbol ha).operator volume f),
    (windowSymbol ha).operator_coeFn volume f,m.operator_coeFn volume f] with x h k j
  rw [h,k,j]
  by_cases hx : x ∈ A <;> simp [windowSymbol,hx,hs]

theorem window_sandwich {m p : BoundedSymbol (Point d)} (ha : IsCompact A)
    (q : BoundedSymbol (Point d)) (hs : ∀ x, x ∉ A → m.symbol x = 0)
    (ht : ∀ x, x ∉ A → p.symbol x = 0) :
    m.operator volume * windowOperator ha q * p.operator volume =
      m.operator volume * fourierConjugateSymbol q * p.operator volume := by
  rw [windowOperator,← mul_assoc,← mul_assoc,window_mul ha hs,mul_assoc,
    boundedSymbol_operator_mul_comm volume (windowSymbol ha),window_mul ha ht]

end HighDimensionalNeumannPolya
