module

public import HighDimensionalNeumannPolya.NormalizedGridError

/-! Spectral convergence with a threshold offset shared by all
angular rows and all admissible parameters. -/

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

structure RowApproximation (R : ℕ → Quadrature A) (M : GridSequence R)
    (T : FreeL2 d →L[ℂ] FreeL2 d) : Prop where
  finite : ∀ n, IsSelfAdjoint (M n)
  self : IsSelfAdjoint T
  trace : IsTraceClass T
  limit : GridLimit R M T

namespace RowApproximation
variable {M : GridSequence R} {T : FreeL2 d →L[ℂ] FreeL2 d}

theorem sandwich (h : RowApproximation R M T) {u : GridValues R}
    {m : BoundedSymbol (Point d)} (hu : GridSymbol R u m)
    (hm : IsSelfAdjoint (m.operator volume)) :
    RowApproximation R (fun n => gridSandwich (R n).basis (u n) (u n) (M n))
      (m.operator volume * T * m.operator volume) :=
  ⟨fun n => (h.finite n).conjugate_self (basisDiag_self _ _),h.self.conjugate_self hm,
    (h.trace.comp_left _).comp_right _,h.limit.sandwich hu hu⟩

theorem sum {ι : Type} [Fintype ι] {X : ι → GridSequence R}
    {Y : ι → FreeL2 d →L[ℂ] FreeL2 d} (h : ∀ i, RowApproximation R (X i) (Y i)) :
    RowApproximation R (fun n => ∑ i, X i n) (∑ i, Y i) := by
  refine ⟨?_,?_,
    IsTraceClass.finset_sum _ _ (fun i _ => (h i).trace),
    GridLimit.sum (fun i => (h i).limit)⟩
  · intro n
    rw [ContinuousLinearMap.isSelfAdjoint_iff',map_sum]
    exact Finset.sum_congr rfl fun i _ => ((h i).finite n).adjoint_eq
  rw [ContinuousLinearMap.isSelfAdjoint_iff',map_sum]
  exact Finset.sum_congr rfl fun i _ => (h i).self.adjoint_eq

variable (h : RowApproximation R M T) (hd : 1 ≤ (d:ℝ)/2) (ht : 0 < t)
  (hl : 0 < l) {r : ℕ → ℝ} (hr : ∀ n, (R n).err (M n) T ε t ≤ r n)
  (p : OrdinaryFrozenParameters d ε)

include h hd ht hl hr

theorem count_bound (n : ℕ) :
    (R n).count ε t (l + r n) (M n) p.coords ≤ upperCount T (l*t^2) := by
  have hn := ((R n).err_nonneg (M n) T ε ht).trans (hr n)
  rw [(R n).count_eq ht p (h.finite n) (add_nonneg hl.le hn)]
  have hc : IsTraceClass (normalizedRow ht T p) :=
    (h.trace.comp_left _).comp_right _
  refine (upperCount_shift_le hc hl ?_).trans
    (upperCount_sandwich h.trace (p.inverse_self ht) ht (p.inverse_norm ht) hl)
  rw [add_sub_cancel_left]
  exact ((R n).normalized_bound (M n) T hd ht p).trans (hr n)

theorem eventual_count (hv : Tendsto r atTop (𝓝 0)) :
    ∀ᶠ n in atTop, (R n).count ε t (l+r n) (M n) p.coords = rowCount ht T l p := by
  have hn (n) := ((R n).err_nonneg (M n) T ε ht).trans (hr n)
  have hc : IsTraceClass (normalizedRow ht T p) :=
    (h.trace.comp_left _).comp_right _
  have he := upperCount_protected hc (h.self.conjugate_self (p.inverse_self ht)) hl
    (fun n => (R n).lift_trace ((R n).normalized t p (M n))) hv hn
    (fun n => ((R n).normalized_bound (M n) T hd ht p).trans (hr n))
  filter_upwards [he] with n h'
  rw [(R n).count_eq ht p (h.finite n) (add_nonneg hl.le (hn n))]
  exact h'

end RowApproximation
end HighDimensionalNeumannPolya
