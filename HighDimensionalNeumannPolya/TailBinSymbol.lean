module

public import HighDimensionalNeumannPolya.TailBins

/-! The scalar partition defines genuine bounded frequency multipliers.
The shell width bounds the support of each exterior cell. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {q : ℝ} {Ω : Opens (Point d)}
namespace TailComm
variable {T δ M : ℝ}
variable {x y : ℝ} {n j : ℕ}

def multiplier (d : ℕ) (f : ℝ → ℝ) (hm : Measurable f)
    (hu : ∀ x, f x ∈ Icc (0:ℝ) 1) : BoundedSymbol (Point d) where
  symbol ξ := f (shellX d 0 ξ)
  measurable := Complex.measurable_ofReal.comp (hm.comp (continuous_shellX d 0).measurable)
  bound := 1
  norm_le ξ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hu _).1]
    exact (hu _).2

def core (d : ℕ) := multiplier d inside
  (by
    unfold inside
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const)
  (by intro x;unfold inside;split <;> simp)

def interior (d : ℕ) (δ : ℝ) (j : ℕ) := multiplier d (fraction δ j)
  (by
    unfold fraction
    apply Measurable.ite (measurableSet_lt measurable_const measurable_id) _ measurable_const
    fun_prop)
  (fraction_mem δ j)

def exterior (d : ℕ) (δ : ℝ) (j : ℕ) := multiplier d (cell δ j)
  (by
    unfold cell
    have hm : Measurable (fun y : ℝ => -y) := measurable_id.neg
    exact Measurable.ite ((measurableSet_le measurable_const hm).inter
      (measurableSet_lt hm measurable_const)) measurable_const measurable_const)
  (by intro x;unfold cell;split <;> simp)

theorem core_band (d : ℕ) (hT : 0 ≤ T) : Band T (core d) := by
  refine ⟨(core d).norm_le,?_⟩
  intro ξ he
  have h : shellX d 0 ξ ≤ 0 := by unfold shellX at he ⊢;linarith only [hT,he]
  change (inside (shellX d 0 ξ) : ℂ) = _
  rw [inside,ite_eq_right (not_lt.mpr h),Complex.ofReal_zero]

theorem interior_band (d : ℕ) (hT : 0 ≤ T) (δ : ℝ) (j : ℕ) :
    Band T (interior d δ j) := by
  refine ⟨(interior d δ j).norm_le,?_⟩
  intro ξ he
  have h : shellX d 0 ξ ≤ 0 := by unfold shellX at he ⊢;linarith only [hT,he]
  change (fraction δ j (shellX d 0 ξ) : ℂ) = _
  rw [fraction,ite_eq_right (not_lt.mpr h),Complex.ofReal_zero]

theorem exterior_band (d : ℕ) (δ : ℝ) (hj : j < n) :
    Band (width δ n) (exterior d δ j) := by
  refine ⟨(exterior d δ j).norm_le,?_⟩
  intro ξ he
  have h : width δ n ≤ -shellX d 0 ξ := by unfold shellX at he ⊢;linarith only [he]
  change (cell δ j (shellX d 0 ξ) : ℂ) = _
  rw [cell_out δ hj h,Complex.ofReal_zero]

end TailComm
end HighDimensionalNeumannPolya
