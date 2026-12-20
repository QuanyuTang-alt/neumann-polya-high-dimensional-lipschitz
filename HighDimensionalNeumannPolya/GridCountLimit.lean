module

public import HighDimensionalNeumannPolya.RowApproximation
public import HighDimensionalNeumannPolya.AdmissibleGridLaw

/-! Passing from averages of negative matrix counts to integrals
of the actual strict spectral counts. -/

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

theorem Quadrature.count_integrable (Q : Quadrature A) (hε : 0 < (ε:ℝ)) (t l : ℝ)
    {M : Q.space →L[ℂ] Q.space} (hs : IsSelfAdjoint M) :
    Integrable (Q.count ε t l M) (parametersLaw d ε) := by
  let := parametersLaw_probability d hε
  refine negRealCount_integrable _ (A:=fun p => Q.free ε t l p - M) ?_
    (fun p => (basisDiag_self _ _).sub hs)
  apply Continuous.measurable
  unfold Quadrature.free gridSquare basisDiag finiteBasisDiagonal physicalFrozenD
  fun_prop

def meanCount (ε : ℝ≥0) (ht : 0 < t) (l : ℝ) (T : FreeL2 d →L[ℂ] FreeL2 d) :=
  ∫ p, rowCount ht T l p ∂admissibleLaw d ε

def Quadrature.mean (Q : Quadrature A) (ε : ℝ≥0) (t l : ℝ) (M : Q.space →L[ℂ] Q.space) :=
  ∫ p, Q.count ε t l M p ∂parametersLaw d ε

namespace RowApproximation
variable {M : GridSequence R} {T : FreeL2 d →L[ℂ] FreeL2 d}

theorem average (h : RowApproximation R M T) (hd : 1 ≤ (d:ℝ)/2)
    (hε : 0 < (ε:ℝ)) (ht : 0 < t) (hl : 0 < l) {r : ℕ → ℝ}
    (hr : ∀ n, (R n).err (M n) T ε t ≤ r n) (hv : Tendsto r atTop (𝓝 0)) :
    Integrable (rowCount ht T l) (admissibleLaw d ε) ∧
      Tendsto (fun n => (R n).mean ε t (l+r n) (M n)) atTop (𝓝 (meanCount ε ht l T)) := by
  let := admissibleLaw_probability d hε
  let F := fun n (p : OrdinaryFrozenParameters d ε) =>
    (R n).count ε t (l+r n) (M n) p.coords
  let B := upperCount T (l*t^2)
  have hp := coords_preserving d hε
  have hi (n : ℕ) := (R n).count_integrable hε t (l+r n) (h.finite n)
  have hm (n : ℕ) : AEStronglyMeasurable (F n) (admissibleLaw d ε) :=
    (hp.integrable_comp_of_integrable (hi n)).aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ p ∂admissibleLaw d ε, ‖F n p‖ ≤ B := by
    filter_upwards with p
    have hu : 0 ≤ F n p := Nat.cast_nonneg _
    rw [Real.norm_eq_abs,abs_of_nonneg hu]
    exact h.count_bound hd ht hl hr p n
  have he : ∀ᵐ p ∂admissibleLaw d ε,
      Tendsto (fun n => F n p) atTop (𝓝 (rowCount ht T l p)) := by
    filter_upwards with p
    exact tendsto_const_nhds.congr' ((h.eventual_count hd ht hl hr p hv).mono fun _ e => e.symm)
  refine ⟨(integrable_const B).mono'
    (aestronglyMeasurable_of_tendsto_ae atTop hm he) ?_,?_⟩
  · filter_upwards with p
    rw [rowCount,Real.norm_eq_abs,abs_of_nonneg (upperCount_nonneg _ _)]
    exact upperCount_sandwich h.trace (p.inverse_self ht) ht (p.inverse_norm ht) hl
  have hmean (n : ℕ) : (R n).mean ε t (l+r n) (M n) =
      ∫ p, F n p ∂admissibleLaw d ε := by
    have he' := integral_map hp.measurable.aemeasurable
      (hp.map_eq.symm ▸ (hi n).aestronglyMeasurable :
        AEStronglyMeasurable ((R n).count ε t (l+r n) (M n)) _)
    rw [hp.map_eq] at he'
    exact he'
  simp_rw [hmean]
  exact tendsto_integral_of_dominated_convergence (fun _ => B) hm (integrable_const B) hb he

end RowApproximation
end HighDimensionalNeumannPolya
