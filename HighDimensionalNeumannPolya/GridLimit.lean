module

public import HighDimensionalNeumannPolya.QuadratureKernel
public import HighDimensionalNeumannPolya.GridBand

/-! Operator-norm convergence with changing finite spaces. -/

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

abbrev GridSequence (R : ℕ → Quadrature A) :=
  ∀ n, (R n).space →L[ℂ] (R n).space

def GridLimit (R : ℕ → Quadrature A) (M : GridSequence R) (T : FreeL2 d →L[ℂ] FreeL2 d) :=
  Tendsto (fun n => (R n).lift (M n)) atTop (𝓝 T)

def Fine (R : ℕ → Quadrature A) :=
  Tendsto (fun n => (R n).radius) atTop (𝓝 0)

namespace GridLimit
variable {M N : GridSequence R} {T S : FreeL2 d →L[ℂ] FreeL2 d}

theorem norm (h : GridLimit R M T) :
    Tendsto (fun n => ‖M n‖) atTop (𝓝 ‖T‖) := by
  simpa only [Quadrature.lift_norm] using (show Tendsto _ _ _ from h).norm

theorem add (h : GridLimit R M T) (k : GridLimit R N S) :
    GridLimit R (fun n => M n + N n) (T+S) := by
  unfold GridLimit at *
  simp_rw [map_add]
  exact h.add k

theorem sub (h : GridLimit R M T) (k : GridLimit R N S) :
    GridLimit R (fun n => M n - N n) (T-S) := by
  unfold GridLimit at *
  simp_rw [map_sub]
  exact h.sub k

theorem smul (h : GridLimit R M T) (c : ℂ) :
    GridLimit R (fun n => c • M n) (c • T) := by
  unfold GridLimit at *
  simp_rw [map_smul]
  exact h.const_smul c

theorem vary (h : GridLimit R M T) {c : ℕ → ℂ} {a : ℂ} (hc : Tendsto c atTop (𝓝 a)) :
    GridLimit R (fun n => c n • M n) (a • T) := by
  unfold GridLimit at *
  simp_rw [map_smul]
  exact hc.smul h

theorem mul (h : GridLimit R M T) (k : GridLimit R N S) :
    GridLimit R (fun n => M n * N n) (T*S) := by
  unfold GridLimit at *
  simp_rw [Quadrature.lift_mul]
  exact h.mul k

theorem sum {ι : Type} [Fintype ι] {X : ι → GridSequence R}
    {Y : ι → FreeL2 d →L[ℂ] FreeL2 d} (h : ∀ i, GridLimit R (X i) (Y i)) :
    GridLimit R (fun n => ∑ i, X i n) (∑ i, Y i) := by
  unfold GridLimit at *
  simp_rw [map_sum]
  exact tendsto_finsetSum _ (fun i _ => h i)

theorem congr (h : GridLimit R M T) (he : ∀ n, M n = N n) (ht : T = S) :
    GridLimit R N S := (funext he : M = N) ▸ ht ▸ h

end GridLimit

def Quadrature.raw (Q : Quadrature A) : GridBand d Q.ι Q.space :=
  ⟨Q.basis,Q.ξ,Q.weight⟩

set_option maxHeartbeats 800000 in
theorem Fine.raw (h : Fine R) (ha : IsCompact A) (m : BoundedSymbol (Point d))
    (hi : Integrable m.symbol) (hr : ∀ y, (starRingEnd ℂ) (m.symbol y) = m.symbol y) :
    GridLimit R (fun n => (R n).raw.mat m.symbol) (windowOperator ha m) := by
  apply Metric.tendsto_nhds.mpr
  intro r hr'
  let D := ‖windowVector ha‖^2
  have hd : 0 ≤ D := sq_nonneg _
  let δ := r / (D+1)
  have hp : 0 < δ := by unfold δ; positivity
  have hf := (continuous_fourierIntegral hi).comp
    (continuous_fst.sub continuous_snd : Continuous fun z : Point d × Point d => z.1-z.2)
  obtain ⟨s,hs,he⟩ := Metric.uniformContinuousOn_iff_le.mp
    ((ha.prod ha).uniformContinuousOn_of_continuous hf.continuousOn) δ hp
  filter_upwards [(show Tendsto _ _ _ from h).eventually (ge_mem_nhds hs)] with n hn
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((R n).operator_estimate ha m hi hr
    (fun i j => gridPosition_entry _ _ _ _ _ i j) ?_ hp.le) ?_
  · intro i j x hx y hy
    rw [← dist_eq_norm]
    exact he ((R n).ξ i,(R n).ξ j) ⟨(R n).mem i,(R n).mem j⟩ (x,y) ⟨(R n).subset _ hx,(R n).subset _ hy⟩
      (max_le (((R n).near i x hx).trans hn) (((R n).near j y hy).trans hn))
  · change r/(D+1)*D < r
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith

end HighDimensionalNeumannPolya
