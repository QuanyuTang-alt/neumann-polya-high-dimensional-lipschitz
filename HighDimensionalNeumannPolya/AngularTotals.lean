module

public import HighDimensionalNeumannPolya.FrameNetBound

/-! Sum over the regular rows, leaving the net comparison error. -/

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
namespace AngularRange
variable (b : AngularRange ε a δ T)
include b

theorem total_slope :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ d : ℕ in atTop,
      ∀ C : GridSource d, 0 < volume (C.Ω : Set (Point d)) →
      C.f = (fun _ => 1) → C.L = 0 →
      ∀ (t : ℝ) (ht : δ ≤ t), t ≤ T → ∀ l m : ℝ, 1/2 ≤ l → 1/2 ≤ m →
      let h := b.bottom.trans_le ht
      |C.relativeCount ε b.root h l - C.relativeCount ε b.root h m| ≤
        |C.net ε b.root h l| + |C.net ε b.root h m| + |l-m| * K * C.mass := by
  obtain ⟨K,hK,h⟩ := b.slope
  have hx := angularFactor_pos ε
  refine ⟨2*K*angularFactor ε,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 4] with d hd hd' C hp hf hL t ht htT l m hl hm
  let h₀ := b.bottom.trans_le ht
  let E := fun (s : ℝ) (D : AngularCountRow d) => D.error ε b.root h₀ s C
  have hc := C.mass_nonneg hp hd'
  have hh := balance_bound (ε:=ε) (fun D => E l D - E m D)
    (B:=|l-m| * K*C.mass) (by positivity) (fun D q hq => hd C hp hf hL D q hq t ht htT l m hl hm)
  rw [balance_sub] at hh
  exact hh.trans (add_le_add (abs_sub _ _) (le_of_eq (by ring)))

theorem total_cutoff :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ d : ℕ in atTop,
      ∀ C : GridSource d, 0 < volume (C.Ω : Set (Point d)) →
      ∀ (t : ℝ) (ht : δ ≤ t), t ≤ T →
      let h := b.bottom.trans_le ht
      |C.relativeCount ε b.root h 1| ≤
        |C.net ε b.root h 1| + (cutoffTraceSpatialWeight C.L + 1) * K * C.mass := by
  obtain ⟨K,hK,h⟩ := b.cutoff
  have hx := angularFactor_pos ε
  refine ⟨2*K*angularFactor ε,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 4] with d hd hd' C hp t ht htT
  have hc := C.mass_nonneg hp hd'
  have hL := cutoffTraceSpatialWeight_nonneg C.nonneg
  have hh := balance_bound (ε:=ε) (fun D => D.error ε b.root (b.bottom.trans_le ht) 1 C)
    (B:=(cutoffTraceSpatialWeight C.L + 1)*K*C.mass) (by positivity)
    (fun D q hq => hd C hp D q hq t ht htT)
  exact hh.trans (add_le_add le_rfl (le_of_eq (by ring)))

end AngularRange
end HighDimensionalNeumannPolya
