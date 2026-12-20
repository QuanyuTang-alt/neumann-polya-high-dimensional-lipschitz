module

public import HighDimensionalNeumannPolya.AffineDirectionalDensityCost
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Order.Compact

/-! A compactly supported density in an open convex region can be
integrated along a parallel family of intervals. A line that misses
the support contributes zero, without a sign condition on that line. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace HighDimensionalNeumannPolya

theorem compact_interval_in_open_convex {K U : Set ℝ} (hc : IsCompact K) (hne : K.Nonempty)
    (ho : IsOpen U) (hv : Convex ℝ U) (hs : K ⊆ U) :
    ∃ l r, l ≤ r ∧ K ⊆ Ioo l r ∧ Icc l r ⊆ U := by
  obtain ⟨x, hx, hx'⟩ := hc.exists_isMinOn hne continuousOn_id
  obtain ⟨y, hy, hy'⟩ := hc.exists_isMaxOn hne continuousOn_id
  obtain ⟨δ,hδ,h₁⟩ := Metric.isOpen_iff.mp ho x (hs hx)
  obtain ⟨ε,hε,h₂⟩ := Metric.isOpen_iff.mp ho y (hs hy)
  have hl : x - δ/2 ∈ U := h₁ (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith)
  have hr : y + ε/2 ∈ U := h₂ (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith)
  have hxy : x ≤ y := hx' hy
  refine ⟨_, _, by linarith, ?_, hv.ordConnected.out hl hr⟩
  intro t ht
  exact ⟨lt_of_lt_of_le (by linarith : x - δ/2 < x) (hx' ht),
    lt_of_le_of_lt (hy' ht) (by linarith : y < y + ε/2)⟩

variable {P Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {ρ : P → ℂ} (e : (Z × ℝ) ≃L[ℝ] P)

theorem density_slice_compact (hc : HasCompactSupport ρ) (t : Z) :
    HasCompactSupport (fun s : ℝ => ρ (e (t,s))) := by
  have h : HasCompactSupport (ρ ∘ e) := hc.comp_homeomorph e.toHomeomorph
  refine HasCompactSupport.of_support_subset_isCompact
    (h.isCompact.image (continuous_snd : Continuous (@Prod.snd Z ℝ))) ?_
  intro s hs
  exact ⟨(t,s), subset_tsupport _ hs, rfl⟩

theorem density_slice_smooth (hf : ContDiff ℝ ∞ ρ) (t : Z) :
    ContDiff ℝ ∞ (fun s : ℝ => ρ (e (t,s))) :=
  hf.comp (e.contDiff.comp (contDiff_const.prodMk contDiff_id))

theorem convex_density_slice {Q : Set P} (ho : IsOpen Q) (hv : Convex ℝ Q)
    (hc : HasCompactSupport ρ) (hs : tsupport ρ ⊆ Q) (t : Z)
    (hne : (tsupport fun s : ℝ => ρ (e (t,s))).Nonempty) :
    ∃ l r : ℝ, l ≤ r ∧ tsupport (fun s : ℝ => ρ (e (t,s))) ⊆ Ioo l r ∧
      ∀ s ∈ Icc l r, e (t,s) ∈ Q := by
  let f : ℝ → P := fun s => e (t,s)
  have hf : Continuous f := e.continuous.comp (continuous_const.prodMk continuous_id)
  have hconv : Convex ℝ (f ⁻¹' Q) := by
    intro x hx y hy a b ha hb hab
    have h := hv hx hy ha hb hab
    change a • e (t,x) + b • e (t,y) ∈ Q at h
    rw [← map_smul, ← map_smul, ← map_add] at h
    simp only [Prod.smul_mk, Prod.mk_add_mk, ← add_smul, hab, one_smul] at h
    exact h
  exact compact_interval_in_open_convex (density_slice_compact e hc t) hne
    (ho.preimage hf) hconv (fun _ h => hs (tsupport_comp_subset_preimage ρ hf h))

end HighDimensionalNeumannPolya
