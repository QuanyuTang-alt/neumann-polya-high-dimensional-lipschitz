module

public import HighDimensionalNeumannPolya.CompactMomentumEdges
public import HighDimensionalNeumannPolya.RadialShiftDifferentiation

/-!
Radial shifts of the genuine sandwich u_v K w_v are differentiable
in nuclear norm. The fixed local momentum ball contains both profiles
and their actual scalar derivatives, using the original support radii.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped NNReal ENNReal Topology

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

namespace CompactRadialProfile

theorem derivative_zero_below (u : CompactRadialProfile) (x : ℝ)
    (hx : x < -(u.radius : ℝ)) : deriv u.profile x = 0 := by
  have hs : tsupport u.profile ⊆ Metric.closedBall (0 : ℝ) (u.radius : ℝ) := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro y hy
    by_contra hn
    have hR : (u.radius : ℝ) < ‖y‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hn
    exact hy (u.compact.exists_pos_le_norm.choose_spec.2 y hR.le)
  have hn : x ∉ tsupport u.profile := by
    intro h
    have hR : ‖x‖ ≤ u.radius := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hs h
    rw [Real.norm_eq_abs, abs_of_neg (lt_of_lt_of_le hx (neg_nonpos.mpr u.radius.coe_nonneg))]
      at hR
    linarith only [hx, hR]
  exact deriv_of_notMem_tsupport hn

theorem derivative_symbol_supported_original (u : CompactRadialProfile)
    {v t : ℝ} (hvt : v + u.radius ≤ t) (ξ : Point d) (hξ : shellX d t ξ < 0) :
    (u.derivative.symbol v).symbol ξ = 0 := by
  have hx : shellX d v ξ < -(u.radius : ℝ) := by
    have he : shellX d v ξ = shellX d t ξ + v - t := by unfold shellX; ring
    rw [he]
    linarith only [hξ, hvt]
  change (↑(deriv u.profile (shellX d v ξ)) : ℂ) = 0
  rw [u.derivative_zero_below _ hx, Complex.ofReal_zero]

end CompactRadialProfile

def radialSandwichTrace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (kind : RadialKernelKind)
    (u w : CompactRadialProfile) (v : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) :
    TraceOperator (FreeL2 d) (FreeL2 d) :=
  ⟨(u.symbol v).operator volume * kind.operator Ω τ hτ * (w.symbol v).operator volume, by
    let a : CompactMomentumEdge d :=
      ⟨kind, CompactMomentumWeight.ofRadial u v, CompactMomentumWeight.ofRadial w v⟩
    have h := a.base_isTraceClass Ω hfinite hτ
    unfold CompactMomentumEdge.base at h
    simpa only [a, CompactMomentumWeight.ofRadial_operator] using h⟩

def radialSandwichShiftVariation (Ω : Opens (Point d)) (kind : RadialKernelKind)
    (u w : CompactRadialProfile) (v : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  (u.derivative.symbol v).operator volume * kind.operator Ω τ hτ * (w.symbol v).operator volume +
    (u.symbol v).operator volume * kind.operator Ω τ hτ * (w.derivative.symbol v).operator volume

theorem hasDerivAt_radialSandwichTrace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (kind : RadialKernelKind)
    (u w : CompactRadialProfile) (v : ℝ) {τ : ℝ≥0} (hτ : 0 < τ) :
    ∃ D : TraceOperator (FreeL2 d) (FreeL2 d),
      D.operator = radialSandwichShiftVariation Ω kind u w v τ hτ ∧
      HasDerivAt (fun s => radialSandwichTrace Ω hfinite kind u w s τ hτ) D v := by
  let T := |v| + 1
  let t := T + u.radius + w.radius
  let R := frozenFrequencyRadius 0 ((d : ℝ) / 2) t
  obtain ⟨Q, hQ⟩ := radialKernel_fixedLocalization Ω hfinite hτ kind R
  have hsu (s : ℝ) (hs : |s| ≤ T) : ∀ ξ : Point d, (R : ℝ) < ‖ξ‖ →
      (u.symbol s).symbol ξ = 0 := by
    intro ξ hξ
    apply u.symbol_supported (t := t)
    · dsimp only [t]
      linarith only [le_abs_self s, hs, w.radius.coe_nonneg]
    · rw [← frozenXSymbol_zero_eq_shellX]
      exact frozenXSymbol_neg_outside _ _ _ ξ hξ
  have hsw (s : ℝ) (hs : |s| ≤ T) : ∀ ξ : Point d, (R : ℝ) < ‖ξ‖ →
      (w.symbol s).symbol ξ = 0 := by
    intro ξ hξ
    apply w.symbol_supported (t := t)
    · dsimp only [t]
      linarith only [le_abs_self s, hs, u.radius.coe_nonneg]
    · rw [← frozenXSymbol_zero_eq_shellX]
      exact frozenXSymbol_neg_outside _ _ _ ξ hξ
  have hv : |v| ≤ T := by dsimp only [T]; linarith
  have hdu : ∀ ξ : Point d, (R : ℝ) < ‖ξ‖ → (u.derivative.symbol v).symbol ξ = 0 := by
    intro ξ hξ
    apply u.derivative_symbol_supported_original (t := t)
    · dsimp only [t]
      linarith only [le_abs_self v, hv, w.radius.coe_nonneg]
    · rw [← frozenXSymbol_zero_eq_shellX]
      exact frozenXSymbol_neg_outside _ _ _ ξ hξ
  have hdw : ∀ ξ : Point d, (R : ℝ) < ‖ξ‖ → (w.derivative.symbol v).symbol ξ = 0 := by
    intro ξ hξ
    apply w.derivative_symbol_supported_original (t := t)
    · dsimp only [t]
      linarith only [le_abs_self v, hv, u.radius.coe_nonneg]
    · rw [← frozenXSymbol_zero_eq_shellX]
      exact frozenXSymbol_neg_outside _ _ _ ξ hξ
  let D := TraceOperator.localizedSandwich Q
      ((u.derivative.symbol v).operator volume) ((w.symbol v).operator volume) +
    TraceOperator.localizedSandwich Q
      ((u.symbol v).operator volume) ((w.derivative.symbol v).operator volume)
  refine ⟨D, ?_, ?_⟩
  · change _ * Q.operator * _ + _ * Q.operator * _ = _
    rw [hQ _ _ hdu (hsw v hv), hQ _ _ (hsu v hv) hdw]
    rfl
  · have hd := TraceOperator.hasDerivAt_localizedSandwich Q
      (u.hasDerivAt_shiftedSymbol v) (w.hasDerivAt_shiftedSymbol v)
    apply hd.congr_of_eventuallyEq
    have hop : IsOpen {s : ℝ | |s| < T} := isOpen_lt continuous_abs continuous_const
    have hn : ∀ᶠ s : ℝ in 𝓝 v, |s| < T :=
      hop.mem_nhds (show |v| < T by dsimp only [T]; linarith)
    filter_upwards [hn] with s hs
    apply TraceOperator.ext
    exact (hQ _ _ (hsu s hs.le) (hsw s hs.le)).symm

end HighDimensionalNeumannPolya
