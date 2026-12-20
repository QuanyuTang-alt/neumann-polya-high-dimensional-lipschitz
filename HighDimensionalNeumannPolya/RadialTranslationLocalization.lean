module

public import HighDimensionalNeumannPolya.RadialMultiplierDifferentiation
public import HighDimensionalNeumannPolya.TraceDifferentiation

/-!
A fixed compact radial multiplier localizes all translations in a
bounded parameter interval, including their directional derivatives.
The localized kernel is a genuine trace-class operator on momentum L².
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped NNReal ENNReal Topology

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def radialMomentumBallRadius (d : ℕ) (R : ℝ≥0) : ℝ≥0 :=
  ⟨(d : ℝ) / 2 + (2 * Real.pi) ^ 2 * (R : ℝ) ^ 2, by positivity⟩

def radialMomentumBallCutoff (d : ℕ) (R : ℝ≥0) : CompactRadialProfile where
  profile := radialEndpointBump (radialMomentumBallRadius d R)
  smooth := (radialEndpointBump _).contDiff
  compact := (radialEndpointBump _).hasCompactSupport

theorem radialMomentumBallCutoff_eq_one (R : ℝ≥0) (ξ : Point d) (hξ : ‖ξ‖ ≤ R) :
    ((radialMomentumBallCutoff d R).symbol 0).symbol ξ = 1 := by
  have hn : ‖physicalMomentum ξ‖ ≤ 2 * Real.pi * R := by
    rw [norm_physicalMomentum]
    exact mul_le_mul_of_nonneg_left hξ (by positivity)
  have hb : |shellX d 0 ξ| ≤ radialMomentumBallRadius d R := by
    have hs : ‖physicalMomentum ξ‖ ^ 2 ≤ (2 * Real.pi) ^ 2 * (R : ℝ) ^ 2 := by
      nlinarith only [hn, norm_nonneg (physicalMomentum ξ)]
    change |(d : ℝ) / 2 + 0 - ‖physicalMomentum ξ‖ ^ 2| ≤ _
    change |(d : ℝ) / 2 + 0 - ‖physicalMomentum ξ‖ ^ 2| ≤
      (d : ℝ) / 2 + (2 * Real.pi) ^ 2 * (R : ℝ) ^ 2
    apply abs_le.mpr
    constructor <;> nlinarith only [hs, sq_nonneg ‖physicalMomentum ξ‖, Nat.cast_nonneg (α := ℝ) d]
  have hone : (radialMomentumBallCutoff d R).profile (shellX d 0 ξ) = 1 := by
    apply (radialEndpointBump _).one_of_mem_closedBall
    change dist (shellX d 0 ξ) 0 ≤ (radialMomentumBallRadius d R : ℝ) + 1
    rw [dist_zero_right, Real.norm_eq_abs]
    linarith only [hb]
  change ((radialMomentumBallCutoff d R).profile (shellX d 0 ξ) : ℂ) = 1
  rw [hone, Complex.ofReal_one]

theorem radialMomentumBallCutoff_mul_supported (R : ℝ≥0) (m : BoundedSymbol (Point d))
    (hm : ∀ ξ, (R : ℝ) < ‖ξ‖ → m.symbol ξ = 0) :
    ((radialMomentumBallCutoff d R).symbol 0).operator volume * m.operator volume =
      m.operator volume := by
  rw [← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  change ((radialMomentumBallCutoff d R).symbol 0).symbol ξ * m.symbol ξ = m.symbol ξ
  by_cases hξ : ‖ξ‖ ≤ R
  · rw [radialMomentumBallCutoff_eq_one R ξ hξ, one_mul]
  · rw [hm ξ (lt_of_not_ge hξ), mul_zero]

namespace CompactRadialProfile

def momentumRadius (u : CompactRadialProfile) (v : ℝ) : ℝ≥0 :=
  frozenFrequencyRadius 0 ((d : ℝ) / 2) (v + u.radius)

theorem momentum_symbol_zero_outside (u : CompactRadialProfile) (v : ℝ) (ξ : Point d)
    (hξ : (u.momentumRadius (d := d) v : ℝ) < ‖ξ‖) : (u.symbol v).symbol ξ = 0 := by
  exact u.symbol_supported (le_refl (v + u.radius)) ξ
    (by rw [← frozenXSymbol_zero_eq_shellX]; exact frozenXSymbol_neg_outside _ _ _ ξ hξ)

theorem momentumDirectionalSymbol_zero_outside (u : CompactRadialProfile)
    (v : ℝ) (e ξ : Point d) (hξ : (u.momentumRadius (d := d) v : ℝ) < ‖ξ‖) :
    (u.momentumDirectionalSymbol v e).symbol ξ = 0 := by
  have hsupport : tsupport (u.momentumFunction (d := d) v) ⊆
      Metric.closedBall (0 : Point d) (u.momentumRadius (d := d) v : ℝ) := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro y hy
    by_contra hout
    have hz := u.momentum_symbol_zero_outside v y
      (by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hout)
    exact hy hz
  have hn : ξ ∉ tsupport (u.momentumFunction (d := d) v) := by
    intro hx
    have hb := hsupport hx
    exact (not_le_of_gt hξ) (by simpa only [Metric.mem_closedBall, dist_zero_right] using hb)
  change fderiv ℝ (u.momentumFunction v) ξ e = 0
  rw [fderiv_of_notMem_tsupport ℝ hn, zero_apply]

theorem translated_symbol_zero_outside (u : CompactRadialProfile)
    (v : ℝ) (e : Point d) {T s : ℝ} (hs : |s| ≤ T) (ξ : Point d)
    (hξ : (u.momentumRadius (d := d) v : ℝ) + T * ‖e‖ < ‖ξ‖) :
    (translatedBoundedSymbol (s • e) (u.symbol v)).symbol ξ = 0 := by
  apply u.momentum_symbol_zero_outside
  have hn : ‖ξ‖ ≤ ‖ξ + s • e‖ + |s| * ‖e‖ := by
    simpa only [add_sub_cancel_right, norm_smul, Real.norm_eq_abs] using
      norm_sub_le (ξ + s • e) (s • e)
  have hm := mul_le_mul_of_nonneg_right hs (norm_nonneg e)
  linarith only [hn, hm, hξ]

theorem translated_directional_zero_outside (u : CompactRadialProfile)
    (v : ℝ) (e : Point d) {T s : ℝ} (hs : |s| ≤ T) (ξ : Point d)
    (hξ : (u.momentumRadius (d := d) v : ℝ) + T * ‖e‖ < ‖ξ‖) :
    (translatedBoundedSymbol (s • e) (u.momentumDirectionalSymbol v e)).symbol ξ = 0 := by
  apply u.momentumDirectionalSymbol_zero_outside
  have hn : ‖ξ‖ ≤ ‖ξ + s • e‖ + |s| * ‖e‖ := by
    simpa only [add_sub_cancel_right, norm_smul, Real.norm_eq_abs] using
      norm_sub_le (ξ + s • e) (s • e)
  have hm := mul_le_mul_of_nonneg_right hs (norm_nonneg e)
  linarith only [hn, hm, hξ]

end CompactRadialProfile

theorem radialKernel_fixedLocalization (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    (kind : RadialKernelKind) (R : ℝ≥0) :
    ∃ Q : TraceOperator (FreeL2 d) (FreeL2 d),
      ∀ m n : BoundedSymbol (Point d),
        (∀ ξ, (R : ℝ) < ‖ξ‖ → m.symbol ξ = 0) →
        (∀ ξ, (R : ℝ) < ‖ξ‖ → n.symbol ξ = 0) →
          m.operator volume * Q.operator * n.operator volume =
            m.operator volume * kind.operator Ω τ hτ * n.operator volume := by
  let C := radialMomentumBallCutoff d R
  let a : SupportedRadialEdge := ⟨kind, C, C⟩
  have hs : a.Enclosed 0 (C.radius : ℝ) := by
    constructor <;> change 0 + (C.radius : ℝ) ≤ C.radius <;> simp only [zero_add, le_refl]
  have hA : IsTraceClass (a.operator Ω 0 τ hτ) :=
    a.isTraceClass Ω hfinite hs hτ
  refine ⟨⟨a.operator Ω 0 τ hτ, hA⟩, ?_⟩
  intro m n hm hn
  have hl : m.operator volume * (C.symbol 0).operator volume = m.operator volume := by
    rw [boundedSymbol_operator_mul_comm]
    exact radialMomentumBallCutoff_mul_supported R m hm
  have hr := radialMomentumBallCutoff_mul_supported R n hn
  change m.operator volume * ((C.symbol 0).operator volume * kind.operator Ω τ hτ *
    (C.symbol 0).operator volume) * n.operator volume = _
  simp only [← mul_assoc]
  rw [hl, mul_assoc, hr]

end HighDimensionalNeumannPolya
