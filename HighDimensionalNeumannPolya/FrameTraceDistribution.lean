module

public import HighDimensionalNeumannPolya.FixedSquareTrial
public import HighDimensionalNeumannPolya.FixedClassicalThreshold
public import HighDimensionalNeumannPolya.OrthogonalCount
public import HighDimensionalNeumannPolya.SharpFrameMixing

/-! One distribution serves both the sharp trial at 1 and every smooth
average over thresholds in the specified window. -/

@[expose] public noncomputable section
open Set MeasureTheory TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

namespace NormalizedDomain

variable (X : NormalizedDomain) (ε : ℝ≥0) {a t u v : ℝ} (ha : 0 < a) (ht : 0 < t)
  (p : OrdinaryFrozenParameters X.d ε) (U : OrthogonalFrame X.d)

abbrev frameDomain := orthogonalDomain (frameIsometry U).symm X.Ω.domain

theorem frameDomain_finite : volume (X.frameDomain U : Set (Point X.d)) < ∞ :=
  (orthogonalDomain_volume _ _).trans_lt X.Ω.volume_lt_top

theorem frameDomain_count : count (X.frameDomain U) X.p = (X.Ω.N X.p : ℕ∞) := by
  rw [frameDomain, count_orthogonal _ _ X.p_pos, X.Ω.N_eq_count X.dim_pos X.p_pos]

def frameOperator :=
  fixedSquareNumerator (X.frameDomain U) ε a ha t p.2.val ht p.2.property.1 p.1.val p.1.property

theorem frameOperator_trace : IsTraceClass (X.frameOperator ε ha ht p U) :=
  fixedSquareNumerator_isTraceClass _ (X.frameDomain_finite U) ε ha ht p.2.property.1
    p.1.val p.1.property

theorem frameOperator_self : IsSelfAdjoint (X.frameOperator ε ha ht p U) :=
  fixedSquareNumerator_selfAdjoint _ ε ha ht p.2.property.1 p.1.val p.1.property

def frameSymbol (a t : ℝ) := fixedClassicalValue ε a t p.2.val p.1.val

include ht in
theorem frameSymbol_continuous (a : ℝ) : Continuous (X.frameSymbol ε p a t) :=
  fixedClassical_continuous ε a ht p.2.property.1 p.1.val p.1.property

include ha in
theorem frameSymbol_support (t : ℝ) : HasCompactSupport (X.frameSymbol ε p a t) :=
  fixedClassical_support ε ha t p.2.val p.1.val

def frameDistribution : TraceDistribution :=
  let hc := X.frameOperator_trace ε ha ht p U
  localizedTraceDistribution (hc.eigenbasis (X.frameOperator_self ε ha ht p U)) hc
    (show (0:ℝ) < 1/2 by norm_num) X.Ω.vol (X.frameSymbol_support ε ha p t)

theorem frameDistribution_smooth {f : ℝ → ℝ} (hf : Continuous f) (hz : ∀ y < 1/2, f y = 0) :
    (X.frameDistribution ε ha ht p U).eval f =
      (originalSquareSmoothFrameRelativeTrace X.Ω.domain ε ha ht p.2.property.1
        p.1.val p.1.property f U).re := by
  rw [frameDistribution, localizedTraceDistribution_eval _ _ (X.frameOperator_self ε ha ht p U)
    _ X.Ω.vol_pos.le _ (X.frameSymbol_continuous ε ht p a).measurable hf hz]
  simp only [originalSquareSmoothFrameRelativeTrace, originalTestRelativeTrace, rescaledRealTest,
    one_pow, div_one, integral_complex_ofReal, ← Complex.ofReal_mul,
    Complex.sub_re, Complex.ofReal_re, orthogonalDomain_domainVolume]
  rfl

theorem frameDistribution_strict {s : ℝ} (hs : 1/2 ≤ s) :
    ∃ n : ℕ, operatorPositiveIndex (X.frameOperator ε ha ht p U - (s : ℂ) • 1) = (n : ℕ∞) ∧
      (X.frameDistribution ε ha ht p U).count s =
        n - X.Ω.vol * volume.real {ξ | s < X.frameSymbol ε p a t ξ} :=
  localized_strict_count _ (X.frameOperator_trace ε ha ht p U) (X.frameOperator_self ε ha ht p U)
    _ X.Ω.vol_pos.le (X.frameSymbol_support ε ha p t)
    (X.frameSymbol_continuous ε ht p a).measurable hs

theorem frameDistribution_one (hp : 8 ≤ X.p) (hpε : 256 * (ε : ℝ)^2 ≤ X.p) (hat : a ≤ t) :
    (X.frameDistribution ε ha ht p U).count 1 ≤ X.N - X.W := by
  obtain ⟨n, hn, he⟩ := X.frameDistribution_strict ε ha ht p U (s := 1) (by norm_num)
  rw [Complex.ofReal_one, one_smul] at hn
  have hidx := fixedSquareNumerator_strict_index ε (X.frameDomain U) (X.frameDomain_finite U)
    X.dim_pos ha ht p.2.property.1 p.1.val p.1.property
  change operatorPositiveIndex (X.frameOperator ε ha ht p U - 1) ≤ count (X.frameDomain U) X.p at hidx
  rw [hn, X.frameDomain_count, ENat.natCast_le_natCast] at hidx
  rw [he, frameSymbol, fixedClassical_freeCount ε X.dim_pos X.Ω.vol hp hpε ha hat
    p.2.property.1 p.2.property.2 p.1.val p.1.property, W, X.Ω.W_eq_weyl X.p_pos]
  exact sub_le_sub (show (n : ℝ) ≤ X.N from Nat.cast_le.mpr hidx) le_rfl

theorem frameDistribution_interval (hu : 1/2 ≤ u) (huv : u < v) :
    (∫ s, (X.frameDistribution ε ha ht p U).count s ∂intervalLaw u v) =
      (originalSquareSmoothFrameRelativeTrace X.Ω.domain ε ha ht p.2.property.1
        p.1.val p.1.property (intervalStep u v) U).re :=
  ((X.frameDistribution ε ha ht p U).intervalLaw_count huv).2.trans
    (X.frameDistribution_smooth ε ha ht p U (intervalStep_smooth u v).continuous
      (fun _ hy => intervalStep_zero huv (hy.le.trans hu)))

end NormalizedDomain

end HighDimensionalNeumannPolya
