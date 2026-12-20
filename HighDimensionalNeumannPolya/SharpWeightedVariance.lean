module

public import HighDimensionalNeumannPolya.SharpCommutatorBounds
public import HighDimensionalNeumannPolya.SharpMomentCompression

/-! High spectral weights of the variance have bounded first moment at scale B. -/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {Ω : Opens (Point d)}

set_option maxHeartbeats 800000 in
theorem sharp_variance_gram (Ω : Opens (Point d)) :
    let T := positionComplement Ω * sharpX d * positionProjection Ω * sharpK d
    T.adjoint * T = sharpC Ω * (sharpX d - sharpC Ω) * sharpC Ω := by
  have hc : positionComplement Ω = 1 - positionProjection Ω := rfl
  dsimp only
  simp only [sharp_adjoint_mul,
    (sharpK_selfAdjoint d).adjoint_eq, (positionProjection_selfAdjoint Ω).adjoint_eq,
    (sharpX_selfAdjoint d).adjoint_eq, (positionComplement_selfAdjoint Ω).adjoint_eq]
  have hq (B : FreeL2 d →L[ℂ] FreeL2 d) :
      positionComplement Ω * (positionComplement Ω * B) = positionComplement Ω * B := by
    rw [← mul_assoc, positionComplement_idempotent]
  simp only [mul_assoc, hq]
  rw [hc, sharpC, sharpX_eq_mul]
  simp only [mul_assoc, sub_mul, mul_sub, one_mul]

namespace TraceEigenbasis

variable (e : TraceEigenbasis (sharpC Ω))

theorem varianceEntry_weight_eq (i : e.ι) :
    e.val i * e.varianceEntry i =
      ‖(positionComplement Ω * sharpX d * positionProjection Ω * sharpK d) (e.b i)‖ ^ 2 := by
  let T := positionComplement Ω * sharpX d * positionProjection Ω * sharpK d
  have h : realDiagonal (T.adjoint * T) (e.b i) = ‖T (e.b i)‖ ^ 2 :=
    adjoint_comp_self_diagonal _ _
  have ht : T.adjoint * T = sharpC Ω * (sharpX d - sharpC Ω) * sharpC Ω :=
    sharp_variance_gram Ω
  rw [ht, realDiagonal_mul_of_eigen_right (e.eigen i)] at h
  exact h

theorem hasSum_weighted_variance (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) :
    ∃ V : ℝ, HasSum (fun i => e.val i * e.varianceEntry i) V ∧
      V ≤ sharpEdgeConstant * relativeHeatMass Ω hfinite := by
  have hb := sharp_off_diagonal_heat Ω hfinite hpos hd
  have hs : IsHilbertSchmidt (positionComplement Ω * sharpX d * positionProjection Ω * sharpK d) :=
    hb.trans_lt ENNReal.ofReal_lt_top
  refine ⟨_, (hs.hasSum_norm_sq e.b).congr_fun e.varianceEntry_weight_eq, ?_⟩
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rwa [ENNReal.toReal_ofReal (mul_nonneg sharpEdgeConstant_nonneg
    (relativeHeatMass_nonneg Ω hfinite hpos hd))] at he

theorem hasSum_sharp_defect (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) :
    ∃ V : ℝ, HasSum (fun i => ‖sharpZ Ω (e.b i) - ((e.val i ^ 2 : ℝ) : ℂ) • e.b i‖ ^ 2) V ∧
      V ≤ sharpDefectConstant * relativeHeatMass Ω hfinite := by
  have hb := sharpZ_sub_square_heat Ω hfinite hpos hd
  have hs : IsHilbertSchmidt (sharpZ Ω - sharpC Ω * sharpC Ω) :=
    hb.trans_lt ENNReal.ofReal_lt_top
  refine ⟨_, (hs.hasSum_norm_sq e.b).congr_fun (fun i => ?_), ?_⟩
  · rw [sub_apply, mul_apply_eq_comp, e.eigen, map_smul, e.eigen, smul_smul,
      Complex.ofReal_pow, sq (e.val i : ℂ)]
  · have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    rwa [ENNReal.toReal_ofReal (mul_nonneg sharpDefectConstant_nonneg
      (relativeHeatMass_nonneg Ω hfinite hpos hd))] at he

end TraceEigenbasis

end HighDimensionalNeumannPolya
