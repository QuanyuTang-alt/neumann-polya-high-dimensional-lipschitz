module

public import HighDimensionalNeumannPolya.TailMaskMass
public import HighDimensionalNeumannPolya.VectorDensityMomentumTrace

/-! Uniform trace-factor estimates for shell multipliers, including
the right endpoint weighted by the unbounded family of sharp roots. -/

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

def Endpoint (T : ℝ) (l : BoundedSymbol (Point d)) : Prop :=
  ∀ ξ, ‖l.symbol ξ‖ ^ 2 ≤ outer (shellX d T ξ)

structure Band (T : ℝ) (l : BoundedSymbol (Point d)) : Prop where
  unit : ∀ ξ, ‖l.symbol ξ‖ ≤ 1
  out : ∀ ξ, shellX d T ξ ≤ 0 → l.symbol ξ = 0

variable {l : BoundedSymbol (Point d)}

theorem Band.endpoint (h : Band T l) : Endpoint T l := by
  intro ξ
  rcases le_or_gt (shellX d T ξ) 0 with he|he
  · rw [h.out ξ he,norm_zero,zero_pow (by decide : 2 ≠ 0),outer_zero he]
  exact (pow_le_one₀ (norm_nonneg _) (h.unit ξ)).trans
    ((le_add_of_nonneg_right he.le).trans (outer_pos he))

theorem Band.root (h : Band T l) (hT : 0 ≤ T) :
    Endpoint T (boundedSymbolMul l (sharpRootSymbol d)) := by
  intro ξ
  rw [boundedSymbolMul,norm_mul,mul_pow,SharpPlane.root_sq]
  rcases le_or_gt (shellX d T ξ) 0 with he|he
  · rw [h.out ξ he,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul,outer_zero he]
  apply le_trans (mul_le_of_le_one_left (positiveShell_nonneg _ _)
    (pow_le_one₀ (norm_nonneg _) (h.unit ξ)))
  refine le_trans (max_le ?_ (by linarith : 0 ≤ 1 + shellX d T ξ)) (outer_pos he)
  unfold shellX
  linarith only [hT]

namespace Endpoint
variable (h : Endpoint T l)
include h

theorem out (ξ : Point d) (he : shellX d T ξ ≤ 0) : l.symbol ξ = 0 := by
  have hn := h ξ
  rw [outer_zero he] at hn
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (l.symbol ξ)])

theorem frozen (ξ : Point d) (he : frozenXSymbol 0 ((d:ℝ)/2) T ξ < 0) : l.symbol ξ = 0 :=
  h.out ξ (by rw [← frozenXSymbol_zero_eq_shellX];exact he.le)

theorem int : Integrable (fun ξ => ‖l.symbol ξ‖^2) := by
  apply (outer_mask.int d T).mono' (l.measurable.norm.pow_const 2).aestronglyMeasurable
  exact Eventually.of_forall fun ξ => by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact h ξ

theorem mem : MemLp l.symbol 2 volume :=
  (memLp_two_iff_integrable_sq_norm l.measurable.aestronglyMeasurable).mpr h.int

theorem mass (hd : 4 ≤ d) (hT : 0 ≤ T) :
    (∫ ξ, ‖l.symbol ξ‖^2) ≤ size T * unitWeyl d :=
  (integral_mono h.int (outer_mask.int d T) h).trans (outer_mass hd hT)

theorem directional (hd : 4 ≤ d) (hT : 0 ≤ T) (hTd : T ≤ (d:ℝ)/2) (v : Point d) :
    (∫ ξ, ‖l.symbol ξ‖^2 * |⟪physicalMomentum ξ,v⟫_ℝ| ^ 2) ≤ size T * unitWeyl d * ‖v‖^2 := by
  have hd' : 0 < d := by omega
  refine (directional_square_unit_to_all l.symbol
    (mul_pos (size_pos T) (unitWeyl_pos hd')).le ?_ v).2
  intro e he
  have hi := outer_mask.unit_int T e he
  have hu (ξ : Point d) : ‖l.symbol ξ‖ ^ 2 * |⟪physicalMomentum ξ,e⟫_ℝ| ^ 2 ≤
      ⟪physicalMomentum ξ,e⟫_ℝ ^ 2 * outer (shellX d T ξ) := by
    rw [sq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_left (h ξ) (sq_nonneg _)
  have hj : Integrable (fun ξ : Point d => ‖l.symbol ξ‖ ^ 2 *
      |⟪physicalMomentum ξ,e⟫_ℝ| ^ 2) := by
    apply hi.mono' (h.int.aestronglyMeasurable.mul (by unfold physicalMomentum;fun_prop))
    exact Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact hu ξ
  exact ⟨hj,(integral_mono hj hi hu).trans
    ((outer_mask.unit_le hd' hTd e he).trans (outer_mass hd hT))⟩

end Endpoint
end TailComm
end HighDimensionalNeumannPolya
