module

public import HighDimensionalNeumannPolya.TailGradientKernel

/-! The trace price of a localized commutator depends on the width
of the shell, independently of its radial subdivision. -/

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
open SurfaceBand
variable (Ω : Opens (Point d)) (hf : volume (Ω : Set (Point d)) < ∞)
  {l r : BoundedSymbol (Point d)}

def charge (T : ℝ) := 2 * size T * cost

theorem charge_pos (T : ℝ) : 0 < charge T :=
  mul_pos (mul_pos (by norm_num) (size_pos T)) cost_pos

theorem part (hd : 4 ≤ d) (hT : 0 ≤ T) (hTd : T ≤ (d:ℝ)/2)
    (hl : Endpoint T l) (hr : Endpoint T r) :
    let E := vectorDensityEndpointOperator (grad Ω hf) (momentumEndpointSymbol 0 T l) r
    IsTraceClass E ∧ traceNorm E ≤ size T * unitWeyl d * (cost * surfaceVolume Ω hf) := by
  have hp := mul_pos (size_pos T) (unitWeyl_pos (d:=d) (by omega))
  have h := vectorDensity_momentum_left_traceNorm_le (grad Ω hf) (grad_cost Ω hf).1
    0 T l r hl.mem hr.mem hl.frozen hp.le (hl.directional hd hT hTd)
  refine ⟨h.1,h.2.trans (mul_le_mul ?_ (grad_cost Ω hf).2
    (integral_nonneg fun _ => norm_nonneg _) hp.le)⟩
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hr.mass hd hT))
    (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hp.le)

theorem Endpoint.conj (hl : Endpoint T l) : Endpoint T l.conjugate :=
  fun ξ => by simpa only [BoundedSymbol.conjugate,Complex.norm_conj] using hl ξ

set_option maxHeartbeats 700000 in
theorem block_trace (hd : 4 ≤ d) (hT : 0 ≤ T) (hTd : T ≤ (d:ℝ)/2)
    (hl : Endpoint T l) (hr : Endpoint T r) :
    IsTraceClass (block Ω hf T l r) ∧
    traceNorm (block Ω hf T l r) ≤ charge T * (unitWeyl d * surfaceVolume Ω hf) := by
  have ha := part Ω hf hd hT hTd hl hr
  have hb := part Ω hf hd hT hTd hr.conj hl.conj
  have he : Complex.I • block Ω hf T l r =
      vectorDensityEndpointOperator (grad Ω hf) (momentumEndpointSymbol 0 T l) r +
      (vectorDensityEndpointOperator (grad Ω hf)
        (momentumEndpointSymbol 0 T r.conjugate) l.conjugate).adjoint := by
    rw [block_identity Ω hf hl hr,vectorDensityEndpointOperator_momentum_eq,
      vectorDensity_momentum_right_adjoint_eq,← Finset.sum_add_distrib]
    rfl
  have hs : IsTraceClass (Complex.I • block Ω hf T l r) := he.symm ▸ ha.1.add hb.1.adjoint
  have hc : IsTraceClass (block Ω hf T l r) := by
    simpa only [smul_smul,inv_mul_cancel₀ Complex.I_ne_zero,one_smul] using hs.smul Complex.I⁻¹
  refine ⟨hc,?_⟩
  have hu := traceNorm_add_le ha.1 hb.1.adjoint
  rw [← he,traceNorm_smul hc,Complex.norm_I,one_mul,traceNorm_adjoint] at hu
  refine (hu.trans (add_le_add ha.2 hb.2)).trans_eq ?_
  unfold charge
  ring

theorem weighted_trace (hd : 4 ≤ d) (hT : 0 ≤ T) (hTd : T ≤ (d:ℝ)/2)
    (hl : Band T l) (hr : Band T r) :
    IsTraceClass (block Ω hf T l r * sharpK d) ∧
    traceNorm (block Ω hf T l r * sharpK d) ≤ charge T * (unitWeyl d * surfaceVolume Ω hf) := by
  have he : block Ω hf T l r * sharpK d =
      block Ω hf T l (boundedSymbolMul r (sharpRootSymbol d)) := by
    rw [block,block,boundedSymbolMul_operator,mul_assoc _ (r.operator volume)]
    rfl
  rw [he]
  exact block_trace Ω hf hd hT hTd hl.endpoint (hr.root hT)

end TailComm
end HighDimensionalNeumannPolya
