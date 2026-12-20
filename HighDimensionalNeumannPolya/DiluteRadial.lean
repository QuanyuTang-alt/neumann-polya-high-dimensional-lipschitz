module

public import HighDimensionalNeumannPolya.DiluteMultiplier
public import HighDimensionalNeumannPolya.BoundedSymbolScaling

/-! Exact free energy on the masked frequency space. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {D : ℝ}
namespace Dilute
variable {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}
  (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)

def edge (d : ℕ) (D : ℝ) := boundedSymbolMul (shellPositiveSymbol 0) (mask d D)

theorem edge_in (hD : 0 ≤ D) {ξ : Point d} (h : ξ ∈ diluteBand d D) :
    (edge d D).symbol ξ = (shellX d 0 ξ : ℂ) := by
  have hx := hD.trans (mem_diluteBand.mp h).1.le
  simp only [edge,boundedSymbolMul,mask_in h,shellPositiveSymbol,max_eq_left hx,mul_one]

theorem edge_out {ξ : Point d} (h : ξ ∉ diluteBand d D) :
    (edge d D).symbol ξ = 0 := mul_eq_zero_of_right _ (mask_out h)

theorem edge_mem (d : ℕ) (hD : 0 ≤ D) : MemLp (edge d D).symbol 2 volume :=
  frozenSupported_memLp 0 0 _ fun ξ hx => mul_eq_zero_of_right _ (mask_support hD ξ hx)

theorem edge_self (d : ℕ) (D : ℝ) : IsSelfAdjoint ((edge d D).operator volume) := by
  apply BoundedSymbol.operator_selfAdjoint
  intro ξ
  by_cases h : ξ ∈ diluteBand d D
  · simp only [edge,boundedSymbolMul,mask_in h,shellPositiveSymbol,mul_one,Complex.conj_ofReal]
  · simp [edge_out h]

theorem edge_sum (d : ℕ) (hD : 0 ≤ D) (ξ : Point d) :
    ((((d:ℝ)/2:ℝ):ℂ) * (mask d D).symbol ξ) -
    (∑ i : Fin d, (shellMomentumSymbol (time d) i).symbol ξ ^ 2 * (mask d D).symbol ξ) =
      (edge d D).symbol ξ := by
  by_cases h : ξ ∈ diluteBand d D
  · have hx : 0 < shellX d (time d) ξ :=
      frozenSupport_largerShell_pos 0 0 ξ (innerBall_subset hD h.1)
    have hm : ∑ i : Fin d, (shellMomentumSymbol (time d) i).symbol ξ ^ 2 =
        ((‖physicalMomentum ξ‖^2:ℝ):ℂ) := by
      simp only [shellMomentumSymbol_of_pos _ _ _ hx, momentumSymbol, ← Complex.ofReal_pow,
        ← Complex.ofReal_sum, PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs,physicalMomentum_apply]
    rw [← Finset.sum_mul,hm,mask_in h,edge_in hD h]
    simp [shellX]
  simp [edge_out h, mask_out h]

theorem edge_operator (d : ℕ) (hD : 0 ≤ D) :
    let M := fun i : Fin d => (shellMomentumSymbol (time d) i).operator volume
    let J := (mask d D).operator volume
    ((((d:ℝ)/2:ℝ):ℂ) • (1 : FreeL2 d →L[ℂ] FreeL2 d) - ∑ i, M i * M i) * J =
      (edge d D).operator volume := by
  dsimp only
  rw [sub_mul,smul_mul_assoc,one_mul,Finset.sum_mul]
  let a := fun i : Fin d => shellMomentumSymbol (time d) i
  let b := fun i => boundedSymbolMul (boundedSymbolMul (a i) (a i)) (mask d D)
  let m := boundedSymbolRealScale ((d:ℝ)/2) (mask d D)
  have he (i : Fin d) : (a i).operator volume * (a i).operator volume * (mask d D).operator volume =
      (b i).operator volume := by simp only [b,boundedSymbolMul_operator]
  have he' := congrArg (fun g : Fin d → FreeL2 d →L[ℂ] FreeL2 d => ∑ i, g i) (funext he)
  rw [← boundedSymbolRealScale_operator,he']
  change m.operator volume - ∑ i, (b i).operator volume = _
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  simp only [sub_apply,sum_apply]
  filter_upwards [m.operator_coeFn volume u, ae_all_iff.mpr (fun i => (b i).operator_coeFn volume u),
    Lp.coeFn_sub (m.operator volume u) (∑ i, (b i).operator volume u),
    Lp.coeFn_fun_finsetSum Finset.univ (fun i => (b i).operator volume u),
    (edge d D).operator_coeFn volume u] with ξ hm hb hs hsum hg
  rw [hs,Pi.sub_apply,hm,hsum,hg]
  simp_rw [hb]
  rw [← Finset.sum_mul,← sub_mul,← edge_sum d hD ξ]
  simp only [m,boundedSymbolRealScale,b,boundedSymbolMul,sq,a]

end Dilute
end HighDimensionalNeumannPolya
