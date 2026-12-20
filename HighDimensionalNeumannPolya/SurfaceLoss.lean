module

public import HighDimensionalNeumannPolya.SurfaceFactors
public import HighDimensionalNeumannPolya.TailHeatKernel
public import HighDimensionalNeumannPolya.TailProfile
public import HighDimensionalNeumannPolya.VectorDensityMomentumTrace

/-! Trace and Hilbert--Schmidt budgets for the two spatial losses. -/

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
open scoped ContDiff FourierTransform
namespace SurfaceBand
variable (Ω : Opens (Point d)) (hf : volume (Ω : Set (Point d)) < (∞:ℝ≥0∞))
open SharpPlane

theorem sharpX_sq (ξ : Point d) :
    ‖(shellPositiveSymbol 0).symbol ξ‖ ^ 2 = positiveShell d 0 ξ ^ 2 := by
  simp only [shellPositiveSymbol,positiveShell,Complex.norm_real,Real.norm_eq_abs,sq_abs]

def cube (d : ℕ) := boundedSymbolMul (shellPositiveSymbol 0) (sharpRootSymbol d)

theorem cube_eq : (cube d).operator volume = sharpX d * sharpK d :=
  boundedSymbolMul_operator volume _ _

theorem cube_sq (ξ : Point d) :
    ‖(cube d).symbol ξ‖ ^ 2 = positiveShell d 0 ξ ^ 3 := by
  change ‖(shellPositiveSymbol 0).symbol ξ * (sharpRootSymbol d).symbol ξ‖ ^ 2 = _
  rw [norm_mul,mul_pow,sharpX_sq,root_sq]
  ring

theorem loss_trace (hd : 4 ≤ d) :
    IsTraceClass (sharpX d * (U Ω hf - positionProjection Ω) * sharpK d) ∧
    traceNorm (sharpX d * (U Ω hf - positionProjection Ω) * sharpK d) ≤
      512 * scale * (unitWeyl d * surfaceVolume Ω hf) := by
  have hw := unitWeyl_pos (d:=d) (by omega)
  have hs : MemLp (shellPositiveSymbol (d:=d) 0).symbol 2 volume :=
    (memLp_two_iff_integrable_sq_norm (BoundedSymbol.measurable _).aestronglyMeasurable).mpr
      (sharpX_symbol_integrable d)
  have h := integrableDensity_actualSandwich_trace_and_norm (changeSymbol Ω hf)
    (shellPositiveSymbol 0) (sharpRootSymbol d) (change_cost Ω hf).1 hs (TailHeat.root_mem d)
  have he : U Ω hf - positionProjection Ω = fourierConjugateSymbol (changeSymbol Ω hf) :=
    (spatial_sub _ _).symm
  rw [he]
  refine ⟨h.1,h.2.2.trans ?_⟩
  have h1 : (∫ ξ, ‖(sharpRootSymbol d).symbol ξ‖ ^ 2) ≤ scale * unitWeyl d := by
    simp_rw [root_sq]
    simpa only [pow_one] using mass hd (k:=1) (by decide) (by decide)
  have h2 : (∫ ξ : Point d, ‖(shellPositiveSymbol 0).symbol ξ‖ ^ 2) ≤ scale * unitWeyl d := by
    simp_rw [sharpX_sq]
    exact mass hd (by decide) (by decide)
  refine (mul_le_mul (mul_le_mul (Real.sqrt_le_sqrt h2) (Real.sqrt_le_sqrt h1)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (change_cost Ω hf).2
    (integral_nonneg fun _ => norm_nonneg _) (by positivity)).trans_eq ?_
  rw [Real.mul_self_sqrt (mul_pos scale_pos hw).le]
  ring

theorem loss_hs (hd : 4 ≤ d) :
    IsHilbertSchmidt (V Ω hf * (sharpX d * sharpK d)) ∧
    hilbertSchmidtNorm (V Ω hf * (sharpX d * sharpK d)) ^ 2 ≤
      512 * scale * (unitWeyl d * surfaceVolume Ω hf) := by
  have hm : MemLp (cube d).symbol 2 volume :=
    boundedSymbolMul_memLp_right _ _ (TailHeat.root_mem d)
  rw [← cube_eq]
  refine ⟨fourierDensity_rightLocalized_isHilbertSchmidt _ _ (cap_mem Ω hf) hm,?_⟩
  have hn := fourierDensity_rightLocalized_norm_le _ _ (cap_mem Ω hf) hm
  refine (pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) hn 2).trans ?_
  rw [mul_pow,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  simp_rw [cube_sq]
  exact (mul_le_mul (cap_int Ω hf).2 (mass hd (k:=3) (by decide) le_rfl)
    (integral_nonneg fun _ => pow_nonneg (positiveShell_nonneg _ _) _)
    (mul_nonneg (by norm_num) (surfaceVolume_nonneg Ω hf))).trans_eq (by ring)

end SurfaceBand
end HighDimensionalNeumannPolya
